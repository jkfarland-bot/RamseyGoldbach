module

public import Mathlib

@[expose] public section

/-!
# Box mixtures (the averaging step behind Lemma M)

`NOTE_THETA3_v1_1` §3.3–3.4. A *box mixture* on a finite set `X` is a family of finite
boxes `B ω ⊆ X`, `ω ∈ Ω`, with probability weights `w ω`. Its pair law is

  `ρ(x, y) = ∑_ω w ω · 1[x ∈ B ω] 1[y ∈ B ω] / |B ω|²`,

i.e. pick a box, then two independent uniform points of it.

* `sum_rho_mul`: `∑_{x,y} ρ(x,y) F(x,y) = ∑_ω w ω |B ω|⁻² ∑_{u,v ∈ B ω} F(u,v)`.
* `sum_rho_right`: the marginal of `ρ` is `margin w B`.
* `two_point_gain`: on a two-point box with one point carrying a colour of density
  `> 23/24`, the monochromatic mass gains `1/8` over the Cauchy–Schwarz bound.
* `mono_bound` (Step 4(b) of Proposition 3.6): for colour densities `α_j(x) ≥ 0` with
  `∑_j α_j(x) ≤ 1` on `U`, a box mixture on `U` with uniform marginals, and an event
  `Ω₀` of two-point boxes of probability `pp` whose points are uniform on `U`,

  `∑ ρ(x,y) ∑_j α_j(x) α_j(y) ≥ 1/3 - (2/3) avg_U β + (pp/32) h`,

  where `β = 1 - ∑_j α_j` and `h` is the share of `x ∈ U` with some `α_j(x) > 23/24`.
-/

namespace RamseyGoldbach.Box

open Finset

variable {X Ω : Type*} [Fintype X] [DecidableEq X] [Fintype Ω]

/-- The pair law of the box mixture `(w, B)`. -/
noncomputable def rho (w : Ω → ℝ) (B : Ω → Finset X) (x y : X) : ℝ :=
  ∑ ω, w ω * ((if x ∈ B ω then 1 else 0) * (if y ∈ B ω then 1 else 0)) /
    ((B ω).card : ℝ) ^ 2

/-- The marginal law of one point of the box mixture `(w, B)`. -/
noncomputable def margin (w : Ω → ℝ) (B : Ω → Finset X) (x : X) : ℝ :=
  ∑ ω, w ω * (if x ∈ B ω then 1 else 0) / ((B ω).card : ℝ)

theorem sum_rho_mul (w : Ω → ℝ) (B : Ω → Finset X) (F : X → X → ℝ) :
    ∑ x, ∑ y, rho w B x y * F x y =
      ∑ ω, w ω / ((B ω).card : ℝ) ^ 2 * ∑ u ∈ B ω, ∑ v ∈ B ω, F u v := by
  set g : Ω → X → X → ℝ := fun ω x y => w ω * ((if x ∈ B ω then 1 else 0) *
    (if y ∈ B ω then 1 else 0)) / ((B ω).card : ℝ) ^ 2 * F x y
  calc ∑ x, ∑ y, rho w B x y * F x y = ∑ x, ∑ y, ∑ ω, g ω x y := by
        unfold rho; simp_rw [sum_mul]; rfl
    _ = ∑ x, ∑ ω, ∑ y, g ω x y := sum_congr rfl fun x _ => sum_comm
    _ = ∑ ω, ∑ x, ∑ y, g ω x y := sum_comm
    _ = _ := by
        refine sum_congr rfl fun ω _ => ?_
        rw [← sum_subset (subset_univ (B ω)) (fun x _ hx => by simp [g, hx]), mul_sum]
        refine sum_congr rfl fun u hu => ?_
        rw [← sum_subset (subset_univ (B ω)) (fun y _ hy => by simp [g, hy]), mul_sum]
        refine sum_congr rfl fun v hv => ?_
        simp [g, hu, hv]

theorem sum_rho_right (w : Ω → ℝ) (B : Ω → Finset X) (x : X) :
    ∑ y, rho w B x y = margin w B x := by
  unfold rho margin
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hx : x ∈ B ω
  · have hc : ((B ω).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨x, hx⟩).ne'
    simp only [hx, ite_true, one_mul]
    rw [← sum_div, ← mul_sum, sum_boole, filter_mem_eq_inter, univ_inter]
    field_simp
  · simp [hx]

/-- The real-number core of Step 4(b): two points, one of them almost monochromatic. -/
theorem two_point_gain {a b : Fin 3 → ℝ} (ha0 : ∀ j, 0 ≤ a j) (hb0 : ∀ j, 0 ≤ b j)
    (ha1 : ∑ j, a j ≤ 1) (hb1 : ∑ j, b j ≤ 1) {k : Fin 3} (hk : 23 / 24 < a k) :
    (∑ j, (a j + b j)) ^ 2 / 3 + 1 / 8 ≤ ∑ j, (a j + b j) ^ 2 := by
  simp only [Fin.sum_univ_three] at *
  have h0 := ha0 0; have h1 := ha0 1; have h2 := ha0 2
  have g0 := hb0 0; have g1 := hb0 1; have g2 := hb0 2
  fin_cases k <;> simp at hk
  · have hd : 7 / 8 ≤ 2 * (a 0 + b 0) - (a 1 + b 1) - (a 2 + b 2) := by linarith
    nlinarith [sq_nonneg ((a 1 + b 1) - (a 2 + b 2)), mul_self_le_mul_self (by norm_num) hd]
  · have hd : 7 / 8 ≤ 2 * (a 1 + b 1) - (a 0 + b 0) - (a 2 + b 2) := by linarith
    nlinarith [sq_nonneg ((a 0 + b 0) - (a 2 + b 2)), mul_self_le_mul_self (by norm_num) hd]
  · have hd : 7 / 8 ≤ 2 * (a 2 + b 2) - (a 0 + b 0) - (a 1 + b 1) := by linarith
    nlinarith [sq_nonneg ((a 0 + b 0) - (a 1 + b 1)), mul_self_le_mul_self (by norm_num) hd]

/-- Cauchy–Schwarz for three numbers. -/
theorem three_sq (s : Fin 3 → ℝ) : (∑ j, s j) ^ 2 / 3 ≤ ∑ j, s j ^ 2 := by
  simp only [Fin.sum_univ_three]
  nlinarith [sq_nonneg (s 0 - s 1), sq_nonneg (s 0 - s 2), sq_nonneg (s 1 - s 2)]

omit [Fintype X] in
/-- The box bound: `|B|⁻² ∑_j (∑_{u∈B} α_j u)² ≥ 1/3 - (2/3)|B|⁻¹ ∑_{u∈B} β u`, plus a gain
`1/64 · #{big points}` on a two-point box. -/
theorem box_bound (α : Fin 3 → X → ℝ) (h0 : ∀ j x, 0 ≤ α j x) (h1 : ∀ x, ∑ j, α j x ≤ 1)
    (S : Finset X) (hS : S.Nonempty) (big : Finset X)
    (hbig : ∀ x ∈ big, ∃ j, 23 / 24 < α j x) (two : Prop) [Decidable two]
    (htwo : two → S.card = 2) :
    1 / 3 - 2 / 3 * ((S.card : ℝ)⁻¹ * ∑ u ∈ S, (1 - ∑ j, α j u)) +
        (if two then 1 / 64 * ((S ∩ big).card : ℝ) else 0) ≤
      ((S.card : ℝ) ^ 2)⁻¹ * ∑ j, (∑ u ∈ S, α j u) ^ 2 := by
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  set T := ∑ j, ∑ u ∈ S, α j u with hT
  have hTe : ∑ u ∈ S, (1 - ∑ j, α j u) = S.card - T := by
    rw [sum_sub_distrib, sum_const, nsmul_one, hT, sum_comm]
  rw [hTe]
  have base : (S.card - 2 * (S.card - T)) * S.card / 3 ≤ ∑ j, (∑ u ∈ S, α j u) ^ 2 := by
    have := three_sq (fun j => ∑ u ∈ S, α j u)
    rw [← hT] at this
    nlinarith [sq_nonneg ((S.card : ℝ) - T)]
  split_ifs with ht
  · have h2 := htwo ht
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp h2
    rw [h2] at base ⊢
    simp only [Nat.cast_ofNat] at base ⊢
    by_cases hbig' : ({u, v} ∩ big).Nonempty
    · obtain ⟨x, hx⟩ := hbig'
      obtain ⟨hxuv, hxb⟩ := mem_inter.mp hx
      obtain ⟨k, hk⟩ := hbig x hxb
      have hsum : ∀ j, ∑ y ∈ ({u, v} : Finset X), α j y = α j u + α j v := fun j =>
        sum_pair huv
      have hT2 : T = ∑ j, (α j u + α j v) := by rw [hT]; exact sum_congr rfl fun j _ => hsum j
      simp_rw [hsum]
      have hcard : (({u, v} ∩ big).card : ℝ) ≤ 2 := by
        exact_mod_cast (card_le_card inter_subset_left).trans (card_pair huv).le
      have gain : (∑ j, (α j u + α j v)) ^ 2 / 3 + 1 / 8 ≤ ∑ j, (α j u + α j v) ^ 2 := by
        rcases mem_insert.mp hxuv with rfl | hxv
        · exact two_point_gain (h0 · x) (h0 · v) (h1 x) (h1 v) hk
        · rw [mem_singleton.mp hxv] at hk
          have := two_point_gain (h0 · v) (h0 · u) (h1 v) (h1 u) hk
          simpa only [add_comm (α _ v)] using this
      rw [← hT2] at gain
      nlinarith [sq_nonneg (2 - T)]
    · rw [not_nonempty_iff_eq_empty.mp hbig', card_empty]
      nlinarith
  · rw [add_zero]
    rw [show (1 : ℝ) / 3 - 2 / 3 * ((S.card : ℝ)⁻¹ * (S.card - T)) =
      (S.card - 2 * (S.card - T)) * S.card / 3 * ((S.card : ℝ) ^ 2)⁻¹ by field_simp]
    rw [mul_comm ((S.card : ℝ) ^ 2)⁻¹]
    exact mul_le_mul_of_nonneg_right base (by positivity)

/-- **Step 4(b) of Proposition 3.6.** -/
theorem mono_bound (w : Ω → ℝ) (B : Ω → Finset X) (U : Finset X) (hU : U.Nonempty)
    (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (hB : ∀ ω, (B ω).Nonempty)
    (hBU : ∀ ω, B ω ⊆ U) (hmarg : ∀ x ∈ U, margin w B x = 1 / U.card)
    (Ω₀ : Finset Ω) (h2 : ∀ ω ∈ Ω₀, (B ω).card = 2) (pp : ℝ)
    (hev : ∀ x ∈ U, ∑ ω ∈ Ω₀, w ω * (if x ∈ B ω then 1 else 0) / 2 = pp / U.card)
    (α : Fin 3 → X → ℝ) (h0 : ∀ j x, 0 ≤ α j x) (h1 : ∀ x, ∑ j, α j x ≤ 1) :
    1 / 3 - 2 / 3 * ((U.card : ℝ)⁻¹ * ∑ x ∈ U, (1 - ∑ j, α j x)) +
        pp / 32 * ((#{x ∈ U | ∃ j, 23 / 24 < α j x} : ℕ) / (U.card : ℝ)) ≤
      ∑ x, ∑ y, rho w B x y * ∑ j, α j x * α j y := by
  classical
  set big := {x ∈ U | ∃ j, 23 / 24 < α j x}
  have hbig : ∀ x ∈ big, ∃ j, 23 / 24 < α j x := fun x hx => (mem_filter.mp hx).2
  rw [sum_rho_mul]
  have hbox : ∀ ω, ∑ u ∈ B ω, ∑ v ∈ B ω, ∑ j, α j u * α j v =
      ∑ j, (∑ u ∈ B ω, α j u) ^ 2 := fun ω => by
    simp only [sq, sum_mul_sum]
    calc ∑ u ∈ B ω, ∑ v ∈ B ω, ∑ j, α j u * α j v =
          ∑ u ∈ B ω, ∑ j, ∑ v ∈ B ω, α j u * α j v := sum_congr rfl fun u _ => sum_comm
      _ = _ := sum_comm
  simp_rw [hbox]
  -- per-box lower bound
  have key : ∀ ω, w ω * (1 / 3 - 2 / 3 * (((B ω).card : ℝ)⁻¹ * ∑ u ∈ B ω, (1 - ∑ j, α j u)) +
      (if ω ∈ Ω₀ then 1 / 64 * ((B ω ∩ big).card : ℝ) else 0)) ≤
      w ω / ((B ω).card : ℝ) ^ 2 * ∑ j, (∑ u ∈ B ω, α j u) ^ 2 := fun ω => by
    have := mul_le_mul_of_nonneg_left (box_bound α h0 h1 (B ω) (hB ω) big hbig (ω ∈ Ω₀)
      (h2 ω)) (hw0 ω)
    calc _ ≤ _ := this
      _ = _ := by ring
  refine le_trans ?_ (sum_le_sum fun ω _ => key ω)
  -- evaluate the three averaged terms
  have hUc : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
  have tβ : ∑ ω, w ω * (((B ω).card : ℝ)⁻¹ * ∑ u ∈ B ω, (1 - ∑ j, α j u)) =
      (U.card : ℝ)⁻¹ * ∑ x ∈ U, (1 - ∑ j, α j x) := by
    have e1 : ∀ ω, w ω * (((B ω).card : ℝ)⁻¹ * ∑ u ∈ B ω, (1 - ∑ j, α j u)) =
        ∑ x ∈ U, (1 - ∑ j, α j x) * (w ω * (if x ∈ B ω then 1 else 0) / ((B ω).card : ℝ)) :=
      fun ω => by
        rw [mul_sum, mul_sum, ← sum_subset (hBU ω)]
        · refine sum_congr rfl fun x hx => ?_
          simp [hx]; ring
        · intro x _ hx; simp [hx]
    simp_rw [e1]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [← mul_sum]
    have := hmarg x hx
    unfold margin at this
    rw [this]; ring
  have tev : ∑ ω, w ω * (if ω ∈ Ω₀ then 1 / 64 * ((B ω ∩ big).card : ℝ) else 0) =
      pp / 32 * ((big.card : ℝ) / U.card) := by
    have e1 : ∀ ω, w ω * (if ω ∈ Ω₀ then 1 / 64 * ((B ω ∩ big).card : ℝ) else 0) =
        if ω ∈ Ω₀ then ∑ x ∈ big, 1 / 32 * (w ω * (if x ∈ B ω then 1 else 0) / 2) else 0 :=
      fun ω => by
        split_ifs
        · rw [← mul_sum, ← sum_div, ← mul_sum, sum_boole, filter_mem_eq_inter, inter_comm]
          ring
        · ring
    simp_rw [e1]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_comm]
    have : ∀ x ∈ big, ∑ ω ∈ Ω₀, 1 / 32 * (w ω * (if x ∈ B ω then 1 else 0) / 2) =
        1 / 32 * (pp / U.card) := fun x hx => by
      rw [← mul_sum, hev x (mem_filter.mp hx).1]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
    ring
  have t1 : ∑ ω, w ω * (1 / 3 : ℝ) = 1 / 3 := by rw [← sum_mul, hw1, one_mul]
  apply le_of_eq
  rw [← tev, ← tβ]
  conv_lhs => rw [← t1]
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun ω _ => by ring

end RamseyGoldbach.Box
