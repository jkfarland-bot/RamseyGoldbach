module

public import RamseyGoldbach.RobustAssembly
public import RamseyGoldbach.TheoremT

@[expose] public section

/-!
# Proposition 3.6 (`T^{pop-rob}`, `NOTE_THETA3_v1_1` §3.4)

`Q = W·Q₂` with `4 ∣ W ≤ D`, the primes of `W` at most `L₁` and those of `Q₂` above `L₁`.
`Γ` is a set of units mod `Q` of share `≥ 1 − ε₀` and `g` colours it. Then at least
`(1/3 + γ)|E_Q|` even classes `c` have at least `τ(D) r_Q(c)` ordered pairs `(u, u') ∈ Γ²` with
`u + u' = c` and `g u = g u'`; here `γ = (9/20)Π(L₁)c'`, `K = Π(L₁)c'/16`, `ε₀ = Π(L₁)c'K₀/128`,
`τ(D) = K/(2D)` are the note's constants.
-/

namespace RamseyGoldbach

open Finset Box Sparse

/-- `ε₀ = Π(L₁) c' K₀ / 128`. -/
noncomputable def eps0 : ℝ := PiL L1 * cPrime * cPrime / 128

/-- `K = Π(L₁) c' / 16`. -/
noncomputable def Kpop : ℝ := PiL L1 * cPrime / 16

/-- `τ(D) = K / (2D)`. -/
noncomputable def tauD (D : ℕ) : ℝ := Kpop / (2 * D)

open Classical in
/-- Ordered pairs of `Γ` summing to `c` with equal colours. -/
noncomputable def monoCount {Q : ℕ} [NeZero Q] (Γ : Finset (ZMod Q)) (g : ZMod Q → Fin 3)
    (c : ZMod Q) : ℕ :=
  #{p ∈ Γ ×ˢ Γ | p.1 + p.2 = c ∧ g p.1 = g p.2}

open Classical in
/-- `r_Q(c)`: ordered pairs of units summing to `c`. -/
noncomputable def rQ {Q : ℕ} [NeZero Q] (c : ZMod Q) : ℕ :=
  #{p ∈ unitsF (ZMod Q) ×ˢ unitsF (ZMod Q) | p.1 + p.2 = c}

/-- **Proposition 3.6.** -/
def Prop36 : Prop :=
  ∀ Q W Q₂ D : ℕ, ∀ _ : NeZero Q, W * Q₂ = Q → W.Coprime Q₂ → 4 ∣ W → W ≤ D →
    (∀ p ∈ W.primeFactors, p ≤ L1) → (∀ p ∈ Q₂.primeFactors, L1 < p) →
    ∀ (Γ : Finset (ZMod Q)) (g : ZMod Q → Fin 3), (∀ u ∈ Γ, IsUnit u) →
      (1 - eps0) * (Nat.totient Q : ℝ) ≤ Γ.card →
      (1 / 3 + gammaR) * ((evenClasses Q).card : ℝ) ≤
        (#{c ∈ evenClasses Q | tauD D * rQ c ≤ monoCount Γ g c} : ℕ)

section split

variable {Q W N : ℕ} [NeZero Q] [NeZero W] [NeZero N] (e : ZMod Q ≃+* ZMod W × ZMod N)

theorem sum_split (F : ZMod W × ZMod N → ℝ) : ∑ b, ∑ x, F (b, x) = ∑ u, F (e u) := by
  rw [← Fintype.sum_prod_type]
  exact (Fintype.sum_equiv e.toEquiv (fun u => F (e u)) F (fun u => rfl)).symm

theorem isUnit_symm_iff (p : ZMod W × ZMod N) :
    IsUnit (e.symm p) ↔ IsUnit p.1 ∧ IsUnit p.2 := by
  rw [← Prod.isUnit_iff]; exact MulEquiv.isUnit_map e.symm.toMulEquiv

theorem symm_sub (c : ZMod Q) (b : ZMod W) (x : ZMod N) :
    e.symm ((e c).1 - b, (e c).2 - x) = c - e.symm (b, x) := by
  have : ((e c).1 - b, (e c).2 - x) = e c - (b, x) := rfl
  rw [this, map_sub, RingEquiv.symm_apply_apply]

theorem card_eq_sum_boole {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    ((univ.filter P).card : ℝ) = ∑ a, if P a then (1 : ℝ) else 0 := by
  rw [sum_boole]

open Classical in
theorem monoCount_eq (Γ : Finset (ZMod Q)) (g : ZMod Q → Fin 3) (c : ZMod Q) :
    monoCount Γ g c = (univ.filter fun u => u ∈ Γ ∧ c - u ∈ Γ ∧ g u = g (c - u)).card := by
  unfold monoCount
  refine card_bij' (fun p _ => p.1) (fun u _ => (u, c - u)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_product] at hp
    simp only [mem_filter, mem_univ, true_and]
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
    have : c - p.1 = p.2 := by rw [← h3]; ring
    rw [this]; exact ⟨h1, h2, h4⟩
  · intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu
    simp only [mem_filter, mem_product]
    exact ⟨⟨hu.1, hu.2.1⟩, by ring, hu.2.2⟩
  · intro p hp
    simp only [mem_filter, mem_product] at hp
    ext
    · rfl
    · show c - p.1 = p.2; rw [← hp.2.1]; ring
  · intro u _; rfl

open Classical in
theorem rQ_eq (c : ZMod Q) :
    (rQ c : ℝ) = rR (e c).1 * unitPairs (ZMod N) (e c).2 := by
  have h1 : rQ c = (univ.filter fun u : ZMod Q => IsUnit u ∧ IsUnit (c - u)).card := by
    unfold rQ
    refine card_bij' (fun p _ => p.1) (fun u _ => (u, c - u)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_product, mem_unitsF] at hp
      simp only [mem_filter, mem_univ, true_and]
      have : c - p.1 = p.2 := by rw [← hp.2]; ring
      rw [this]; exact hp.1
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu
      simp only [mem_filter, mem_product, mem_unitsF]
      exact ⟨hu, by ring⟩
    · intro p hp
      simp only [mem_filter, mem_product] at hp
      ext
      · rfl
      · show c - p.1 = p.2; rw [← hp.2]; ring
    · intro u _; rfl
  rw [h1, card_eq_sum_boole]
  unfold rR unitPairs
  rw [card_eq_sum_boole, card_eq_sum_boole, sum_mul_sum,
    sum_split e (fun p => (if IsUnit p.1 ∧ IsUnit ((e c).1 - p.1) then (1 : ℝ) else 0) *
      (if IsUnit p.2 ∧ IsUnit ((e c).2 - p.2) then (1 : ℝ) else 0))]
  refine sum_congr rfl fun u _ => ?_
  have hu := isUnit_symm_iff e (e u)
  have hcu := isUnit_symm_iff e ((e c).1 - (e u).1, (e c).2 - (e u).2)
  rw [RingEquiv.symm_apply_apply] at hu
  rw [symm_sub, RingEquiv.symm_apply_apply] at hcu
  simp only at hcu
  by_cases hA : IsUnit u ∧ IsUnit (c - u)
  · have a1 := hu.mp hA.1; have a2 := hcu.mp hA.2
    rw [ite_eq_left hA, ite_eq_left ⟨a1.1, a2.1⟩, ite_eq_left ⟨a1.2, a2.2⟩, one_mul]
  · rw [ite_eq_right hA]
    by_cases h1 : IsUnit (e u).1 ∧ IsUnit ((e c).1 - (e u).1)
    · by_cases h2 : IsUnit (e u).2 ∧ IsUnit ((e c).2 - (e u).2)
      · exact absurd ⟨hu.mpr ⟨h1.1, h2.1⟩, hcu.mpr ⟨h1.2, h2.2⟩⟩ hA
      · rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

end split

section sigma

variable {Q W N : ℕ} [NeZero Q] [NeZero W] [NeZero N] (e : ZMod Q ≃+* ZMod W × ZMod N)
  (Γ : Finset (ZMod Q)) (hΓ : ∀ u ∈ Γ, IsUnit u) (g : ZMod Q → Fin 3)

/-- The colouring of `ZMod W × ZMod N` induced by `g`. -/
def colOf (b : ZMod W) (x : ZMod N) : Fin 3 := g (e.symm (b, x))

/-- The deletion predicate induced by `Γ`. -/
def delOf (b : ZMod W) (x : ZMod N) : Prop := e.symm (b, x) ∉ Γ

theorem nu_of_unit {x : ZMod N} (hx : IsUnit x) : nu N x = (N : ℝ) / Nat.totient N := by
  unfold nu; simp [hx]

include hΓ in
theorem rfib_of_mem {b : ZMod W} {x : ZMod N} (h : e.symm (b, x) ∈ Γ) (j : Fin 3) :
    rfib (colOf e g) (delOf e Γ) j b x =
      if g (e.symm (b, x)) = j then (N : ℝ) / Nat.totient N else 0 := by
  classical
  have hu := (isUnit_symm_iff e (b, x)).mp (hΓ _ h)
  unfold rfib colOf delOf
  simp only [hu.1, h, not_true_eq_false, not_false_eq_true, true_and]
  split_ifs <;> simp [nu_of_unit hu.2]

theorem rfib_of_not_mem {b : ZMod W} {x : ZMod N} (h : e.symm (b, x) ∉ Γ) (j : Fin 3) :
    rfib (colOf e g) (delOf e Γ) j b x = 0 := by
  classical
  unfold rfib delOf; simp [h]

include hΓ in
theorem sum_rfib_pair (c : ZMod Q) (b : ZMod W) (x : ZMod N) :
    ∑ j, rfib (colOf e g) (delOf e Γ) j b x *
        rfib (colOf e g) (delOf e Γ) j ((e c).1 - b) ((e c).2 - x) =
      ((N : ℝ) / Nat.totient N) ^ 2 *
        (if e.symm (b, x) ∈ Γ ∧ c - e.symm (b, x) ∈ Γ ∧
          g (e.symm (b, x)) = g (c - e.symm (b, x)) then 1 else 0) := by
  classical
  have hs := symm_sub e c b x
  by_cases h1 : e.symm (b, x) ∈ Γ
  · by_cases h2 : c - e.symm (b, x) ∈ Γ
    · have h2' : e.symm ((e c).1 - b, (e c).2 - x) ∈ Γ := by rw [hs]; exact h2
      simp only [rfib_of_mem e Γ hΓ g h1, rfib_of_mem e Γ hΓ g h2', hs]
      rw [Fin.sum_univ_three]
      generalize g (e.symm (b, x)) = t
      generalize g (c - e.symm (b, x)) = t'
      fin_cases t <;> fin_cases t' <;> simp [h1, h2, sq]
    · have h2' : e.symm ((e c).1 - b, (e c).2 - x) ∉ Γ := by rw [hs]; exact h2
      simp only [rfib_of_not_mem e Γ g h2', mul_zero, sum_const_zero]
      simp [h2]
  · simp only [rfib_of_not_mem e Γ g h1, zero_mul, sum_const_zero]
    simp [h1]

include hΓ in
/-- `Σ(c, z) = (N/φ(N)²)·#(monochromatic pairs of Γ summing to the class)`. -/
theorem sigmaF_eq (c : ZMod Q) :
    sigmaF (colOf e g) (delOf e Γ) (e c).1 (e c).2 =
      (N : ℝ) / (Nat.totient N : ℝ) ^ 2 * monoCount Γ g c := by
  classical
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  set F := fun j b x => rfib (colOf e g) (delOf e Γ) j b x *
    rfib (colOf e g) (delOf e Γ) j ((e c).1 - b) ((e c).2 - x)
  have h1 : sigmaF (colOf e g) (delOf e Γ) (e c).1 (e c).2 =
      (N : ℝ)⁻¹ * ∑ b, ∑ x, ∑ j, F j b x := by
    unfold sigmaF nconv
    simp only [F, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]
  rw [h1]
  simp only [F, sum_rfib_pair e Γ hΓ g c]
  rw [sum_split e (fun p => ((N : ℝ) / Nat.totient N) ^ 2 *
    (if e.symm p ∈ Γ ∧ c - e.symm p ∈ Γ ∧ g (e.symm p) = g (c - e.symm p) then 1 else 0))]
  simp only [RingEquiv.symm_apply_apply]
  rw [← mul_sum, ← card_eq_sum_boole, ← monoCount_eq]
  field_simp

end sigma

section beta

variable {Q W N : ℕ} [NeZero Q] [NeZero W] [NeZero N] (e : ZMod Q ≃+* ZMod W × ZMod N)
  (Γ : Finset (ZMod Q)) (hΓ : ∀ u ∈ Γ, IsUnit u)

theorem card_unitsF_zmod (n : ℕ) [NeZero n] : ((unitsF (ZMod n)).card : ℝ) = Nat.totient n := by
  rw [card_unitsF_eq, ZMod.card_units_eq_totient]

include hΓ in
theorem sum_betaF_le (hWN : W.Coprime N) (hQ : W * N = Q) {ε : ℝ}
    (hcard : (1 - ε) * (Nat.totient Q : ℝ) ≤ Γ.card) :
    ∑ b ∈ unitsF (ZMod W), betaF (delOf e Γ) b ≤ ε * (unitsF (ZMod W)).card := by
  classical
  have hφN : (0 : ℝ) < Nat.totient N := totient_pos'
  -- each `β_b` counts deleted units
  have hb : ∀ b, betaF (delOf e Γ) b = (Nat.totient N : ℝ)⁻¹ *
      ∑ x, (if IsUnit x ∧ e.symm (b, x) ∉ Γ then (1 : ℝ) else 0) := fun b => by
    unfold betaF mean delOf
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : IsUnit x
    · by_cases hm : e.symm (b, x) ∈ Γ
      · simp [hm]
      · simp only [hm, not_false_eq_true, ite_true, hx, and_self, nu_of_unit hx]
        have : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
        field_simp
    · unfold nu; simp [hx]
  have hsum : ∑ b ∈ unitsF (ZMod W), ∑ x, (if IsUnit x ∧ e.symm (b, x) ∉ Γ then (1 : ℝ) else 0) =
      ∑ u, (if IsUnit u ∧ u ∉ Γ then (1 : ℝ) else 0) := by
    have h1 : ∑ b ∈ unitsF (ZMod W), ∑ x, (if IsUnit x ∧ e.symm (b, x) ∉ Γ then (1 : ℝ) else 0) =
        ∑ b, ∑ x, (if IsUnit b ∧ IsUnit x ∧ e.symm (b, x) ∉ Γ then (1 : ℝ) else 0) := by
      unfold unitsF
      rw [sum_filter]
      refine sum_congr rfl fun b _ => ?_
      by_cases hb : IsUnit b
      · rw [ite_eq_left hb]; simp [hb]
      · rw [ite_eq_right hb]; simp [hb]
    rw [h1, sum_split e (fun p => if IsUnit p.1 ∧ IsUnit p.2 ∧ e.symm p ∉ Γ then (1 : ℝ) else 0)]
    refine sum_congr rfl fun u _ => ?_
    have hu := isUnit_symm_iff e (e u)
    rw [RingEquiv.symm_apply_apply] at hu
    simp only [RingEquiv.symm_apply_apply]
    by_cases h : IsUnit u
    · have := hu.mp h; simp [h, this.1, this.2]
    · have : ¬ (IsUnit (e u).1 ∧ IsUnit (e u).2) := fun h' => h (hu.mpr h')
      by_cases h1 : IsUnit (e u).1
      · have h2 : ¬ IsUnit (e u).2 := fun h2 => this ⟨h1, h2⟩
        simp [h, h2]
      · simp [h, h1]
  -- the deleted units of `Q`
  have hdel : ∑ u, (if IsUnit u ∧ u ∉ Γ then (1 : ℝ) else 0) = Nat.totient Q - Γ.card := by
    have hsub : Γ ⊆ unitsF (ZMod Q) := fun u hu => (mem_unitsF _).mpr (hΓ u hu)
    rw [← card_eq_sum_boole]
    have : univ.filter (fun u => IsUnit u ∧ u ∉ Γ) = unitsF (ZMod Q) \ Γ := by
      ext u; simp [mem_unitsF]
    rw [this, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub), card_unitsF_zmod]
  have hφ : (Nat.totient Q : ℝ) = Nat.totient W * Nat.totient N := by
    rw [← hQ, Nat.totient_mul hWN]; push_cast; ring
  rw [sum_congr rfl fun b _ => hb b, ← mul_sum, hsum, hdel, card_unitsF_zmod]
  rw [inv_mul_le_iff₀ hφN]
  rw [hφ] at hcard
  nlinarith

end beta

theorem PiL_nonneg (L : ℕ) : 0 ≤ PiL L := by
  unfold PiL
  refine prod_nonneg fun l hl => ?_
  simp only [mem_filter, mem_Icc] at hl
  have : (3 : ℝ) ≤ l := by exact_mod_cast hl.1.1
  rw [sub_nonneg, div_le_one (by linarith)]; linarith

theorem PiL_le_one (L : ℕ) : PiL L ≤ 1 := by
  unfold PiL
  refine prod_le_one₀ (fun l hl => ?_) (fun l hl => ?_)
  · simp only [mem_filter, mem_Icc] at hl
    have : (3 : ℝ) ≤ l := by exact_mod_cast hl.1.1
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  · simp only [mem_filter, mem_Icc] at hl
    have : (3 : ℝ) ≤ l := by exact_mod_cast hl.1.1
    have : 0 ≤ 2 / (l : ℝ) := by positivity
    linarith


theorem tau_mul_le {K D W : ℝ} (hK : 0 ≤ K) (hD : 0 < D) (hWD : W ≤ D) :
    K / (2 * D) * W ≤ K / 2 := by
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem gain_arith {P pp t s d e : ℝ} (hP : 1 / (2 * 10 ^ 8) ≤ P) (hpp : P ≤ pp)
    (ht : t ≤ P * (1 / 4000) / 16 / 2) (hse : s + e ≤ 1 / 10 ^ 14) (hd : d ≤ 6 / 10 ^ 33) :
    1 / 3 + P * (1 / 4000) * 9 / 20 ≤ 1 / 3 + pp * (1 / 4000) / 2 -
      2001 * (P * (1 / 4000) * (1 / 4000) / 128) - t - s - d - e := by
  nlinarith

/-- **Proposition 3.6** (`T^{pop-rob}`), proved. -/
theorem prop36 : Prop36 := by
  classical
  intro Q W Q₂ D _ hWQ hcop h4 hWD hWp hQp Γ g hΓ hcard
  have hW0 : W ≠ 0 := by rintro rfl; simp at hWQ; exact NeZero.ne Q hWQ.symm
  have hQ0 : Q₂ ≠ 0 := by rintro rfl; simp at hWQ; exact NeZero.ne Q hWQ.symm
  have : NeZero W := ⟨hW0⟩
  have : NeZero Q₂ := ⟨hQ0⟩
  have hL1 : (3 : ℕ) ≤ L1 := by norm_num [L1]
  have h2Q : ¬ 2 ∣ Q₂ := fun h => by
    have := hQp 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, hQ0⟩); omega
  have h3Q : ¬ 3 ∣ Q₂ := fun h => by
    have := hQp 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h, hQ0⟩); omega
  have hc2 : Nat.Coprime 2 Q₂ := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2Q
  have hc3 : Nat.Coprime 3 Q₂ := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3Q
  have hQ6 : Q₂.Coprime 6 :=
    (Nat.coprime_mul_iff_left.mpr ⟨hc2, hc3⟩ : Nat.Coprime (2 * 3) Q₂).symm
  have h2M : 2 ∣ Q := hWQ ▸ dvd_mul_of_dvd_left (dvd_trans (by norm_num) h4) Q₂
  obtain ⟨S, hk, hpp⟩ := lemmaM W h4
  have hppL : PiL L1 ≤ S.pp := hpp ▸ PiL_le_pp hWp
  have hP0 := PiL_nonneg L1
  have hP1 := PiL_le_one L1
  have hPlo := PiL_L1_ge
  have e : ZMod Q ≃+* ZMod W × ZMod Q₂ :=
    (ZMod.ringEquivCongr hWQ.symm).trans (ZMod.chineseRemainder hcop)
  -- constants
  have hcP : cW = cPrime := by unfold cW cPrime; norm_num
  have hc' : cPrime = 1 / 4000 := by unfold cPrime; norm_num
  have hD : (0 : ℝ) < D := by
    have : 4 ≤ W := Nat.le_of_dvd (Nat.pos_of_ne_zero hW0) h4
    exact_mod_cast (show 0 < D by omega)
  have hWDr : (W : ℝ) ≤ D := by exact_mod_cast hWD
  have hK0 : 0 ≤ Kpop := by unfold Kpop; rw [hc']; positivity
  have hτ : 0 ≤ tauD D := by unfold tauD; positivity
  have hτW : tauD D * Fintype.card (ZMod W) ≤ Kpop / 2 := by
    rw [ZMod.card]; unfold tauD; exact tau_mul_le hK0 hD hWDr
  have h2τ : 2 * tauD D * Fintype.card (ZMod W) ≤ cW := by
    have : Kpop ≤ cW := by
      unfold Kpop; rw [hcP, hc']
      have := mul_le_mul_of_nonneg_right hP1 (show (0 : ℝ) ≤ 1 / 4000 / 16 by norm_num)
      linarith
    linarith
  have hε0 : 0 ≤ eps0 := by unfold eps0; rw [hc']; positivity
  have hβ := sum_betaF_le e Γ hΓ hcop hWQ hcard
  have hcore := rcore S (colOf e g) (delOf e Γ) hk (le_trans hP0 hppL) hQ6 (small_he hQp)
    (small_hv hQp) hτ h2τ hε0 hβ
  have herr := small_err hQp (N := Q₂)
  have hδ := er_sub_one_le hQp (N := Q₂)
  -- even classes
  have hE : ∀ c : ZMod Q, c ∈ evenClasses Q ↔ (e c).1 ∈ evensF (ZMod W) := fun c => by
    have : c ∈ evenClasses Q ↔ Even c.val := by simp [evenClasses]
    rw [this, even_val_iff h2M, mem_evensF_map e, evensF_prod, mem_product, evensF_odd' hc2]
    simp
  have hcardE : ((evenClasses Q).card : ℝ) = (evensF (ZMod W)).card * Q₂ := by
    have : evenClasses Q = evensF (ZMod Q) := by
      ext c; rw [← even_val_iff h2M]; simp [evenClasses]
    rw [this, card_evensF_map e, evensF_prod, card_product, evensF_odd' hc2, card_univ,
      ZMod.card]
    push_cast; ring
  -- popular pairs give popular classes
  have hφ : (0 : ℝ) < (Q₂ : ℝ) / (Nat.totient Q₂ : ℝ) ^ 2 := by
    have := totient_pos' (N := Q₂)
    have : (0 : ℝ) < Q₂ := by exact_mod_cast Nat.pos_of_ne_zero hQ0
    positivity
  have hpop : ∀ c : ZMod Q, (e c).2 ∈ popSet (colOf e g) (delOf e Γ) (tauD D) (e c).1 →
      tauD D * rQ c ≤ monoCount Γ g c := fun c hc => by
    simp only [popSet, mem_filter, mem_univ, true_and] at hc
    rw [sigmaF_eq e Γ hΓ g c, nconv_nu] at hc
    rw [rQ_eq e c]
    have : (Q₂ : ℝ) / (Nat.totient Q₂ : ℝ) ^ 2 * (tauD D * (rR (e c).1 *
        unitPairs (ZMod Q₂) (e c).2)) ≤ (Q₂ : ℝ) / (Nat.totient Q₂ : ℝ) ^ 2 * monoCount Γ g c := by
      linarith
    exact le_of_mul_le_mul_left this hφ
  have hcov : ∑ c ∈ evensF (ZMod W),
      ((popSet (colOf e g) (delOf e Γ) (tauD D) c).card : ℝ) ≤
      (#{c ∈ evenClasses Q | tauD D * rQ c ≤ monoCount Γ g c} : ℕ) := by
    have hsum : ∑ c ∈ evensF (ZMod W), (popSet (colOf e g) (delOf e Γ) (tauD D) c).card =
        ((evensF (ZMod W) ×ˢ (univ : Finset (ZMod Q₂))).filter
          (fun p => p.2 ∈ popSet (colOf e g) (delOf e Γ) (tauD D) p.1)).card := by
      rw [card_filter, sum_product]
      refine sum_congr rfl fun c _ => ?_
      rw [show popSet (colOf e g) (delOf e Γ) (tauD D) c =
        univ.filter (fun y => y ∈ popSet (colOf e g) (delOf e Γ) (tauD D) c) by ext; simp,
        card_filter]
    have hle : ((evensF (ZMod W) ×ˢ (univ : Finset (ZMod Q₂))).filter
        (fun p => p.2 ∈ popSet (colOf e g) (delOf e Γ) (tauD D) p.1)).card ≤
        #{c ∈ evenClasses Q | tauD D * rQ c ≤ monoCount Γ g c} := by
      refine card_le_card_of_injOn (fun p => e.symm p) ?_ ?_
      · intro p hp
        simp only [coe_filter, mem_product, mem_univ, and_true, Set.mem_ofPred_eq] at hp
        simp only [coe_filter, Set.mem_ofPred_eq]
        have he' : e (e.symm p) = p := RingEquiv.apply_symm_apply e p
        refine ⟨(hE _).mpr (by rw [he']; exact hp.1), hpop _ (by rw [he']; exact hp.2)⟩
      · intro p _ q _ h
        exact e.symm.injective h
    rw [← Nat.cast_sum, hsum]
    exact_mod_cast hle
  -- conclude
  have hK : (0 : ℝ) < (evensF (ZMod W)).card := by
    exact_mod_cast card_pos.mpr ⟨2 * 1, (mem_evensF _).mpr ⟨1, rfl⟩⟩
  have hQr : (0 : ℝ) < Q₂ := by exact_mod_cast Nat.pos_of_ne_zero hQ0
  rw [hcardE]
  have hsumdiv : ((evensF (ZMod W)).card : ℝ)⁻¹ * ∑ c ∈ evensF (ZMod W),
      ((popSet (colOf e g) (delOf e Γ) (tauD D) c).card : ℝ) / Q₂ =
      (∑ c ∈ evensF (ZMod W), ((popSet (colOf e g) (delOf e Γ) (tauD D) c).card : ℝ)) /
        ((evensF (ZMod W)).card * Q₂) := by
    rw [← sum_div]; field_simp
  rw [hsumdiv, le_div_iff₀ (by positivity)] at hcore
  have hgain : 1 / 3 + gammaR ≤ 1 / 3 + S.pp * cW / 2 - 2001 * eps0 -
      tauD D * Fintype.card (ZMod W) - Real.sqrt (energyRatio Q₂ - 1) -
        (energyRatio Q₂ - 1) - e6 Q₂ := by
    unfold gammaR eps0
    unfold Kpop at hτW
    rw [hcP, hc']
    rw [hc'] at hτW
    exact gain_arith hPlo hppL hτW herr hδ
  calc _ ≤ (1 / 3 + S.pp * cW / 2 - 2001 * eps0 - tauD D * Fintype.card (ZMod W) -
        Real.sqrt (energyRatio Q₂ - 1) - (energyRatio Q₂ - 1) - e6 Q₂) *
        ((evensF (ZMod W)).card * Q₂) :=
        mul_le_mul_of_nonneg_right hgain (by positivity)
    _ ≤ _ := hcore
    _ ≤ _ := hcov

end RamseyGoldbach
