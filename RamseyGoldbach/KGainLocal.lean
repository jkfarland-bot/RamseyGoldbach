module

public import RamseyGoldbach.KCore
public import RamseyGoldbach.GammaGLocal

@[expose] public section

/-!
# A gain over `1/nc` for `nc ≥ 4` colours: the local theorem (30 Dec 2026)

`nc`-colour copies (suffix `K`) of the robust Steps 2–4 of Proposition 3.6
(`RobustAssembly.lean`, `GammaGLocal.lean`), with an abstract fibre theorem: fibres of top
density `m ∈ [mlo, 23/24]` have `μ(C_{tf}(a)) ≥ m + cF`.

* `tSetK`, `tSet_subK`, `rstep12K`: Step 2 (fibre popularity threshold `tf`);
* `rfibre_boundGK`: Steps 3–4(a) (`mlo · nc ≤ 0.999`: a non-bad fibre has a colour of density `≥ mlo`);
* `two_point_gainK`, `box_boundGK`, `mono_boundGK`: Step 4(b) for `nc ≥ 4` colours: a two-point
  box with an almost monochromatic point (`> 23/24`) gains `1/16` in monochromatic mass over the
  Cauchy–Schwarz bound `1/nc` (exact minimum `(23nc/24 − 2)²/(4nc(nc−1))`, `≥ 1/16` for `nc ≥ 4`);
* `rcoreGK`: the box-level statement, share `1/nc + min(pp/16, σ cF) − 2002 ε₀ − τ|R| − η^{1/2} − η − e₆`.
-/

namespace RamseyGoldbach.Box

open Finset Sparse

set_option linter.unusedSectionVars false

variable {nc : ℕ} [NeZero nc]

section boxK

variable {X Ω : Type*} [Fintype X] [DecidableEq X] [Fintype Ω]

/-- The real-number core of Step 4(b) for `nc ≥ 4` colours: two points, one of them almost
monochromatic, gain `1/4` over Cauchy–Schwarz. With `s = a + b`, `T = ∑ s`, `x = s_k`:
`∑ s² − T²/nc ≥ ((nc−1)x − (T − x))²/(nc(nc−1)) ≥ (23nc/24 − 2)²/(nc(nc−1)) ≥ 1/4`. -/
theorem two_point_gainK (hnc : 4 ≤ nc) {a b : Fin nc → ℝ} (ha0 : ∀ j, 0 ≤ a j)
    (hb0 : ∀ j, 0 ≤ b j) (ha1 : ∑ j, a j ≤ 1) (hb1 : ∑ j, b j ≤ 1) {k : Fin nc}
    (hk : 23 / 24 < a k) :
    (∑ j, (a j + b j)) ^ 2 / nc + 1 / 4 ≤ ∑ j, (a j + b j) ^ 2 := by
  classical
  set s : Fin nc → ℝ := fun j => a j + b j
  have hs0 : ∀ j, 0 ≤ s j := fun j => add_nonneg (ha0 j) (hb0 j)
  have hT2 : ∑ j, s j ≤ 2 := by simp only [s, sum_add_distrib]; linarith
  have hsk : 23 / 24 < s k := by have := hb0 k; simp only [s]; linarith
  set y := ∑ j ∈ univ.erase k, s j
  have hy0 : 0 ≤ y := sum_nonneg fun j _ => hs0 j
  have hT : ∑ j, s j = s k + y := (add_sum_erase _ _ (mem_univ k)).symm
  have hQ : ∑ j, s j ^ 2 = s k ^ 2 + ∑ j ∈ univ.erase k, s j ^ 2 :=
    (add_sum_erase _ (fun j => s j ^ 2) (mem_univ k)).symm
  have hcard : ((univ.erase k).card : ℝ) = nc - 1 := by
    rw [card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin]
    have : 1 ≤ nc := by omega
    push_cast [this]; ring
  have hcs : y ^ 2 ≤ (nc - 1) * ∑ j ∈ univ.erase k, s j ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := univ.erase k) (f := s)
    rw [hcard] at this; exact this
  have hn : (4 : ℝ) ≤ nc := by exact_mod_cast hnc
  set n := (nc : ℝ)
  have hn1 : 0 < n - 1 := by linarith
  have hrest : y ^ 2 / (n - 1) ≤ ∑ j ∈ univ.erase k, s j ^ 2 := by
    rw [div_le_iff₀ hn1]; linarith
  show (∑ j, s j) ^ 2 / n + 1 / 4 ≤ ∑ j, s j ^ 2
  rw [hT, hQ]
  set x := s k
  have hxy : x + y ≤ 2 := by linarith
  -- `x² + y²/(n-1) − (x+y)²/n = ((n−1)x − y)²/(n(n−1))`
  have hid : x ^ 2 + y ^ 2 / (n - 1) - (x + y) ^ 2 / n = ((n - 1) * x - y) ^ 2 / (n * (n - 1)) := by
    field_simp; ring
  have hlin : 23 * n / 24 - 2 ≤ (n - 1) * x - y := by nlinarith
  have hpos : 0 ≤ 23 * n / 24 - 2 := by linarith
  have hsq : (23 * n / 24 - 2) ^ 2 ≤ ((n - 1) * x - y) ^ 2 := pow_le_pow_left₀ hpos hlin 2
  have hq : n * (n - 1) / 4 ≤ (23 * n / 24 - 2) ^ 2 := by nlinarith
  have hfin : 1 / 4 ≤ ((n - 1) * x - y) ^ 2 / (n * (n - 1)) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  linarith

omit [Fintype X] in
/-- The box bound for `nc ≥ 4` colours, with a gain `1/32 · #{big points}` on a two-point box. -/
theorem box_boundGK (hnc : 4 ≤ nc) (α : Fin nc → X → ℝ) (h0 : ∀ j x, 0 ≤ α j x)
    (h1 : ∀ x, ∑ j, α j x ≤ 1)
    (S : Finset X) (hS : S.Nonempty) (big : Finset X)
    (hbig : ∀ x ∈ big, ∃ j, 23 / 24 < α j x) (two : Prop) [Decidable two]
    (htwo : two → S.card = 2) :
    1 / nc - 2 * ((S.card : ℝ)⁻¹ * ∑ u ∈ S, (1 - ∑ j, α j u)) +
        (if two then 1 / 32 * ((S ∩ big).card : ℝ) else 0) ≤
      ((S.card : ℝ) ^ 2)⁻¹ * ∑ j, (∑ u ∈ S, α j u) ^ 2 := by
  have hbase := KCol.box_boundK α h1 S hS
  split_ifs with ht
  · have h2 := htwo ht
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp h2
    by_cases hbig' : ({u, v} ∩ big).Nonempty
    · obtain ⟨x, hx⟩ := hbig'
      obtain ⟨hxuv, hxb⟩ := mem_inter.mp hx
      obtain ⟨k, hk⟩ := hbig x hxb
      have hsum : ∀ j, ∑ y ∈ ({u, v} : Finset X), α j y = α j u + α j v := fun j =>
        Finset.sum_pair huv
      have hc2 : (({u, v} : Finset X).card : ℝ) = 2 := by
        rw [card_pair huv]; norm_num
      have hcard : (({u, v} ∩ big).card : ℝ) ≤ 2 := by
        exact_mod_cast (card_le_card inter_subset_left).trans (card_pair huv).le
      have gain : (∑ j, (α j u + α j v)) ^ 2 / nc + 1 / 4 ≤ ∑ j, (α j u + α j v) ^ 2 := by
        rcases mem_insert.mp hxuv with rfl | hxv
        · exact two_point_gainK hnc (h0 · x) (h0 · v) (h1 x) (h1 v) hk
        · rw [mem_singleton.mp hxv] at hk
          have := two_point_gainK hnc (h0 · v) (h0 · u) (h1 v) (h1 u) hk
          simpa only [add_comm (α _ v)] using this
      have hTe : ∑ y ∈ ({u, v} : Finset X), (1 - ∑ j, α j y) = 2 - ∑ j, (α j u + α j v) := by
        rw [Finset.sum_pair huv, sum_add_distrib]; ring
      simp_rw [hsum, hc2, hTe]
      set T := ∑ j, (α j u + α j v)
      have hT2 : T ≤ 2 := by
        simp only [T, sum_add_distrib]; linarith [h1 u, h1 v]
      have hn : (4 : ℝ) ≤ nc := by exact_mod_cast hnc
      have hT0 : 0 ≤ T := sum_nonneg fun j _ => add_nonneg (h0 j u) (h0 j v)
      -- `T²/(4nc) ≥ 1/nc − (2 − T)`
      have hcs : 1 / (nc : ℝ) - (2 - T) ≤ T ^ 2 / nc / 4 := by
        rw [show 1 / (nc : ℝ) - (2 - T) = (1 - (2 - T) * nc) / nc by field_simp,
          show T ^ 2 / (nc : ℝ) / 4 = (T ^ 2 / 4) / nc by ring]
        apply div_le_div_of_nonneg_right _ (by linarith)
        nlinarith
      have e1 : (1 : ℝ) / nc - 2 * ((2 : ℝ)⁻¹ * (2 - T)) = 1 / nc - (2 - T) := by ring
      rw [e1]
      have : ((2 : ℝ) ^ 2)⁻¹ * ∑ j, (α j u + α j v) ^ 2 ≥ T ^ 2 / nc / 4 + 1 / 16 := by
        rw [show ((2 : ℝ) ^ 2)⁻¹ = 1 / 4 by norm_num]; linarith
      linarith
    · rw [not_nonempty_iff_eq_empty.mp hbig', card_empty]
      simpa using hbase
  · simpa using hbase

/-- **Step 4(b) for `nc ≥ 4` colours.** -/
theorem mono_boundGK (hnc : 4 ≤ nc) (w : Ω → ℝ) (B : Ω → Finset X) (U : Finset X)
    (hU : U.Nonempty)
    (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (hB : ∀ ω, (B ω).Nonempty)
    (hBU : ∀ ω, B ω ⊆ U) (hmarg : ∀ x ∈ U, margin w B x = 1 / U.card)
    (Ω₀ : Finset Ω) (h2 : ∀ ω ∈ Ω₀, (B ω).card = 2) (pp : ℝ)
    (hev : ∀ x ∈ U, ∑ ω ∈ Ω₀, w ω * (if x ∈ B ω then 1 else 0) / 2 = pp / U.card)
    (α : Fin nc → X → ℝ) (h0 : ∀ j x, 0 ≤ α j x) (h1 : ∀ x, ∑ j, α j x ≤ 1) :
    1 / nc - 2 * ((U.card : ℝ)⁻¹ * ∑ x ∈ U, (1 - ∑ j, α j x)) +
        pp / 16 * ((#{x ∈ U | ∃ j, 23 / 24 < α j x} : ℕ) / (U.card : ℝ)) ≤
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
  have key : ∀ ω, w ω * (1 / nc - 2 * (((B ω).card : ℝ)⁻¹ * ∑ u ∈ B ω, (1 - ∑ j, α j u)) +
      (if ω ∈ Ω₀ then 1 / 32 * ((B ω ∩ big).card : ℝ) else 0)) ≤
      w ω / ((B ω).card : ℝ) ^ 2 * ∑ j, (∑ u ∈ B ω, α j u) ^ 2 := fun ω => by
    have := mul_le_mul_of_nonneg_left (box_boundGK hnc α h0 h1 (B ω) (hB ω) big hbig (ω ∈ Ω₀)
      (h2 ω)) (hw0 ω)
    calc _ ≤ _ := this
      _ = _ := by ring
  refine le_trans ?_ (sum_le_sum fun ω _ => key ω)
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
  have tev : ∑ ω, w ω * (if ω ∈ Ω₀ then 1 / 32 * ((B ω ∩ big).card : ℝ) else 0) =
      pp / 16 * ((big.card : ℝ) / U.card) := by
    have e1 : ∀ ω, w ω * (if ω ∈ Ω₀ then 1 / 32 * ((B ω ∩ big).card : ℝ) else 0) =
        if ω ∈ Ω₀ then ∑ x ∈ big, 1 / 16 * (w ω * (if x ∈ B ω then 1 else 0) / 2) else 0 :=
      fun ω => by
        split_ifs
        · rw [← mul_sum, ← sum_div, ← mul_sum, sum_boole, filter_mem_eq_inter, inter_comm]
          ring
        · ring
    simp_rw [e1]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_comm]
    have : ∀ x ∈ big, ∑ ω ∈ Ω₀, 1 / 16 * (w ω * (if x ∈ B ω then 1 else 0) / 2) =
        1 / 16 * (pp / U.card) := fun x hx => by
      rw [← mul_sum, hev x (mem_filter.mp hx).1]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
    ring
  have t1 : ∑ ω, w ω * (1 / nc : ℝ) = 1 / nc := by rw [← sum_mul, hw1, one_mul]
  apply le_of_eq
  rw [← tev, ← tβ]
  conv_lhs => rw [← t1]
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun ω _ => by ring

end boxK

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] {N : ℕ} [NeZero N]

section steptwoK

variable (S : BoxSys R) (col : R → ZMod N → Fin nc) (del : R → ZMod N → Prop)

open Classical in
/-- `C_{tf}` of the fibres over `x`, minus `{ν⋆ν > 2}` (Step 2, `nc` colours, threshold `tf`). -/
noncomputable def tSetK (tf : ℝ) (x : R) : Finset (ZMod N) :=
  univ.filter fun z => (∃ j, tf ≤ nconv (rfibK col del j x) (rfibK col del j x) z) ∧
    nconv (nu N) (nu N) z ≤ 2

/-- `S_x = ∑_j α_j(x)²`. -/
noncomputable def rSxK (x : R) : ℝ := ∑ j, mean (rfibK col del j x) ^ 2

theorem tSet_subK {τ tf : ℝ} (hτ : 0 ≤ τ) (h2τ : 2 * τ * Fintype.card R ≤ tf) (x : R) :
    tSetK col del tf x ⊆ popSetK col del τ (x + x) := by
  classical
  intro z hz
  simp only [tSetK, mem_filter, mem_univ, true_and] at hz
  obtain ⟨⟨j, hj⟩, h2⟩ := hz
  simp only [popSetK, mem_filter, mem_univ, true_and]
  have hnn := nconv_nonneg (nu_nonneg (N := N)) nu_nonneg z
  have hr := rR_leK (x + x)
  have hr0 := rR_nonnegK (x + x)
  have h1 : τ * rRK (x + x) * nconv (nu N) (nu N) z ≤ tf := by
    calc _ ≤ τ * Fintype.card R * 2 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hr hτ) h2 hnn (by positivity)
      _ ≤ tf := by linarith
  refine h1.trans (hj.trans ?_)
  unfold sigmaFK
  have hb : nconv (rfibK col del j x) (rfibK col del j x) z ≤
      ∑ b, nconv (rfibK col del j b) (rfibK col del j (x + x - b)) z := by
    have := single_le_sum (f := fun b => nconv (rfibK col del j b) (rfibK col del j (x + x - b)) z)
      (fun b _ => nconv_nonneg (rfib_nonnegK col del j b) (rfib_nonnegK col del j _) z) (mem_univ x)
    simpa only [add_sub_cancel_right] using this
  refine hb.trans (single_le_sum (f := fun j => ∑ b, nconv (rfibK col del j b)
    (rfibK col del j (x + x - b)) z) (fun j _ => sum_nonneg fun b _ => nconv_nonneg
      (rfib_nonnegK col del j b) (rfib_nonnegK col del j _) z) (mem_univ j))

/-- **Steps 1–2 for one class (robust).** -/
theorem rstep12K {τ tf : ℝ} (hτ : 0 ≤ τ) (h2τ : 2 * τ * Fintype.card R ≤ tf) {c : R}
    (hc : c ∈ evensF R) :
    rPcK S col del c - Real.sqrt (energyRatio N - 1) - τ * rRK c +
        ((evensF R).card : ℝ) / Fintype.card R *
          ∑ x ∈ (unitsF R).filter (fun x => x + x = c),
            (((tSetK col del tf x).card : ℝ) / N - rSxK col del x) ≤
      ((popSetK col del τ c).card : ℝ) / N := by
  classical
  have h1 := rstep1K S col del hτ hc
  have hη := Real.sqrt_nonneg (energyRatio N - 1)
  have hτr : 0 ≤ τ * rRK c := mul_nonneg hτ (rR_nonnegK c)
  by_cases hne : ((unitsF R).filter (fun x => x + x = c)).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨hx₀u, hx₀c⟩ := mem_filter.mp hx₀
    have hx₀u' := (mem_unitsF R).mp hx₀u
    have hc2 : c = 2 * x₀ := by rw [← hx₀c]; ring
    set F := (unitsF R).filter (fun x => x + x = c)
    set K := ((evensF R).card : ℝ)
    have hK : 0 < K := by
      have : 0 < (evensF R).card := card_pos.mpr ⟨c, hc⟩
      show (0 : ℝ) < ((evensF R).card : ℝ)
      exact_mod_cast this
    have hR : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
    have hF := S.sum_rho_diag hx₀u' hc2 (fun _ _ => 1)
    simp only [mul_one] at hF
    rw [S.sumE c hc, sum_const, nsmul_eq_mul] at hF
    have hP := S.sum_rho_diag hx₀u' hc2
      (fun x y => ∑ j, mean (rfibK col del j x) * mean (rfibK col del j y))
    have hPc : rPcK S col del c = K / Fintype.card R * ∑ x ∈ F, rSxK col del x := by
      unfold rPcK; rw [hP, ← sum_div, mul_div_assoc', div_mul_eq_mul_div]
      congr 2
      refine sum_congr rfl fun x _ => ?_
      unfold rSxK; simp only [sq]
    have hT : ∀ x ∈ F, ((tSetK col del tf x).card : ℝ) / N ≤
        ((popSetK col del τ c).card : ℝ) / N := by
      intro x hx
      obtain ⟨_, hxc⟩ := mem_filter.mp hx
      have := card_le_card (tSet_subK col del hτ h2τ x)
      rw [hxc] at this
      gcongr
    have hsum : ∑ x ∈ F, ((tSetK col del tf x).card : ℝ) / N ≤
        F.card * (((popSetK col del τ c).card : ℝ) / N) := by
      rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hT
    have hFc : (F.card : ℝ) = Fintype.card R / K := by
      field_simp at hF; exact hF.symm
    rw [sum_sub_distrib, hPc]
    have : K / Fintype.card R * ∑ x ∈ F, ((tSetK col del tf x).card : ℝ) / N ≤
        ((popSetK col del τ c).card : ℝ) / N := by
      calc _ ≤ K / Fintype.card R * (F.card * (((popSetK col del τ c).card : ℝ) / N)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = _ := by rw [hFc]; field_simp
    nlinarith
  · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty, mul_zero, add_zero]
    exact h1

end steptwoK

section fibreGK

variable (col : R → ZMod N → Fin nc) (del : R → ZMod N → Prop)

/-- **Steps 3–4(a), `nc` colours, abstract fibre theorem (threshold `tf`, gain `cF` above density `mlo`).** -/
theorem rfibre_boundGK {tf cF mlo : ℝ} (htf : tf ≤ cW) (hmlo : mlo * nc ≤ 999 / 1000) (hWG : ∀ a : ZMod N → ℝ, (∀ x, 0 ≤ a x) → (∀ x, a x ≤ nu N x) → mlo ≤ mean a →
      mean a ≤ 23 / 24 → mean a + cF ≤ (#{z : ZMod N | tf ≤ nconv a a z} : ℝ) / N)
    {x : R} (hx : IsUnit x) :
    (if ∃ j, 23 / 24 < mean (rfibK col del j x) then -e6 N
      else if betaFK del x ≤ 1 / 1000 then cF else -1) - (energyRatio N - 1) ≤
      ((tSetK col del tf x).card : ℝ) / N - rSxK col del x := by
  classical
  obtain ⟨j₀, -, hj₀⟩ := exists_max_image univ (fun j => mean (rfibK col del j x)) univ_nonempty
  set α := fun j => mean (rfibK col del j x)
  have hα0 : ∀ j, 0 ≤ α j := fun j => mean_rfib_nonnegK col del j x
  have hsum : ∑ j, α j = 1 - betaFK del x := sum_mean_rfib_unitK col del hx
  have hsum1 : ∑ j, α j ≤ 1 := sum_mean_rfib_leK col del x
  set m := α j₀
  have hm0 : 0 ≤ m := hα0 j₀
  have hS : rSxK col del x ≤ m := by
    unfold rSxK
    calc ∑ j, mean (rfibK col del j x) ^ 2 ≤ ∑ j, m * α j :=
          sum_le_sum fun j _ => by
            rw [sq]; exact mul_le_mul_of_nonneg_right (hj₀ j (mem_univ _)) (hα0 j)
      _ = m * ∑ j, α j := by rw [mul_sum]
      _ ≤ m := by nlinarith
  have hm1 : m ≤ 1 := (single_le_sum (fun j _ => hα0 j) (mem_univ j₀)).trans hsum1
  have hm3 : ∑ j, α j ≤ nc * m := by
    have : ∑ j, α j ≤ ∑ _j : Fin nc, m := sum_le_sum fun j _ => hj₀ j (mem_univ _)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this; exact this
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hsub : ((#{z : ZMod N | tf ≤ nconv (rfibK col del j₀ x) (rfibK col del j₀ x) z} : ℕ) : ℝ) -
      (#{z : ZMod N | 2 < nconv (nu N) (nu N) z} : ℕ) ≤ (tSetK col del tf x).card := by
    have : #{z : ZMod N | tf ≤ nconv (rfibK col del j₀ x) (rfibK col del j₀ x) z} ≤
        (tSetK col del tf x).card + #{z : ZMod N | 2 < nconv (nu N) (nu N) z} := by
      refine (card_le_card fun z hz => ?_).trans (card_union_le _ _)
      simp only [mem_filter, mem_univ, true_and] at hz
      simp only [mem_union, tSetK, mem_filter, mem_univ, true_and]
      by_cases h2 : nconv (nu N) (nu N) z ≤ 2
      · exact Or.inl ⟨⟨j₀, hz⟩, h2⟩
      · exact Or.inr (not_le.mp h2)
    have := (Nat.cast_le (α := ℝ)).mpr this
    push_cast at this; linarith
  have hdiv : ((#{z : ZMod N | tf ≤ nconv (rfibK col del j₀ x) (rfibK col del j₀ x) z} : ℕ) : ℝ) / N -
      (energyRatio N - 1) ≤ ((tSetK col del tf x).card : ℝ) / N := by
    have h2 := measure_nconv_gt_two_le (N := N)
    have : ((#{z : ZMod N | tf ≤ nconv (rfibK col del j₀ x) (rfibK col del j₀ x) z} : ℕ) : ℝ) / N -
        (#{z : ZMod N | 2 < nconv (nu N) (nu N) z} : ℕ) / N ≤ ((tSetK col del tf x).card : ℝ) / N := by
      rw [← sub_div]; exact div_le_div_of_nonneg_right hsub hN.le
    linarith
  have htN : (0 : ℝ) ≤ ((tSetK col del tf x).card : ℝ) / N := by positivity
  have hcnt0 : (0 : ℝ) ≤ ((#{z : ZMod N | tf ≤ nconv (rfibK col del j₀ x) (rfibK col del j₀ x) z} : ℕ) : ℝ) / N := by
    positivity
  split_ifs with hbig hβ
  · obtain ⟨j, hj⟩ := hbig
    have hm : 23 / 24 < mean (rfibK col del j₀ x) := lt_of_lt_of_le hj (hj₀ j (mem_univ _))
    have h4 := step4a (fun y => rfib_nonnegK col del j₀ x y) (fun y => rfib_leK col del j₀ x y) hm
    have hmono : ((#{z : ZMod N | cW ≤ nconv (rfibK col del j₀ x) (rfibK col del j₀ x) z} : ℕ) : ℝ) / N ≤
        ((#{z : ZMod N | tf ≤ nconv (rfibK col del j₀ x) (rfibK col del j₀ x) z} : ℕ) : ℝ) / N := by
      gcongr with z
    unfold e6; linarith
  · push Not at hbig
    have hm333 : mlo ≤ mean (rfibK col del j₀ x) := by
      show mlo ≤ m
      have hnc : (0 : ℝ) < nc := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne nc)
      have : mlo * nc ≤ m * nc := by linarith
      exact le_of_mul_le_mul_right this hnc
    have := hWG _ (fun y => rfib_nonnegK col del j₀ x y) (fun y => rfib_leK col del j₀ x y)
      hm333 (hbig j₀)
    linarith
  · linarith


end fibreGK

section coreGK

variable (S : BoxSys R) (col : R → ZMod N → Fin nc) (del : R → ZMod N → Prop)

/-- **Proposition 3.6 at box level for `nc ≥ 4` colours, keeping `σ = |U|/|R|`, fibre gain `cF`.** -/
theorem rcoreGK (hnc : 4 ≤ nc) {tf cF mlo : ℝ} (htf : tf ≤ cW) (hmlo : mlo * nc ≤ 999 / 1000) (hcF0 : 0 ≤ cF)
    (hcF1 : cF ≤ 1) (hk : S.k₀ = 2) (hpp : 0 ≤ S.pp)
    (hWG : ∀ a : ZMod N → ℝ, (∀ x, 0 ≤ a x) → (∀ x, a x ≤ nu N x) → mlo ≤ mean a →
      mean a ≤ 23 / 24 → mean a + cF ≤ (#{z : ZMod N | tf ≤ nconv a a z} : ℝ) / N)
    {τ ε₀ : ℝ} (hτ : 0 ≤ τ) (h2τ : 2 * τ * Fintype.card R ≤ tf) (hε₀ : 0 ≤ ε₀)
    (hβ : ∑ x ∈ unitsF R, betaFK del x ≤ ε₀ * (unitsF R).card) :
    1 / nc + min (S.pp / 16) (((unitsF R).card : ℝ) / Fintype.card R * cF) - 2002 * ε₀ - τ * Fintype.card R - Real.sqrt (energyRatio N - 1) -
        (energyRatio N - 1) - e6 N ≤
      ((evensF R).card : ℝ)⁻¹ * ∑ c ∈ evensF R, ((popSetK col del τ c).card : ℝ) / N := by
  classical
  set K := ((evensF R).card : ℝ)
  set U := unitsF R
  set r := (Fintype.card R : ℝ)
  set η := Real.sqrt (energyRatio N - 1)
  set δ := energyRatio N - 1
  have hK : 0 < K := by
    have : 0 < (evensF R).card := card_pos.mpr ⟨2 * 1, (mem_evensF R).mpr ⟨1, rfl⟩⟩
    show (0 : ℝ) < ((evensF R).card : ℝ); exact_mod_cast this
  have hr : 0 < r := by
    show (0 : ℝ) < (Fintype.card R : ℝ); exact_mod_cast Fintype.card_pos
  have hUne : U.Nonempty := ⟨1, (mem_unitsF R).mpr isUnit_one⟩
  have hu : (0 : ℝ) < U.card := by exact_mod_cast card_pos.mpr hUne
  have hδ0 : 0 ≤ δ := by have := energyRatio_ge_one (N := N); simp only [δ]; linarith
  set f : R → ℝ := fun x => ((tSetK col del tf x).card : ℝ) / N - rSxK col del x
  -- sum of Steps 1–2
  have h12 : ∑ c ∈ evensF R, (rPcK S col del c - η - τ * rRK c + K / r *
      ∑ x ∈ U.filter (fun x => x + x = c), f x) ≤
      ∑ c ∈ evensF R, ((popSetK col del τ c).card : ℝ) / N :=
    sum_le_sum fun c hc => rstep12K S col del hτ h2τ hc
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum] at h12
  have hfib : ∑ c ∈ evensF R, ∑ x ∈ U.filter (fun x => x + x = c), f x = ∑ x ∈ U, f x :=
    sum_fiberwise_of_maps_to (fun x _ => (mem_evensF R).mpr ⟨x, two_mul x⟩) f
  rw [hfib] at h12
  have hP : ∑ c ∈ evensF R, rPcK S col del c = K *
      ∑ x, ∑ y, rho S.w S.B x y * ∑ j, mean (rfibK col del j x) * mean (rfibK col del j y) := by
    unfold rPcK
    rw [← mul_sum, S.sum_E_shift (fun x y => ∑ j, mean (rfibK col del j x) * mean (rfibK col del j y))]
  rw [hP] at h12
  have hτsum : τ * ∑ c ∈ evensF R, rRK c ≤ K * (τ * r) := by
    rw [mul_sum, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (rR_leK c) hτ
  rw [sum_const, nsmul_eq_mul] at h12
  -- Step 4(b)
  have hmono := mono_boundGK hnc S.w S.B U hUne S.w_nonneg S.w_sum S.B_ne
    (fun ω x hx => (mem_unitsF R).mpr (S.B_unit ω x hx))
    (fun x hx => S.marg x ((mem_unitsF R).mp hx)) S.Ω₀
    (fun ω hω => by rw [S.card₀ ω hω, hk]) S.pp
    (fun x hx => by have := S.ev x ((mem_unitsF R).mp hx); rw [hk] at this; exact_mod_cast this)
    (fun j x => mean (rfibK col del j x)) (fun j x => mean_rfib_nonnegK col del j x)
    (fun x => sum_mean_rfib_leK col del x)
  have hβU : (U.card : ℝ)⁻¹ * ∑ x ∈ U, (1 - ∑ j, mean (rfibK col del j x)) ≤ ε₀ := by
    rw [sum_congr rfl fun x hx => by rw [sum_mean_rfib_unitK col del ((mem_unitsF R).mp hx)]]
    simp only [sub_sub_cancel]
    rw [inv_mul_le_iff₀ hu]; linarith
  set H := U.filter (fun x => ∃ j, 23 / 24 < mean (rfibK col del j x))
  set Bd := (U.filter (fun x => ¬ ∃ j, 23 / 24 < mean (rfibK col del j x))).filter
    (fun x => ¬ betaFK del x ≤ 1 / 1000)
  set G := (U.filter (fun x => ¬ ∃ j, 23 / 24 < mean (rfibK col del j x))).filter
    (fun x => betaFK del x ≤ 1 / 1000)
  -- the bad fibres are few
  have hBd : (Bd.card : ℝ) ≤ 1000 * (ε₀ * U.card) := by
    have : (Bd.card : ℝ) * (1 / 1000) ≤ ∑ x ∈ Bd, betaFK del x := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun x hx => (not_le.mp (mem_filter.mp hx).2).le
    have h2 : ∑ x ∈ Bd, betaFK del x ≤ ∑ x ∈ U, betaFK del x :=
      sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans (filter_subset _ _))
        fun x _ _ => betaF_nonnegK del x
    linarith
  -- the fibre sum
  have he6 := e6_nonneg (N := N)
  have hf : ∑ x ∈ U, f x ≥ ((U.card : ℝ) - H.card) * cF - Bd.card * (1 + cF) -
      H.card * e6 N - U.card * δ := by
    have hpt : ∀ x ∈ U, (if ∃ j, 23 / 24 < mean (rfibK col del j x) then -e6 N
        else if betaFK del x ≤ 1 / 1000 then cF else -1) - δ ≤ f x := fun x hx =>
      rfibre_boundGK col del htf hmlo hWG ((mem_unitsF R).mp hx)
    have hs := sum_le_sum hpt
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul,
      sum_ite, sum_const, nsmul_eq_mul, sum_ite, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul] at hs
    have hcard := card_filter_add_card_filter_not
      (s := U) (fun x => ∃ j, 23 / 24 < mean (rfibK col del j x))
    have hcard2 := card_filter_add_card_filter_not
      (s := U.filter (fun x => ¬ ∃ j, 23 / 24 < mean (rfibK col del j x)))
      (fun x => betaFK del x ≤ 1 / 1000)
    have e1 : ((U.filter (fun x => ¬ ∃ j, 23 / 24 < mean (rfibK col del j x))).card : ℝ) =
        U.card - H.card := by rw [← hcard]; push_cast; ring
    have e2 : (G.card : ℝ) = U.card - H.card - Bd.card := by
      rw [← e1, ← hcard2]; push_cast; ring
    rw [e2] at hs
    have : (-1 : ℝ) = cF - (1 + cF) := by ring
    nlinarith
  -- numerics
  have hUr : (U.card : ℝ) ≤ r := by
    show (U.card : ℝ) ≤ (Fintype.card R : ℝ); exact_mod_cast card_le_univ U
  have hHU : (H.card : ℝ) ≤ U.card := by exact_mod_cast card_le_card (filter_subset _ _)
  have hH0 : (0 : ℝ) ≤ H.card := Nat.cast_nonneg _
  set h := (H.card : ℝ) / U.card
  have hh0 : 0 ≤ h := by positivity
  have hh1 : h ≤ 1 := by rw [div_le_one hu]; exact hHU
  have hfr : (U.card - H.card) * cF / r = U.card / r * cF * (1 - h) := by
    simp only [h]; field_simp
  have hBr : Bd.card * (1 + cF) / r ≤ 2000 * ε₀ := by
    rw [div_le_iff₀ hr]
    have : (1 + cF) ≤ 2 := by linarith
    have hB0 : (0 : ℝ) ≤ Bd.card := Nat.cast_nonneg _
    calc Bd.card * (1 + cF) ≤ (1000 * (ε₀ * U.card)) * 2 :=
          mul_le_mul hBd this (by linarith) (by positivity)
      _ ≤ 2000 * ε₀ * r := by nlinarith
  have hHr : H.card * e6 N / r ≤ e6 N := by rw [div_le_iff₀ hr]; nlinarith
  have hUδ : U.card * δ / r ≤ δ := by rw [div_le_iff₀ hr]; nlinarith
  have hgain : min (S.pp / 16) ((U.card : ℝ) / r * cF) ≤
      S.pp / 16 * h + U.card / r * cF * (1 - h) := by
    have h1 : min (S.pp / 16) ((U.card : ℝ) / r * cF) * h ≤ S.pp / 16 * h :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hh0
    have h2 : min (S.pp / 16) ((U.card : ℝ) / r * cF) * (1 - h) ≤ U.card / r * cF * (1 - h) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
    linarith
  have hfdiv : (∑ x ∈ U, f x) / r ≥ ((U.card : ℝ) - H.card) * cF / r - Bd.card * (1 + cF) / r -
      H.card * e6 N / r - U.card * δ / r := by
    rw [ge_iff_le, ← sub_div, ← sub_div, ← sub_div]; exact div_le_div_of_nonneg_right hf hr.le
  have hmain : K⁻¹ * (K * ∑ x, ∑ y, rho S.w S.B x y * ∑ j, mean (rfibK col del j x) *
      mean (rfibK col del j y) - K * η - τ * ∑ c ∈ evensF R, rRK c + K / r * ∑ x ∈ U, f x) ≥
      (∑ x, ∑ y, rho S.w S.B x y * ∑ j, mean (rfibK col del j x) * mean (rfibK col del j y)) - η -
        τ * r + (∑ x ∈ U, f x) / r := by
    have : K⁻¹ * (K * ∑ x, ∑ y, rho S.w S.B x y * ∑ j, mean (rfibK col del j x) *
        mean (rfibK col del j y) - K * η - τ * ∑ c ∈ evensF R, rRK c + K / r * ∑ x ∈ U, f x) =
        (∑ x, ∑ y, rho S.w S.B x y * ∑ j, mean (rfibK col del j x) * mean (rfibK col del j y)) - η -
          K⁻¹ * (τ * ∑ c ∈ evensF R, rRK c) + (∑ x ∈ U, f x) / r := by
      field_simp
    rw [this]
    have : K⁻¹ * (τ * ∑ c ∈ evensF R, rRK c) ≤ τ * r := by
      rw [inv_mul_le_iff₀ hK]; exact hτsum
    linarith
  have hfin : 1 / nc + min (S.pp / 16) ((U.card : ℝ) / r * cF) - 2002 * ε₀ - τ * r - η - δ - e6 N ≤
      K⁻¹ * (K * ∑ x, ∑ y, rho S.w S.B x y * ∑ j, mean (rfibK col del j x) *
        mean (rfibK col del j y) - K * η - τ * ∑ c ∈ evensF R, rRK c + K / r * ∑ x ∈ U, f x) := by
    have hm' : 1 / nc - 2 * ε₀ + S.pp / 16 * h ≤
        ∑ x, ∑ y, rho S.w S.B x y * ∑ j, mean (rfibK col del j x) * mean (rfibK col del j y) := by
      have : 2 * ((U.card : ℝ)⁻¹ * ∑ x ∈ U, (1 - ∑ j, mean (rfibK col del j x))) ≤
          2 * ε₀ := by linarith
      linarith
    linarith
  calc _ ≤ _ := hfin
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hK.le)
      linarith

end coreGK

end RamseyGoldbach.Box
