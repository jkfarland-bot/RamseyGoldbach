module

public import RamseyGoldbach.GreenRuzsa
public import RamseyGoldbach.TheoremT

@[expose] public section

/-!
# Theorem W with Green–Ruzsa for four colours (`theoremWG4`)

As `theoremWG` (`TheoremWG.lean`), at the level `L₄ = 2²⁸`, popularity threshold `t₄ = 1/40000`
and fibre densities `m ∈ [0.24975, 23/24]` (a non-bad fibre of a 4-colouring has a colour of
density `≥ (1 − 10⁻³)/4`): if every prime factor of `N` exceeds `L₄`, `0 ≤ a ≤ ν`, then
`μ(C_{t₄}(a)) ≥ m + 1/500`. Four exact pieces in `μ`. The error hypotheses
(`e ≤ 8·10⁻⁵`, `V^{1/2} ≤ 1.2·10⁻⁴`) are discharged at `L₄` (`small_he4`, `small_hv4`).
The Fourier bound `kneser_three` vanishes at `μ = 1/4`; the Green–Ruzsa bound does not.
-/

namespace RamseyGoldbach.Sparse

open Finset RamseyGoldbach RamseyGoldbach.Box

/-- `L₄ = 2²⁸`. -/
def L4 : ℕ := 268435456

/-- The fibre popularity threshold for four colours. -/
noncomputable def tF4 : ℝ := 1 / 40000

/-- The gain of `theoremWG4`. -/
noncomputable def cG4 : ℝ := 1 / 500

/-- One piece of the case split. -/
theorem wg_piece4 {m μ e v P ml mh a b θ X : ℝ} (hml0 : 0 ≤ ml) (hml : ml ≤ m) (hmh : m ≤ mh)
    (ha : a ≤ μ) (hb : μ ≤ b) (he : e ≤ 8 / 100000) (hv : v ≤ 12 / 100000) (hcon : μ < m + cG4)
    (W : m * P ≤ (1 + m + m ^ 2) * (m * μ - m ^ 2 + tF4 + e) + m ^ 2 * tF4 + v)
    (hPf : ∀ θ' : ℝ, 1 / (268435456 : ℕ) ≤ θ' → θ' ≤ μ →
      μ * (θ' - 1 / (268435456 : ℕ)) * min (1 - μ) (μ - 1 / (268435456 : ℕ) - θ') ≤ P)
    (hθ : 1 / (268435456 : ℝ) ≤ θ) (hθa : θ ≤ a) (hX0 : 0 ≤ X) (hX1 : X ≤ 1 - b)
    (hX2 : X ≤ a - 1 / 268435456 - θ)
    (hnum : (1 + mh + mh ^ 2) * (mh * cG4 + tF4 + 8 / 100000) + mh ^ 2 * tF4 + 12 / 100000 <
      ml * (a * (θ - 1 / 268435456) * X)) : False := by
  have hcW : tF4 = 1 / 40000 := rfl
  have hcG : cG4 = 1 / 500 := rfl
  have hc : ((268435456 : ℕ) : ℝ) = 268435456 := by norm_num
  have hP := hPf θ (by rw [hc]; exact hθ) (by linarith)
  rw [hc] at hP
  have hm0 : 0 ≤ m := hml0.trans hml
  have hθ0 : 0 ≤ θ - 1 / 268435456 := by linarith
  have hμ0 : 0 ≤ μ := by linarith [hθ0]
  have hmin : X ≤ min (1 - μ) (μ - 1 / 268435456 - θ) := le_min (by linarith) (by linarith)
  have hPl : a * (θ - 1 / 268435456) * X ≤ P := by
    have h1 : a * (θ - 1 / 268435456) * X ≤ μ * (θ - 1 / 268435456) * X :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hθ0) hX0
    have h2 : μ * (θ - 1 / 268435456) * X ≤ μ * (θ - 1 / 268435456) * min (1 - μ) (μ - 1 / 268435456 - θ) :=
      mul_le_mul_of_nonneg_left hmin (mul_nonneg hμ0 hθ0)
    linarith
  have hPl0 : 0 ≤ a * (θ - 1 / 268435456) * X := mul_nonneg (mul_nonneg (by linarith) hθ0) hX0
  have L : ml * (a * (θ - 1 / 268435456) * X) ≤ m * P :=
    mul_le_mul hml hPl hPl0 hm0
  have hin : m * μ - m ^ 2 + tF4 + e ≤ mh * cG4 + tF4 + 8 / 100000 := by
    have : m * μ ≤ m * (m + cG4) := mul_le_mul_of_nonneg_left hcon.le hm0
    have : m * cG4 ≤ mh * cG4 := mul_le_mul_of_nonneg_right hmh (by rw [hcG]; norm_num)
    nlinarith
  have hk : 1 + m + m ^ 2 ≤ 1 + mh + mh ^ 2 := by nlinarith
  have R1 : (1 + m + m ^ 2) * (m * μ - m ^ 2 + tF4 + e) ≤
      (1 + mh + mh ^ 2) * (mh * cG4 + tF4 + 8 / 100000) := by
    rcases le_or_gt 0 (m * μ - m ^ 2 + tF4 + e) with hpos | hneg
    · exact mul_le_mul hk hin hpos (by nlinarith)
    · have : 0 ≤ (1 + mh + mh ^ 2) * (mh * cG4 + tF4 + 8 / 100000) := by
        rw [hcW, hcG]; have : 0 ≤ mh := hm0.trans hmh; positivity
      have : (1 + m + m ^ 2) * (m * μ - m ^ 2 + tF4 + e) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg.le
      linarith
  have R2 : m ^ 2 * tF4 ≤ mh ^ 2 * tF4 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by rw [hcW]; norm_num)
  linarith

/-! ## The error terms at `L₄ = 2²⁸` -/

theorem s3Bound_L4 : s3Bound L4 ≤ 35 / 10 ^ 19 := by
  norm_num [s3Bound, L4]

section small4

variable {N : ℕ} [NeZero N] (hP : ∀ p ∈ N.primeFactors, L4 < p)
include hP

theorem er_sub_one_le4 : energyRatio N - 1 ≤ 7 / 10 ^ 18 := by
  have h := energyRatio_le_exp_s3Bound (L := L4) (by norm_num [L4]) (NeZero.ne N) hP
  have hs := s3Bound_L4
  have hs0 : 0 ≤ s3Bound L4 := by unfold s3Bound; positivity
  have := exp_le_one_add_two_mul hs0 (by linarith)
  linarith

theorem er_mul_le4 : energyRatio N * (energyRatio N - 1) ≤ 71 / 10 ^ 19 := by
  have h1 := er_sub_one_le4 hP
  have h0 := energyRatio_ge_one (N := N)
  nlinarith

theorem small_he4 :
    Real.sqrt (Real.sqrt (energyRatio N * (energyRatio N - 1))) ≤ 8 / 100000 := by
  apply sqrt_le_of_le_sq (by norm_num)
  apply sqrt_le_of_le_sq (by norm_num)
  have := er_mul_le4 hP
  linarith

theorem small_hv4 (a : ZMod N → ℝ) (h0 : ∀ x, 0 ≤ a x) (h1 : ∀ x, a x ≤ nu N x) :
    Real.sqrt (mean3 (fun c₁ t c₄ => triS a c₁ t c₄ ^ 2) - mean a ^ 2) ≤ 12 / 100000 := by
  have hV := lemmaV_explicit (L := L4) (by norm_num [L4]) hP h0 h1
  have hs := s3Bound_L4
  have hs0 : 0 ≤ s3Bound L4 := by unfold s3Bound; positivity
  have hm0 : 0 ≤ mean a := by
    unfold mean; exact mul_nonneg (by positivity) (sum_nonneg fun x _ => h0 x)
  have hm1 : mean a ≤ 1 := by
    have : mean a ≤ mean (nu N) := by
      unfold mean
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => h1 x) (by positivity)
    rwa [mean_nu] at this
  have e4 := exp_le_one_add_two_mul (x := 4 * s3Bound L4) (by positivity) (by linarith)
  have e1 := exp_le_one_add_two_mul hs0 (by linarith)
  have e26 := exp_le_one_add_two_mul (x := 26 * s3Bound L4) (by positivity) (by linarith)
  have hsq : Real.sqrt (Real.exp (s3Bound L4) * (Real.exp (26 * s3Bound L4) - 1)) ≤
      14 / 10 ^ 9 := by
    apply sqrt_le_of_le_sq (by norm_num)
    have : 0 ≤ Real.exp (26 * s3Bound L4) - 1 := by
      have := Real.add_one_le_exp (26 * s3Bound L4); nlinarith
    calc _ ≤ (1 + 2 * s3Bound L4) * (2 * (26 * s3Bound L4)) := by
          apply mul_le_mul e1 (by linarith) this (by positivity)
      _ ≤ _ := by nlinarith
  have hfirst : mean a ^ 2 * (Real.exp (4 * s3Bound L4) - 1) ≤ 1 / 10 ^ 16 := by
    have : mean a ^ 2 ≤ 1 := by nlinarith
    have : 0 ≤ Real.exp (4 * s3Bound L4) - 1 := by
      have := Real.add_one_le_exp (4 * s3Bound L4); nlinarith
    nlinarith
  apply sqrt_le_of_le_sq (by norm_num)
  linarith

theorem small_err4 :
    Real.sqrt (energyRatio N - 1) + e6 N ≤ 2 / 10 ^ 7 := by
  have h1 := er_sub_one_le4 hP
  have h2 := er_mul_le4 hP
  have h0 := energyRatio_ge_one (N := N)
  have s1 : Real.sqrt (energyRatio N - 1) ≤ 3 / 10 ^ 9 :=
    sqrt_le_of_le_sq (by norm_num) (by linarith)
  have s2 : Real.sqrt (energyRatio N * (energyRatio N - 1)) ≤ 3 / 10 ^ 9 :=
    sqrt_le_of_le_sq (by norm_num) (by linarith)
  unfold e6
  linarith

end small4

/-- **Theorem W with Green–Ruzsa, four colours.** -/
theorem theoremWG4 (hGR : GreenRuzsa61) {N : ℕ} [NeZero N] (hP : ∀ p ∈ N.primeFactors, L4 < p)
    {a : ZMod N → ℝ} (h0 : ∀ x, 0 ≤ a x) (h1 : ∀ x, a x ≤ nu N x)
    (hm1 : 999 / 4000 ≤ mean a) (hm2 : mean a ≤ 23 / 24)
    (he : Real.sqrt (Real.sqrt (energyRatio N * (energyRatio N - 1))) ≤ 8 / 100000)
    (hv : Real.sqrt (mean3 (fun c₁ t c₄ => triS a c₁ t c₄ ^ 2) - mean a ^ 2) ≤ 12 / 100000) :
    mean a + cG4 ≤ (#{z : ZMod N | tF4 ≤ nconv a a z} : ℝ) / N := by
  classical
  have hτ : (0 : ℝ) ≤ tF4 := by unfold tF4; norm_num
  have hcW : tF4 = 1 / 40000 := rfl
  have hcG : cG4 = 1 / 500 := rfl
  have W := chain_bound_pop h0 h1 hτ
  have Ep := epop h0 h1 hτ
  set C := ({z : ZMod N | tF4 ≤ nconv a a z} : Finset (ZMod N)) with hCdef
  set μ := (C.card : ℝ) / N
  set m := mean a
  set e := Real.sqrt (Real.sqrt (energyRatio N * (energyRatio N - 1)))
  set v := Real.sqrt (mean3 (fun c₁ t c₄ => triS a c₁ t c₄ ^ 2) - mean a ^ 2)
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  by_contra hcon
  push Not at hcon
  have hgap : m ≤ μ + 11 / 25000 := by
    rw [hcW] at Ep; nlinarith
  have hμlo : 24931 / 100000 ≤ μ := by linarith
  have hμhi : μ ≤ 2881 / 3000 := by rw [hcG] at hcon; linarith
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  -- `N ≥ 2`
  have hN2 : 2 ≤ N := by
    by_contra h2
    have hN1 : N = 1 := by have := NeZero.ne N; omega
    have hc1 : C.card ≤ 1 := by
      have := card_le_univ C; rw [ZMod.card] at this; omega
    have hμ1 : μ = (C.card : ℝ) := by simp only [μ, hN1, Nat.cast_one, div_one]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc1 with h | h
    · rw [h] at hμ1; norm_num at hμ1; linarith
    · rw [h] at hμ1; norm_num at hμ1; linarith
  have hf : ∀ z, popInd a tF4 z = if z ∈ C then 1 else 0 := fun z => by
    simp only [popInd, C, mem_filter, mem_univ, true_and]
  have hPf : ∀ θ' : ℝ, 1 / (L4 : ℝ) ≤ θ' → θ' ≤ μ →
      μ * (θ' - 1 / L4) * min (1 - μ) (μ - 1 / L4 - θ') ≤
        mean3 (chainW (popInd a tF4) (fun z => 1 - popInd a tF4 z)) :=
    fun θ' h1 h2 => chainP_ge hGR (by norm_num [L4]) hP hN2 C (popInd a tF4) hf h1 h2
  unfold L4 at hPf
  rcases le_or_gt μ (26319 / 100000) with h0' | h0
  · exact wg_piece4 (ml := (999 / 4000)) (mh := (26363 / 100000)) (a := (24931 / 100000)) (b := (26319 / 100000)) (θ := (24931 / 200000)) (X := (12465499 / 100000000))
      (by norm_num) hm1 (by linarith) hμlo h0' he hv hcon W hPf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hcG, hcW]; norm_num)
  rcases le_or_gt μ (32069 / 100000) with h1' | h1
  · exact wg_piece4 (ml := (26119 / 100000)) (mh := (32113 / 100000)) (a := (26319 / 100000)) (b := (32069 / 100000)) (θ := (26319 / 200000)) (X := (13159499 / 100000000))
      (by norm_num) (by rw [hcG] at hcon; linarith) (by linarith) h0.le h1' he hv hcon W hPf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hcG, hcW]; norm_num)
  rcases le_or_gt μ (11793 / 20000) with h2' | h2
  · exact wg_piece4 (ml := (31869 / 100000)) (mh := (59009 / 100000)) (a := (32069 / 100000)) (b := (11793 / 20000)) (θ := (32069 / 200000)) (X := (16034499 / 100000000))
      (by norm_num) (by rw [hcG] at hcon; linarith) (by linarith) h1.le h2' he hv hcon W hPf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hcG, hcW]; norm_num)
  exact wg_piece4 (ml := (11753 / 20000)) (mh := (23 / 24)) (a := (11793 / 20000)) (b := (2881 / 3000)) (θ := (1096749 / 2000000)) (X := (1983333 / 50000000))
      (by norm_num) (by rw [hcG] at hcon; linarith) hm2 h2.le hμhi he hv hcon W hPf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hcG, hcW]; norm_num)

/-- `theoremWG4` with the error hypotheses discharged at `L₄`. -/
theorem theoremWG4_L4 (hGR : GreenRuzsa61) {N : ℕ} [NeZero N] (hP : ∀ p ∈ N.primeFactors, L4 < p)
    (a : ZMod N → ℝ) (h0 : ∀ x, 0 ≤ a x) (h1 : ∀ x, a x ≤ nu N x)
    (hm1 : 999 / 4000 ≤ mean a) (hm2 : mean a ≤ 23 / 24) :
    mean a + cG4 ≤ (#{z : ZMod N | tF4 ≤ nconv a a z} : ℝ) / N :=
  theoremWG4 hGR hP h0 h1 hm1 hm2 (small_he4 hP) (small_hv4 hP a h0 h1)

end RamseyGoldbach.Sparse
