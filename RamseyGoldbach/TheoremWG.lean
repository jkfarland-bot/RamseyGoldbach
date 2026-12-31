module

public import RamseyGoldbach.GreenRuzsa

@[expose] public section

/-!
# Theorem W with the Green–Ruzsa input (`theoremWG`)

Theorem W (`TheoremW.lean`) combines the reflection chain (steps (a)–(b), `chain_bound_pop`):
`m P ≤ (1+m+m²)(m μ − m² + τ + e) + m² τ + V^{1/2}` with a Fourier lower bound for the dense
quantity `P` (`kneser_three`). Here `P` is bounded below by Green–Ruzsa instead (`chainP_ge`):
`P ≥ μ (θ − 1/L) min(1 − μ, μ − 1/L − θ)`. This is seat B2's route (Claim 4, Lemma K*; single
level `T = ⌊θN⌋` instead of the Abel sum), with the Lean error terms `e = ((1+η)η)^{1/4}` and
`V` of Lemma V (not B2's sharper F*, V*), which is why `L₂ = 2²³` is needed.

`theoremWG`: if every prime factor of `N` exceeds `L₂ = 2²³`, `0 ≤ a ≤ ν`, `0.333 ≤ m ≤ 23/24`,
`e ≤ 3·10⁻⁴` and `V^{1/2} ≤ 8.3·10⁻⁴`, then `μ(C_{c'}(a)) ≥ m + 1/360` (threshold `c' = 1/4000`
as in Theorem W; gain `1/360` against `1/4000`). Five exact pieces in `μ`.
-/

namespace RamseyGoldbach.Sparse

open Finset

/-- `L₂ = 2²³`: the prime factors of the fibre modulus exceed `L₂`. -/
def L2 : ℕ := 8388608

/-- The gain of `theoremWG`. -/
noncomputable def cG : ℝ := 1 / 360

/-- One piece of the case split. -/
theorem wg_piece {m μ e v P ml mh a b θ X : ℝ} (hml0 : 0 ≤ ml) (hml : ml ≤ m) (hmh : m ≤ mh)
    (ha : a ≤ μ) (hb : μ ≤ b) (he : e ≤ 3 / 10000) (hv : v ≤ 83 / 100000) (hcon : μ < m + cG)
    (W : m * P ≤ (1 + m + m ^ 2) * (m * μ - m ^ 2 + cW + e) + m ^ 2 * cW + v)
    (hPf : ∀ θ' : ℝ, 1 / (8388608 : ℕ) ≤ θ' → θ' ≤ μ →
      μ * (θ' - 1 / (8388608 : ℕ)) * min (1 - μ) (μ - 1 / (8388608 : ℕ) - θ') ≤ P)
    (hθ : 1 / (8388608 : ℝ) ≤ θ) (hθa : θ ≤ a) (hX0 : 0 ≤ X) (hX1 : X ≤ 1 - b)
    (hX2 : X ≤ a - 1 / 8388608 - θ)
    (hnum : (1 + mh + mh ^ 2) * (mh * cG + cW + 3 / 10000) + mh ^ 2 * cW + 83 / 100000 <
      ml * (a * (θ - 1 / 8388608) * X)) : False := by
  have hcW : cW = 1 / 4000 := rfl
  have hcG : cG = 1 / 360 := rfl
  have hc : ((8388608 : ℕ) : ℝ) = 8388608 := by norm_num
  have hP := hPf θ (by rw [hc]; exact hθ) (by linarith)
  rw [hc] at hP
  have hm0 : 0 ≤ m := hml0.trans hml
  have hθ0 : 0 ≤ θ - 1 / 8388608 := by linarith
  have hμ0 : 0 ≤ μ := by linarith [hθ0]
  have hmin : X ≤ min (1 - μ) (μ - 1 / 8388608 - θ) := le_min (by linarith) (by linarith)
  have hPl : a * (θ - 1 / 8388608) * X ≤ P := by
    have h1 : a * (θ - 1 / 8388608) * X ≤ μ * (θ - 1 / 8388608) * X :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hθ0) hX0
    have h2 : μ * (θ - 1 / 8388608) * X ≤ μ * (θ - 1 / 8388608) * min (1 - μ) (μ - 1 / 8388608 - θ) :=
      mul_le_mul_of_nonneg_left hmin (mul_nonneg hμ0 hθ0)
    linarith
  have hPl0 : 0 ≤ a * (θ - 1 / 8388608) * X := mul_nonneg (mul_nonneg (by linarith) hθ0) hX0
  have L : ml * (a * (θ - 1 / 8388608) * X) ≤ m * P :=
    mul_le_mul hml hPl hPl0 hm0
  have hin : m * μ - m ^ 2 + cW + e ≤ mh * cG + cW + 3 / 10000 := by
    have : m * μ ≤ m * (m + cG) := mul_le_mul_of_nonneg_left hcon.le hm0
    have : m * cG ≤ mh * cG := mul_le_mul_of_nonneg_right hmh (by rw [hcG]; norm_num)
    nlinarith
  have hk : 1 + m + m ^ 2 ≤ 1 + mh + mh ^ 2 := by nlinarith
  have R1 : (1 + m + m ^ 2) * (m * μ - m ^ 2 + cW + e) ≤
      (1 + mh + mh ^ 2) * (mh * cG + cW + 3 / 10000) := by
    rcases le_or_gt 0 (m * μ - m ^ 2 + cW + e) with hpos | hneg
    · exact mul_le_mul hk hin hpos (by nlinarith)
    · have : 0 ≤ (1 + mh + mh ^ 2) * (mh * cG + cW + 3 / 10000) := by
        rw [hcW, hcG]; have : 0 ≤ mh := hm0.trans hmh; positivity
      have : (1 + m + m ^ 2) * (m * μ - m ^ 2 + cW + e) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg.le
      linarith
  have R2 : m ^ 2 * cW ≤ mh ^ 2 * cW :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by rw [hcW]; norm_num)
  linarith

/-- **Theorem W with Green–Ruzsa.** -/
theorem theoremWG (hGR : GreenRuzsa61) {N : ℕ} [NeZero N] (hP : ∀ p ∈ N.primeFactors, L2 < p)
    {a : ZMod N → ℝ} (h0 : ∀ x, 0 ≤ a x) (h1 : ∀ x, a x ≤ nu N x)
    (hm1 : 333 / 1000 ≤ mean a) (hm2 : mean a ≤ 23 / 24)
    (he : Real.sqrt (Real.sqrt (energyRatio N * (energyRatio N - 1))) ≤ 3 / 10000)
    (hv : Real.sqrt (mean3 (fun c₁ t c₄ => triS a c₁ t c₄ ^ 2) - mean a ^ 2) ≤ 83 / 100000) :
    mean a + cG ≤ (#{z : ZMod N | cW ≤ nconv a a z} : ℝ) / N := by
  classical
  have hτ : (0 : ℝ) ≤ cW := by unfold cW; norm_num
  have hcW : cW = 1 / 4000 := rfl
  have hcG : cG = 1 / 360 := rfl
  have W := chain_bound_pop h0 h1 hτ
  have Ep := epop h0 h1 hτ
  set C := ({z : ZMod N | cW ≤ nconv a a z} : Finset (ZMod N)) with hCdef
  set μ := (C.card : ℝ) / N
  set m := mean a
  set e := Real.sqrt (Real.sqrt (energyRatio N * (energyRatio N - 1)))
  set v := Real.sqrt (mean3 (fun c₁ t c₄ => triS a c₁ t c₄ ^ 2) - mean a ^ 2)
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  by_contra hcon
  push Not at hcon
  have hgap : m ≤ μ + 17 / 10000 := by
    rw [hcW] at Ep; nlinarith
  have hμlo : 3313 / 10000 ≤ μ := by linarith
  have hμhi : μ ≤ 173 / 180 := by rw [hcG] at hcon; linarith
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
  have hf : ∀ z, popInd a cW z = if z ∈ C then 1 else 0 := fun z => by
    simp only [popInd, C, mem_filter, mem_univ, true_and]
  have hPf : ∀ θ' : ℝ, 1 / (L2 : ℝ) ≤ θ' → θ' ≤ μ →
      μ * (θ' - 1 / L2) * min (1 - μ) (μ - 1 / L2 - θ') ≤
        mean3 (chainW (popInd a cW) (fun z => 1 - popInd a cW z)) :=
    fun θ' h1 h2 => chainP_ge hGR (by norm_num [L2]) hP hN2 C (popInd a cW) hf h1 h2
  unfold L2 at hPf
  rcases le_or_gt μ (3359 / 10000) with h0' | h0
  · exact wg_piece (ml := (333 / 1000)) (mh := (211 / 625)) (a := (3313 / 10000)) (b := (3359 / 10000)) (θ := (3313 / 20000)) (X := (828249 / 5000000))
      (by norm_num) hm1 (by linarith) hμlo h0' he hv hcon W hPf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hcG, hcW]; norm_num)
  rcases le_or_gt μ (3547 / 10000) with h1' | h1
  · exact wg_piece (ml := (29981 / 90000)) (mh := (891 / 2500)) (a := (3359 / 10000)) (b := (3547 / 10000)) (θ := (3359 / 20000)) (X := (839749 / 5000000))
      (by norm_num) (by rw [hcG] at hcon; linarith) (by linarith) h0.le h1' he hv hcon W hPf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hcG, hcW]; norm_num)
  rcases le_or_gt μ (2277 / 5000) with h2' | h2
  · exact wg_piece (ml := (31673 / 90000)) (mh := (4571 / 10000)) (a := (3547 / 10000)) (b := (2277 / 5000)) (θ := (3547 / 20000)) (X := (886749 / 5000000))
      (by norm_num) (by rw [hcG] at hcon; linarith) (by linarith) h1.le h2' he hv hcon W hPf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hcG, hcW]; norm_num)
  rcases le_or_gt μ (8673 / 10000) with h3' | h3
  · exact wg_piece (ml := (2546 / 5625)) (mh := (869 / 1000)) (a := (2277 / 5000)) (b := (8673 / 10000)) (θ := (3227 / 10000)) (X := (663499 / 5000000))
      (by norm_num) (by rw [hcG] at hcon; linarith) (by linarith) h2.le h3' he hv hcon W hPf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hcG, hcW]; norm_num)
  exact wg_piece (ml := (77807 / 90000)) (mh := (23 / 24)) (a := (8673 / 10000)) (b := (173 / 180)) (θ := (828411 / 1000000)) (X := (48611 / 1250000))
      (by norm_num) (by rw [hcG] at hcon; linarith) hm2 h3.le hμhi he hv hcon W hPf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hcG, hcW]; norm_num)

end RamseyGoldbach.Sparse
