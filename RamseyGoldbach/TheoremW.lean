import RamseyGoldbach.KneserEnergy

/-!
# Theorem W (popular weak sparse Kneser theorem)

`NOTE_THETA3_v1_1` §3.2. On `G = ZMod N` with `gcd(N, 6) = 1`, let `0 ≤ a ≤ ν`, `m = 𝔼a`,
`τ ≥ 0`, `C = C_τ(a) = {a⋆a ≥ τ}`, `μ = μ(C)`, `e = ((1+η)η)^{1/4}`, `V = Var 𝒮` (Lemma V).

* `theoremW_ineq`: `m · μ(1-μ)(μ² - ((24μ+1)/28)²) ≤ (1+m+m²)(m(μ-m) + τ + e) + m²τ + V^{1/2}`.
* `theoremW`: with the note's constants `K₀ = c' = 1.5·10⁻⁶`, if `0.333 ≤ m ≤ 23/24`,
  `e ≤ 10⁻⁶` and `V^{1/2} ≤ 5·10⁻⁶`, then `μ(C_{K₀}(a)) ≥ m + c'`.

The smallness hypotheses on `e` and `V` hold once every prime factor of `N` is large
(`energyRatio_le_exp_s3Bound`, `lemmaV_explicit`); they play the role of the note's `L ≥ L₀`.
-/

namespace RamseyGoldbach.Sparse

open Finset

variable {N : ℕ} [NeZero N]

theorem mean_popInd (a : ZMod N → ℝ) (τ : ℝ) :
    mean (popInd a τ) = (#{z : ZMod N | τ ≤ nconv a a z} : ℝ) / N := by
  classical
  unfold mean popInd
  rw [← sum_filter, sum_const, nsmul_one, div_eq_inv_mul]

/-- **Theorem W, general inequality.** -/
theorem theoremW_ineq (hN6 : N.Coprime 6) {a : ZMod N → ℝ} (h0 : ∀ x, 0 ≤ a x)
    (h1 : ∀ x, a x ≤ nu N x) {τ : ℝ} (hτ : 0 ≤ τ) :
    mean a * ((#{z : ZMod N | τ ≤ nconv a a z} : ℝ) / N *
        (1 - (#{z : ZMod N | τ ≤ nconv a a z} : ℝ) / N) *
        (((#{z : ZMod N | τ ≤ nconv a a z} : ℝ) / N) ^ 2 -
          ((24 * ((#{z : ZMod N | τ ≤ nconv a a z} : ℝ) / N) + 1) / 28) ^ 2)) ≤
      (1 + mean a + mean a ^ 2) *
          (mean a * ((#{z : ZMod N | τ ≤ nconv a a z} : ℝ) / N) - mean a ^ 2 + τ +
            Real.sqrt (Real.sqrt (energyRatio N * (energyRatio N - 1)))) +
        mean a ^ 2 * τ +
        Real.sqrt (mean3 (fun c₁ t c₄ => triS a c₁ t c₄ ^ 2) - mean a ^ 2) := by
  have hf0 : ∀ z, 0 ≤ popInd a τ z := fun z => by unfold popInd; split_ifs <;> norm_num
  have hf1 : ∀ z, popInd a τ z ≤ 1 := fun z => by unfold popInd; split_ifs <;> norm_num
  have K := kneser_three hN6 hf0 hf1
  rw [mean_popInd] at K
  have hm0 : 0 ≤ mean a := by
    unfold mean; exact mul_nonneg (by positivity) (sum_nonneg fun x _ => h0 x)
  exact (mul_le_mul_of_nonneg_left K hm0).trans (chain_bound_pop h0 h1 hτ)

/-- The note's constants `K₀ = c' = 1.5 · 10⁻⁶`. -/
noncomputable def cW : ℝ := 15 / 10000000

/-- **Theorem W (popular W-TK).** If `gcd(N, 6) = 1`, `0 ≤ a ≤ ν`, `0.333 ≤ m ≤ 23/24`,
`e = ((1+η)η)^{1/4} ≤ 10⁻⁶` and `(Var 𝒮)^{1/2} ≤ 5 · 10⁻⁶`, then `μ(C_{K₀}(a)) ≥ m + c'`. -/
theorem theoremW (hN6 : N.Coprime 6) {a : ZMod N → ℝ} (h0 : ∀ x, 0 ≤ a x)
    (h1 : ∀ x, a x ≤ nu N x) (hm1 : 333 / 1000 ≤ mean a) (hm2 : mean a ≤ 23 / 24)
    (he : Real.sqrt (Real.sqrt (energyRatio N * (energyRatio N - 1))) ≤ 1 / 1000000)
    (hv : Real.sqrt (mean3 (fun c₁ t c₄ => triS a c₁ t c₄ ^ 2) - mean a ^ 2) ≤ 5 / 1000000) :
    mean a + cW ≤ (#{z : ZMod N | cW ≤ nconv a a z} : ℝ) / N := by
  have hτ : (0 : ℝ) ≤ cW := by unfold cW; norm_num
  have W := theoremW_ineq hN6 h0 h1 hτ
  have Ep := epop h0 h1 hτ
  set μ := (#{z : ZMod N | cW ≤ nconv a a z} : ℝ) / N
  set m := mean a
  set e := Real.sqrt (Real.sqrt (energyRatio N * (energyRatio N - 1)))
  set v := Real.sqrt (mean3 (fun c₁ t c₄ => triS a c₁ t c₄ ^ 2) - m ^ 2)
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hcW : cW = 15 / 10000000 := rfl
  by_contra hcon
  push Not at hcon
  -- lower bound on `μ` from Lemma E-pop: `m² ≤ mμ + τ + e`
  have hμlo : 3329 / 10000 ≤ μ := by
    rw [hcW] at Ep
    nlinarith
  have hμhi : μ ≤ 9584 / 10000 := by rw [hcW] at hcon; linarith
  -- the left side is at least `m · 10⁻⁴`
  have g1 : 3329 / 10000 * (416 / 10000) * (3316 / 10000) * (183 / 10) / 784 ≤
      μ * (1 - μ) * (μ ^ 2 - ((24 * μ + 1) / 28) ^ 2) := by
    have e1 : μ * (1 - μ) * (μ ^ 2 - ((24 * μ + 1) / 28) ^ 2) =
        μ * (1 - μ) * (4 * μ - 1) * (52 * μ + 1) / 784 := by ring
    rw [e1]
    have a1 : (3329 / 10000 : ℝ) ≤ μ := hμlo
    have a2 : (416 / 10000 : ℝ) ≤ 1 - μ := by linarith
    have a3 : (3316 / 10000 : ℝ) ≤ 4 * μ - 1 := by linarith
    have a4 : (183 / 10 : ℝ) ≤ 52 * μ + 1 := by linarith
    have b12 := mul_le_mul a1 a2 (by norm_num) (by linarith)
    have b123 := mul_le_mul b12 a3 (by norm_num) (by nlinarith)
    have b1234 := mul_le_mul b123 a4 (by norm_num) (by nlinarith)
    exact div_le_div_of_nonneg_right b1234 (by norm_num)
  have L1 : m * (3329 / 10000 * (416 / 10000) * (3316 / 10000) * (183 / 10) / 784) ≤
      m * (μ * (1 - μ) * (μ ^ 2 - ((24 * μ + 1) / 28) ^ 2)) :=
    mul_le_mul_of_nonneg_left g1 (by linarith)
  -- the right side is small
  have hk : 1 + m + m ^ 2 ≤ 3 := by nlinarith
  have hk0 : 0 ≤ 1 + m + m ^ 2 := by positivity
  have hin : m * μ - m ^ 2 + cW + e ≤ m * cW + cW + e := by
    have : m * μ ≤ m * (m + cW) := mul_le_mul_of_nonneg_left hcon.le (by linarith)
    nlinarith
  have hin0 : m * μ - m ^ 2 + cW + e ≤ 4 / 1000000 := by
    rw [hcW] at hin ⊢; nlinarith
  have R1 : (1 + m + m ^ 2) * (m * μ - m ^ 2 + cW + e) ≤ 3 * (4 / 1000000) := by
    rcases le_or_gt 0 (m * μ - m ^ 2 + cW + e) with hpos | hneg
    · exact mul_le_mul hk hin0 hpos (by norm_num)
    · nlinarith
  have R2 : m ^ 2 * cW ≤ 15 / 10000000 := by
    rw [hcW]; nlinarith
  rw [hcW] at R2
  have : m * (3329 / 10000 * (416 / 10000) * (3316 / 10000) * (183 / 10) / 784) ≤
      3 * (4 / 1000000) + 15 / 10000000 + 5 / 1000000 := by
    have := W; rw [hcW] at this R1; linarith
  nlinarith

end RamseyGoldbach.Sparse
