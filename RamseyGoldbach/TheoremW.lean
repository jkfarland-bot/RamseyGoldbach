module

public import RamseyGoldbach.KneserEnergy

@[expose] public section

/-!
# Theorem W (popular weak sparse Kneser theorem)

`NOTE_THETA3_v1_1` §3.2. On `G = ZMod N` with `gcd(N, 6) = 1`, let `0 ≤ a ≤ ν`, `m = 𝔼a`,
`τ ≥ 0`, `C = C_τ(a) = {a⋆a ≥ τ}`, `μ = μ(C)`, `e = ((1+η)η)^{1/4}`, `V = Var 𝒮` (Lemma V).

* `theoremW_ineq`: `m · μ(1-μ)(μ² - ((24μ+1)/28)²) ≤ (1+m+m²)(m(μ-m) + τ + e) + m²τ + V^{1/2}`.
* `theoremW`: with `K₀ = c' = 2.5·10⁻⁴` (the note had `1.5·10⁻⁶`; see `docs/GAIN.md`), if `0.333 ≤ m ≤ 23/24`,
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

/-- The Lean constants `K₀ = c' = 2.5 · 10⁻⁴` (the note used `1.5 · 10⁻⁶`). -/
noncomputable def cW : ℝ := 1 / 4000

/-- One piece of the case split in `μ`: on `μ ∈ [a, b]` with `m ∈ [ml, mh]` the two sides of
`theoremW_ineq` are separated by the numerical condition `hnum`. -/
theorem theoremW_piece {m μ e v a b ml mh : ℝ} (hml0 : 0 ≤ ml) (hml : ml ≤ m) (hmh : m ≤ mh)
    (hmh1 : mh ≤ 1) (ha : a ≤ μ) (hb : μ ≤ b) (ha4 : 1 / 4 ≤ a) (hb1 : b ≤ 1)
    (he : e ≤ 1 / 1000000) (hv : v ≤ 5 / 1000000) (hcon : μ < m + cW)
    (W : m * (μ * (1 - μ) * (μ ^ 2 - ((24 * μ + 1) / 28) ^ 2)) ≤
      (1 + m + m ^ 2) * (m * μ - m ^ 2 + cW + e) + m ^ 2 * cW + v)
    (hnum : (1 + mh + mh ^ 2) * (mh * cW + cW + 1 / 1000000) + mh ^ 2 * cW + 5 / 1000000 <
      ml * (a * (1 - b) * (4 * a - 1) * (52 * a + 1) / 784)) : False := by
  have hcW : cW = 1 / 4000 := rfl
  have e1 : μ * (1 - μ) * (μ ^ 2 - ((24 * μ + 1) / 28) ^ 2) =
      μ * (1 - μ) * (4 * μ - 1) * (52 * μ + 1) / 784 := by ring
  rw [e1] at W
  have hm0 : 0 ≤ m := hml0.trans hml
  have a1 : a * (1 - b) ≤ μ * (1 - μ) := mul_le_mul ha (by linarith) (by linarith) (by linarith)
  have a2 : a * (1 - b) * (4 * a - 1) ≤ μ * (1 - μ) * (4 * μ - 1) :=
    mul_le_mul a1 (by linarith) (by linarith) (by nlinarith)
  have a20 : 0 ≤ a * (1 - b) * (4 * a - 1) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have a3 : a * (1 - b) * (4 * a - 1) * (52 * a + 1) ≤ μ * (1 - μ) * (4 * μ - 1) * (52 * μ + 1) :=
    mul_le_mul a2 (by linarith) (by linarith) (a20.trans a2)
  have hF0 : 0 ≤ a * (1 - b) * (4 * a - 1) * (52 * a + 1) / 784 := by
    have : 0 ≤ a * (1 - b) := mul_nonneg (by linarith) (by linarith)
    have : 0 ≤ a * (1 - b) * (4 * a - 1) := mul_nonneg this (by linarith)
    have : 0 ≤ a * (1 - b) * (4 * a - 1) * (52 * a + 1) := mul_nonneg this (by linarith)
    positivity
  have L : ml * (a * (1 - b) * (4 * a - 1) * (52 * a + 1) / 784) ≤
      m * (μ * (1 - μ) * (4 * μ - 1) * (52 * μ + 1) / 784) :=
    mul_le_mul hml (div_le_div_of_nonneg_right a3 (by norm_num)) hF0 hm0
  have hin : m * μ - m ^ 2 + cW + e ≤ mh * cW + cW + 1 / 1000000 := by
    have : m * μ ≤ m * (m + cW) := mul_le_mul_of_nonneg_left hcon.le hm0
    have : m * cW ≤ mh * cW := mul_le_mul_of_nonneg_right hmh (by rw [hcW]; norm_num)
    nlinarith
  have hk : 1 + m + m ^ 2 ≤ 1 + mh + mh ^ 2 := by nlinarith
  have hk0 : 0 ≤ 1 + m + m ^ 2 := by positivity
  have R1 : (1 + m + m ^ 2) * (m * μ - m ^ 2 + cW + e) ≤
      (1 + mh + mh ^ 2) * (mh * cW + cW + 1 / 1000000) := by
    rcases le_or_gt 0 (m * μ - m ^ 2 + cW + e) with hpos | hneg
    · exact mul_le_mul hk hin hpos (by nlinarith)
    · have : 0 ≤ (1 + mh + mh ^ 2) * (mh * cW + cW + 1 / 1000000) := by
        rw [hcW]; have : 0 ≤ mh := hml0.trans (hml.trans hmh); positivity
      nlinarith
  have R2 : m ^ 2 * cW ≤ mh ^ 2 * cW :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by rw [hcW]; norm_num)
  linarith

/-- **Theorem W (popular W-TK).** If `gcd(N, 6) = 1`, `0 ≤ a ≤ ν`, `0.333 ≤ m ≤ 23/24`,
`e = ((1+η)η)^{1/4} ≤ 10⁻⁶` and `(Var 𝒮)^{1/2} ≤ 5 · 10⁻⁶`, then `μ(C_{K₀}(a)) ≥ m + c'`
with `K₀ = c' = 2.5 · 10⁻⁴`. -/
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
  have hcW : cW = 1 / 4000 := rfl
  by_contra hcon
  push Not at hcon
  -- `m - μ ≤ 7.6 · 10⁻⁴` from Lemma E-pop: `m² ≤ mμ + τ + e`
  have hgap : m ≤ μ + 76 / 100000 := by
    rw [hcW] at Ep; nlinarith
  have hμlo : 3322 / 10000 ≤ μ := by linarith
  have hμhi : μ ≤ 9588 / 10000 := by rw [hcW] at hcon; linarith
  have hml : ∀ a' : ℝ, a' ≤ μ → a' - cW ≤ m := fun a' h => by linarith
  rcases le_or_gt μ (3581 / 10000) with h1' | h1'
  · exact theoremW_piece (a := 3322 / 10000) (b := 3581 / 10000) (ml := 333 / 1000)
      (mh := 17943 / 50000) (by norm_num) hm1 (by linarith) (by norm_num) hμlo h1' (by norm_num)
      (by norm_num) he hv hcon W (by rw [hcW]; norm_num)
  rcases le_or_gt μ (4881 / 10000) with h2' | h2'
  · exact theoremW_piece (a := 3581 / 10000) (b := 4881 / 10000) (ml := 7157 / 20000)
      (mh := 24443 / 50000) (by norm_num) (by have := hml _ h1'.le; rw [hcW] at this; linarith)
      (by linarith) (by norm_num) h1'.le h2' (by norm_num) (by norm_num) he hv hcon W
      (by rw [hcW]; norm_num)
  rcases le_or_gt μ (8263 / 10000) with h3' | h3'
  · exact theoremW_piece (a := 4881 / 10000) (b := 8263 / 10000) (ml := 9757 / 20000)
      (mh := 41353 / 50000) (by norm_num) (by have := hml _ h2'.le; rw [hcW] at this; linarith)
      (by linarith) (by norm_num) h2'.le h3' (by norm_num) (by norm_num) he hv hcon W
      (by rw [hcW]; norm_num)
  · exact theoremW_piece (a := 8263 / 10000) (b := 9588 / 10000) (ml := 16521 / 20000)
      (mh := 23 / 24) (by norm_num) (by have := hml _ h3'.le; rw [hcW] at this; linarith)
      hm2 (by norm_num) h3'.le hμhi (by norm_num) (by norm_num) he hv hcon W
      (by rw [hcW]; norm_num)

end RamseyGoldbach.Sparse
