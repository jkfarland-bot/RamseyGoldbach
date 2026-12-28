/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.TRStep5
public import RamseyGoldbach.UnitPairsLower

@[expose] public section

/-!
# Lemma TR: the kernel bounds of one level in simplified form

A level is given by numbers `d` (bound on `|S|`), `A`, `n` (box count) and the scale `T ≥ 1`
with `2T ≤ M`. With `μ = n^{-d} e^{-1-A d π²/n²}` we have `∑ w ≥ μ T`, and all bounds of Lemma K
become explicit in `μ`, `T`, `A`.
-/

namespace RamseyGoldbach.Kernel

open Finset Real

variable {M : ℕ} [NeZero M]

/-- `μ(d, A, n) = n^{-d} e^{-1 - A d π²/n²}`. -/
noncomputable def muL (d : ℕ) (A : ℝ) (n : ℕ) : ℝ := exp (-1 - A * d * π ^ 2 / (n : ℝ) ^ 2) / (n : ℝ) ^ d

theorem muL_pos (d : ℕ) (A : ℝ) {n : ℕ} (hn : 0 < n) : 0 < muL d A n := by
  unfold muL; have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

variable {S : Finset (ZMod M)} {A T : ℝ} {d n : ℕ}

theorem Zw_ge_mu (hT1 : 1 ≤ T) (hTM : 2 * T ≤ M) (hA : 0 ≤ A) (hn : 0 < n) (hd : S.card ≤ d) :
    muL d A n * T ≤ Zw S A T := by
  refine le_trans ?_ (Zw_ge hT1 hTM hA n hn)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (S.card : ℝ) ≤ d := by exact_mod_cast hd
  unfold muL
  rw [div_mul_eq_mul_div, mul_comm]
  have h1 : (n : ℝ) ^ S.card ≤ (n : ℝ) ^ d := pow_le_pow_right₀ hn' hd
  have h2 : exp (-1 - A * d * π ^ 2 / (n : ℝ) ^ 2) ≤ exp (-1 - A * S.card * π ^ 2 / (n : ℝ) ^ 2) := by
    apply exp_le_exp.mpr
    have : A * S.card * π ^ 2 / (n : ℝ) ^ 2 ≤ A * d * π ^ 2 / (n : ℝ) ^ 2 := by gcongr
    linarith
  have hT0 : (0 : ℝ) ≤ T := by linarith
  calc T * exp (-1 - A * d * π ^ 2 / (n : ℝ) ^ 2) / (n : ℝ) ^ d
      ≤ T * exp (-1 - A * S.card * π ^ 2 / (n : ℝ) ^ 2) / (n : ℝ) ^ d := by gcongr
    _ ≤ T * exp (-1 - A * S.card * π ^ 2 / (n : ℝ) ^ 2) / (n : ℝ) ^ S.card := by
        gcongr
    _ = T / (n : ℝ) ^ S.card * exp (-1 - A * S.card * π ^ 2 / (n : ℝ) ^ 2) := by ring

section bounds

variable (hT1 : 1 ≤ T) (hTM : 2 * T ≤ M) (hA : 0 ≤ A) (hn : 0 < n) (hd : S.card ≤ d)
include hT1 hTM hA hn hd

theorem betaK_zero_le_mu : betaK S A T 0 ≤ 1 / (muL d A n * T) := by
  have hT : 0 < T := by linarith
  refine (betaK_zero_le hT hA).trans ?_
  exact one_div_le_one_div_of_le (mul_pos (muL_pos d A hn) hT) (Zw_ge_mu hT1 hTM hA hn hd)

theorem sum_betaK_absZ_le_mu : ∑ t, betaK S A T t * (absZ t : ℝ) ≤ 24 * T / muL d A n := by
  have hT : 0 < T := by linarith
  have hμ := muL_pos d A hn
  refine (sum_betaK_absZ_le hT hA).trans ?_
  rw [div_le_div_iff₀ (Zw_pos S A T) hμ]
  have := Zw_ge_mu hT1 hTM hA hn hd
  have h1 : (2 + 4 * T) * muL d A n ≤ 6 * Zw S A T := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * T)]

theorem sum_bad_le_mu {S' : Finset (ZMod M)} (hS' : S' ⊆ S) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∑ t ∈ badSet S' ρ, betaK S A T t ≤ 72 * exp (-A * ρ ^ 2) / muL d A n ^ 2 := by
  have hT : 0 < T := by linarith
  have hμ := muL_pos d A hn
  refine (sum_bad_betaK_le' hT hA hS' hρ).trans ?_
  have hZ := Zw_ge_mu hT1 hTM hA hn hd
  have hZ0 := Zw_pos S A T
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (2 + 4 * T) ^ 2 ≤ 36 * T ^ 2 := by nlinarith
  have h2 : (muL d A n * T) ^ 2 ≤ Zw S A T ^ 2 := pow_le_pow_left₀ (by positivity) hZ 2
  have he := exp_pos (-A * ρ ^ 2)
  nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 72 * exp (-A * ρ ^ 2)),
    mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * exp (-A * ρ ^ 2) * muL d A n ^ 2)]

theorem sum_tail_le_mu (V : ℝ) :
    ∑ t ∈ univ.filter (fun t : ZMod M => V < absZ t), betaK S A T t ≤
      12 * exp (-V / (4 * T)) / muL d A n := by
  have hT : 0 < T := by linarith
  have hμ := muL_pos d A hn
  refine (sum_tail_betaK_le hT hA V).trans ?_
  rw [div_le_div_iff₀ (Zw_pos S A T) hμ]
  have := Zw_ge_mu hT1 hTM hA hn hd
  have he := exp_pos (-V / (4 * T))
  have h1 : (2 + 4 * T) * muL d A n ≤ 6 * Zw S A T := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * exp (-V / (4 * T)))]

end bounds

end RamseyGoldbach.Kernel
