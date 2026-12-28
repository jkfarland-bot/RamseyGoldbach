/-
Geometric sums of `e(mθ)`: the basic estimate behind Vinogradov's Type I sums.
-/
module

public import RamseyGoldbach.SelbergLarge

@[expose] public section

namespace RamseyGoldbach

open Finset Real

/-- `‖e(θ) − 1‖ = 2|sin(πθ)|`. -/
theorem norm_eAdd_sub_one (θ : ℝ) : ‖eAdd θ - 1‖ = 2 * |Real.sin (π * θ)| := by
  have he : eAdd θ = Complex.exp (((2 * π * θ : ℝ) : ℂ) * Complex.I) := by
    unfold eAdd; congr 1; push_cast; ring
  have hre : (eAdd θ - 1).re = Real.cos (2 * π * θ) - 1 := by
    rw [Complex.sub_re, he, Complex.exp_ofReal_mul_I_re]; simp
  have him : (eAdd θ - 1).im = Real.sin (2 * π * θ) := by
    rw [Complex.sub_im, he, Complex.exp_ofReal_mul_I_im]; simp
  have h2 : ‖eAdd θ - 1‖ ^ 2 = (2 * Real.sin (π * θ)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him,
      show 2 * π * θ = 2 * (π * θ) by ring, Real.cos_two_mul, Real.sin_two_mul]
    have := Real.sin_sq_add_cos_sq (π * θ)
    nlinarith [this]
  rw [← Real.sqrt_sq (norm_nonneg _), h2, Real.sqrt_sq_eq_abs, abs_mul]
  norm_num

/-- `‖e(θ) − 1‖ ≥ 4‖θ‖`, with `‖θ‖ = |θ − round θ|` (Jordan's inequality). -/
theorem four_dist_le_norm_eAdd_sub_one (θ : ℝ) : 4 * |θ - round θ| ≤ ‖eAdd θ - 1‖ := by
  set δ := θ - round θ with hδ
  have hδ2 : |δ| ≤ 1 / 2 := abs_sub_round θ
  have hsin : |Real.sin (π * θ)| = |Real.sin (π * δ)| := by
    have : π * θ = π * δ + (round θ : ℤ) * π := by rw [hδ]; ring
    rw [this, Real.sin_add_int_mul_pi, abs_mul]
    simp [abs_pow]
  rw [norm_eAdd_sub_one, hsin]
  have hx0 : 0 ≤ π * |δ| := by positivity
  have hx1 : π * |δ| ≤ π / 2 := by nlinarith [Real.pi_pos]
  have hj := Real.mul_le_sin hx0 hx1
  have habs : |Real.sin (π * δ)| = Real.sin (π * |δ|) := by
    rcases le_total 0 δ with h | h
    · rw [abs_of_nonneg h] at hx1 ⊢
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by linarith [Real.pi_pos]))]
    · rw [abs_of_nonpos h] at hx1 ⊢
      rw [show π * δ = -(π * -δ) by ring, Real.sin_neg, abs_neg,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
          (by linarith [Real.pi_pos]))]
  rw [habs]
  have : 2 / π * (π * |δ|) = 2 * |δ| := by field_simp
  linarith

/-- The geometric sum: `‖∑_{m<M} e(mθ)‖ ≤ 2/‖e(θ) − 1‖` when `e(θ) ≠ 1`. -/
theorem norm_geom_eAdd_le (θ : ℝ) (M : ℕ) (h : eAdd θ ≠ 1) :
    ‖∑ m ∈ range M, eAdd (m * θ)‖ ≤ 2 / ‖eAdd θ - 1‖ := by
  simp only [eAdd_natmul]
  rw [geom_sum_eq h M, norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  calc ‖eAdd θ ^ M - 1‖ ≤ ‖eAdd θ ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, norm_eAdd]; norm_num

/-- Trivial bound: `‖∑_{m<M} e(mθ)‖ ≤ M`. -/
theorem norm_geom_eAdd_le_card (θ : ℝ) (M : ℕ) : ‖∑ m ∈ range M, eAdd (m * θ)‖ ≤ M :=
  calc ‖∑ m ∈ range M, eAdd (m * θ)‖ ≤ ∑ m ∈ range M, ‖eAdd (m * θ)‖ := norm_sum_le _ _
    _ = M := by simp [norm_eAdd]

/-- **The Type I building block**: `‖∑_{m<M} e(mθ)‖ ≤ 1/(2‖θ‖)` for `θ ∉ ℤ` (`‖θ‖ = |θ − round θ|`). -/
theorem norm_geom_eAdd_le_dist (θ : ℝ) (M : ℕ) (hpos : 0 < |θ - round θ|) :
    ‖∑ m ∈ range M, eAdd (m * θ)‖ ≤ 1 / (2 * |θ - round θ|) := by
  have h4 := four_dist_le_norm_eAdd_sub_one θ
  have hne : eAdd θ ≠ 1 := by
    intro h1; rw [h1, sub_self, norm_zero] at h4; linarith
  calc ‖∑ m ∈ range M, eAdd (m * θ)‖ ≤ 2 / ‖eAdd θ - 1‖ := norm_geom_eAdd_le θ M hne
    _ ≤ 2 / (4 * |θ - round θ|) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h4
    _ = 1 / (2 * |θ - round θ|) := by field_simp; ring

end RamseyGoldbach
