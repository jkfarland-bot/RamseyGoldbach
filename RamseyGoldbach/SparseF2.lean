module

public import RamseyGoldbach.SparseWeight

@[expose] public section

/-!
# Fact (F2): a dense subweight of `ν` convolves almost uniformly with `ν`

`NOTE_THETA3_v1_1` §2, (F2): if `0 ≤ d ≤ ν` then `‖d⋆d‖₂² ≤ ‖ν⋆ν‖₂² = 1 + η` and
`‖d⋆ν - 𝔼d‖₂² ≤ (2η)^{1/2}`, so `μ{d⋆ν > 𝔼d + s} ≤ (2η)^{1/2}/s²`.

The note argues on the Fourier side. Here the proof is in physical space, all real:
`‖d⋆h‖₂² = ⟨d⋆d̃, h⋆h̃⟩` (with `f̃(x) = f(-x)`), and for `h = ν - 1` one has
`h⋆h̃ = ν⋆ν - 1` because `ν` is even with mean `1`; then Cauchy–Schwarz and the pointwise
bound `0 ≤ d⋆d̃ ≤ ν⋆ν`. This gives the slightly sharper `((1+η)η)^{1/2}`, which is
`≤ (2η)^{1/2}` when `η ≤ 1`.
-/

namespace RamseyGoldbach.Sparse

open Finset

variable {N : ℕ} [NeZero N]

/-- Unnormalised convolution `∑ₓ f(x) g(z - x)`. -/
def sconv (f g : ZMod N → ℝ) (z : ZMod N) : ℝ := ∑ x, f x * g (z - x)

theorem nconv_eq (f g : ZMod N → ℝ) (z : ZMod N) : nconv f g z = (N : ℝ)⁻¹ * sconv f g z := rfl

/-- `‖d ⋆ h‖₂² = ⟨d ⋆ d̃, h ⋆ h̃⟩` (unnormalised). -/
theorem sum_sq_sconv (d h : ZMod N → ℝ) :
    ∑ c, sconv d h c ^ 2 =
      ∑ z, sconv d (fun x => d (-x)) z * sconv h (fun x => h (-x)) z := by
  unfold sconv
  have lhs : ∑ c, (∑ x, d x * h (c - x)) ^ 2 =
      ∑ x, ∑ y, ∑ u, d x * d y * (h u * h (u + y - x)) := by
    simp_rw [sq, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← Equiv.sum_comp (Equiv.addRight y)]
    refine sum_congr rfl fun u _ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    rw [show u + y - x = u + y - x from rfl]
    ring
  have rhs : ∑ z, (∑ x, d x * d (-(z - x))) * (∑ u, h u * h (-(z - u))) =
      ∑ x, ∑ y, ∑ u, d x * d y * (h u * h (u + y - x)) := by
    simp_rw [sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← Equiv.sum_comp (Equiv.subLeft x)]
    refine sum_congr rfl fun y _ => ?_
    refine sum_congr rfl fun u _ => ?_
    simp only [Equiv.subLeft_apply]
    rw [show -(x - y - x) = y by ring, show -(x - y - u) = u + y - x by ring]
  rw [lhs, rhs]

theorem nu_neg (x : ZMod N) : nu N (-x) = nu N x := by
  unfold nu; simp [IsUnit.neg_iff]

theorem nu_nonneg (x : ZMod N) : 0 ≤ nu N x := by
  unfold nu; split_ifs
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact le_rfl

theorem sum_nu : ∑ x, nu N x = N := by
  have h := mean_nu (N := N)
  unfold mean at h
  have h1 : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp at h; linarith

/-- For `h = ν - 1`: `h ⋆ h̃ = N · (ν⋆ν - 1)` (unnormalised left side). -/
theorem sconv_nu_sub_one (z : ZMod N) :
    sconv (fun x => nu N x - 1) (fun x => nu N (-x) - 1) z =
      N * (nconv (nu N) (nu N) z - 1) := by
  unfold sconv
  have e : ∀ x, (nu N x - 1) * (nu N (-(z - x)) - 1) =
      nu N x * nu N (z - x) - nu N x - nu N (z - x) + 1 := by
    intro x; rw [nu_neg]; ring
  simp_rw [e]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_nu]
  have h2 : ∑ x, nu N (z - x) = N := by
    rw [← sum_nu (N := N)]; exact Equiv.sum_comp (Equiv.subLeft z) (nu N)
  rw [h2, nconv_eq]
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  unfold sconv
  have h1 : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp
  ring

/-- Pointwise: `0 ≤ d ⋆ d̃ ≤ ν ⋆ ν` when `0 ≤ d ≤ ν`. -/
theorem sconv_refl_bounds {d : ZMod N → ℝ} (h0 : ∀ x, 0 ≤ d x) (h1 : ∀ x, d x ≤ nu N x)
    (z : ZMod N) :
    0 ≤ sconv d (fun x => d (-x)) z ∧ sconv d (fun x => d (-x)) z ≤ sconv (nu N) (nu N) z := by
  unfold sconv
  refine ⟨sum_nonneg fun x _ => mul_nonneg (h0 _) (h0 _), sum_le_sum fun x _ => ?_⟩
  rw [show nu N (z - x) = nu N (-(z - x)) from (nu_neg _).symm]
  exact mul_le_mul (h1 _) (h1 _) (h0 _) (nu_nonneg _)

/-- **(F2a)** `‖d ⋆ d‖₂² ≤ ‖ν ⋆ ν‖₂² = 1 + η` for `0 ≤ d ≤ ν`. -/
theorem mean_nconv_sq_le {d : ZMod N → ℝ} (h0 : ∀ x, 0 ≤ d x) (h1 : ∀ x, d x ≤ nu N x) :
    mean (fun z => nconv d d z ^ 2) ≤ energyRatio N := by
  rw [← mean_nconv_nu_sq]
  unfold mean
  have hN : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) hN
  unfold nconv
  have a : 0 ≤ ∑ x, d x * d (z - x) := sum_nonneg fun x _ => mul_nonneg (h0 _) (h0 _)
  have b : ∑ x, d x * d (z - x) ≤ ∑ x, nu N x * nu N (z - x) :=
    sum_le_sum fun x _ => mul_le_mul (h1 _) (h1 _) (h0 _) (nu_nonneg _)
  have := mul_le_mul_of_nonneg_left b hN
  have := mul_nonneg hN a
  nlinarith

theorem nconv_sub_mean (d : ZMod N → ℝ) (c : ZMod N) :
    nconv d (nu N) c - mean d = (N : ℝ)⁻¹ * sconv d (fun x => nu N x - 1) c := by
  unfold nconv mean sconv
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1; refine sum_congr rfl fun x _ => by ring

/-- **(F2b)** `‖d ⋆ ν - 𝔼d‖₂² ≤ ((1+η)η)^{1/2}` for `0 ≤ d ≤ ν`. -/
theorem mean_sq_nconv_sub_le {d : ZMod N → ℝ} (h0 : ∀ x, 0 ≤ d x) (h1 : ∀ x, d x ≤ nu N x) :
    mean (fun c => (nconv d (nu N) c - mean d) ^ 2) ≤
      Real.sqrt (energyRatio N * (energyRatio N - 1)) := by
  apply Real.le_sqrt_of_sq_le
  set A : ZMod N → ℝ := sconv d (fun x => d (-x))
  set B : ZMod N → ℝ := fun z => nconv (nu N) (nu N) z - 1
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN' : (N : ℝ) ≠ 0 := hN.ne'
  -- the mean as a sum against `A · B`
  have key : mean (fun c => (nconv d (nu N) c - mean d) ^ 2) =
      ((N : ℝ) ^ 2)⁻¹ * ∑ z, A z * B z := by
    simp_rw [nconv_sub_mean]
    unfold mean
    simp_rw [mul_pow, ← mul_sum]
    rw [sum_sq_sconv d (fun x => nu N x - 1)]
    have : ∀ z, sconv (fun x => nu N x - 1) (fun x => nu N (-x) - 1) z = N * B z :=
      sconv_nu_sub_one
    simp only [this]
    rw [show ∑ z, sconv d (fun x => d (-x)) z * (N * B z) = N * ∑ z, A z * B z by
      rw [mul_sum]; exact sum_congr rfl fun z _ => by ring]
    field_simp
  -- the two energies
  have hA : ∑ z, A z ^ 2 ≤ (N : ℝ) ^ 3 * energyRatio N := by
    have e := mean_nconv_nu_sq (N := N)
    unfold mean at e
    simp_rw [nconv_eq, mul_pow] at e
    rw [← mul_sum] at e
    calc ∑ z, A z ^ 2 ≤ ∑ z, sconv (nu N) (nu N) z ^ 2 := sum_le_sum fun z _ => by
          have := sconv_refl_bounds h0 h1 z
          exact pow_le_pow_left₀ this.1 this.2 2
      _ = (N : ℝ) ^ 3 * energyRatio N := by
          rw [← e]; field_simp
  have hB : ∑ z, B z ^ 2 = (N : ℝ) * (energyRatio N - 1) := by
    have e := mean_sq_sub_one (N := N)
    unfold mean at e
    rw [← e]; field_simp; rfl
  have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod N)) A B
  have hB0 : 0 ≤ ∑ z, B z ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [key, mul_pow]
  calc (((N : ℝ) ^ 2)⁻¹) ^ 2 * (∑ z, A z * B z) ^ 2
      ≤ (((N : ℝ) ^ 2)⁻¹) ^ 2 * ((N ^ 3 * energyRatio N) * (N * (energyRatio N - 1))) := by
        refine mul_le_mul_of_nonneg_left (cs.trans ?_) (by positivity)
        rw [hB]; rw [hB] at hB0
        exact mul_le_mul_of_nonneg_right hA hB0
    _ = energyRatio N * (energyRatio N - 1) := by field_simp

/-- **(F2b), the note's form.** If `η ≤ 1` then `‖d ⋆ ν - 𝔼d‖₂² ≤ (2η)^{1/2}`. -/
theorem mean_sq_nconv_sub_le_sqrt_two {d : ZMod N → ℝ} (h0 : ∀ x, 0 ≤ d x)
    (h1 : ∀ x, d x ≤ nu N x) (hη : energyRatio N - 1 ≤ 1) :
    mean (fun c => (nconv d (nu N) c - mean d) ^ 2) ≤ Real.sqrt (2 * (energyRatio N - 1)) := by
  refine (mean_sq_nconv_sub_le h0 h1).trans (Real.sqrt_le_sqrt ?_)
  have := mean_sq_sub_one (N := N)
  have hη0 : 0 ≤ energyRatio N - 1 := by
    rw [← this]; unfold mean
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  nlinarith

/-- **(F2c), Chebyshev.** For `s > 0`, `μ{d ⋆ ν > 𝔼d + s} ≤ ((1+η)η)^{1/2}/s²`. -/
theorem measure_nconv_gt_le {d : ZMod N → ℝ} (h0 : ∀ x, 0 ≤ d x) (h1 : ∀ x, d x ≤ nu N x)
    {s : ℝ} (hs : 0 < s) :
    (#{c : ZMod N | mean d + s < nconv d (nu N) c} : ℝ) / N ≤
      Real.sqrt (energyRatio N * (energyRatio N - 1)) / s ^ 2 := by
  classical
  refine le_trans ?_ (div_le_div_of_nonneg_right (mean_sq_nconv_sub_le h0 h1) (by positivity))
  unfold mean
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [div_eq_inv_mul, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN.le)
  rw [card_filter, sum_div]
  push_cast
  refine sum_le_sum fun c _ => ?_
  split_ifs with h
  · rw [le_div_iff₀ (by positivity), one_mul]
    have : s ≤ nconv d (nu N) c - (N : ℝ)⁻¹ * ∑ x, d x := by
      linarith
    nlinarith
  · positivity

end RamseyGoldbach.Sparse
