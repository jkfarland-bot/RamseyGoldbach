/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.TRSpectrum

@[expose] public section

/-!
# Lemma TR, Step 7: comparing `f ⋆ f` with `g ⋆ g`

If `ĝ` is dominated by `f̂` frequency-wise (as for `g = sm β f` with `0 ≤ β̂ ≤ 1`) and
`|f̂ - ĝ| ≤ U` everywhere, then `N ∑_z |f⋆f - g⋆g|² ≤ 4U ∑_k |f̂(k)|³`.
-/

namespace RamseyGoldbach.TR

open Finset RamseyGoldbach.Fourier

variable {N : ℕ} [NeZero N]

theorem conv_sub_conv (F G : ZMod N → ℂ) (k : ZMod N) :
    ft (fun z => conv F F z - conv G G z) k = (ft F k - ft G k) * (ft F k + ft G k) := by
  have h : ft (fun z => conv F F z - conv G G z) k = ft (conv F F) k - ft (conv G G) k := by
    unfold ft; rw [← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
  rw [h, ft_conv, ft_conv]; ring

/-- **Step 7.** -/
theorem sum_norm_conv_sub_sq_le (F G : ZMod N → ℂ) {U : ℝ}
    (hU : ∀ k, ‖ft F k - ft G k‖ ≤ U) (hdom : ∀ k, ‖ft F k - ft G k‖ ≤ ‖ft F k‖)
    (hG : ∀ k, ‖ft G k‖ ≤ ‖ft F k‖) :
    (N : ℝ) * ∑ z, ‖conv F F z - conv G G z‖ ^ 2 ≤ 4 * U * ∑ k, ‖ft F k‖ ^ 3 := by
  have h := sum_normSq_ft (fun z => conv F F z - conv G G z)
  rw [← h, mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [conv_sub_conv, norm_mul, mul_pow]
  have h1 : ‖ft F k + ft G k‖ ≤ 2 * ‖ft F k‖ := by
    calc _ ≤ ‖ft F k‖ + ‖ft G k‖ := norm_add_le _ _
      _ ≤ 2 * ‖ft F k‖ := by linarith [hG k]
  have h2 : ‖ft F k - ft G k‖ ^ 2 ≤ U * ‖ft F k‖ := by
    rw [sq]
    exact mul_le_mul (hU k) (hdom k) (norm_nonneg _) ((norm_nonneg _).trans (hU k))
  have h3 : ‖ft F k + ft G k‖ ^ 2 ≤ (2 * ‖ft F k‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  calc ‖ft F k - ft G k‖ ^ 2 * ‖ft F k + ft G k‖ ^ 2 ≤ (U * ‖ft F k‖) * (2 * ‖ft F k‖) ^ 2 :=
        mul_le_mul h2 h3 (by positivity) (mul_nonneg ((norm_nonneg _).trans (hU k)) (norm_nonneg _))
    _ = 4 * U * ‖ft F k‖ ^ 3 := by ring


/-! ## The smoothed function -/

section smooth

open Kernel Real

variable {W M' : ℕ} [NeZero W] [NeZero M'] {S : Finset (ZMod M')} {A T : ℝ}

theorem absZ_proj_le (η : ZMod (W * M')) : absZ (proj η) ≤ absZ η :=
  absZ_le_of_cast _ η.valMinAbs (by rw [← map_intCast proj, ZMod.coe_valMinAbs])

theorem ft_sm_betaK (f : ZMod (W * M') → ℝ) (ξ : ZMod (W * M')) :
    ft (fun x => (sm (betaK S A T) f x : ℂ)) ξ =
      ft (fun x => (f x : ℂ)) ξ * (hatK S A T (proj ξ) : ℂ) := by
  rw [ft_sm, ft_betaK]

theorem norm_ft_sub_sm (f : ZMod (W * M') → ℝ) (ξ : ZMod (W * M')) :
    ‖ft (fun x => (f x : ℂ)) ξ - ft (fun x => (sm (betaK S A T) f x : ℂ)) ξ‖ =
      ‖ft (fun x => (f x : ℂ)) ξ‖ * (1 - hatK S A T (proj ξ)) := by
  rw [ft_sm_betaK, ← mul_one_sub, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hatK_le_one S A T _))]

/-- **Step 7 for `g = sm β f`.** -/
theorem sum_norm_conv_sm_sq_le (f : ZMod (W * M') → ℝ) {U : ℝ}
    (hU : ∀ ξ, ‖ft (fun x => (f x : ℂ)) ξ‖ * (1 - hatK S A T (proj ξ)) ≤ U) :
    ((W * M' : ℕ) : ℝ) * ∑ z, ‖conv (fun x => (f x : ℂ)) (fun x => (f x : ℂ)) z -
        conv (fun x => (sm (betaK S A T) f x : ℂ)) (fun x => (sm (betaK S A T) f x : ℂ)) z‖ ^ 2 ≤
      4 * U * ∑ ξ, ‖ft (fun x => (f x : ℂ)) ξ‖ ^ 3 := by
  refine sum_norm_conv_sub_sq_le _ _ (fun ξ => ?_) (fun ξ => ?_) (fun ξ => ?_)
  · rw [norm_ft_sub_sm]; exact hU ξ
  · rw [norm_ft_sub_sm]
    exact mul_le_of_le_one_right (norm_nonneg _) (by linarith [hatK_nonneg (S := S) (A := A) (T := T) (proj ξ)])
  · rw [ft_sm_betaK, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hatK_nonneg S A T _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (hatK_le_one S A T _)

/-- **Claim U, near a net point**: if `ξ` is within `absZ (ξ - a)` of `a`, the loss `1 - β̂` at `ξ`
is controlled by the loss at `a` and the first moment of `β`. -/
theorem one_sub_hatK_proj_le (ξ a : ZMod (W * M')) :
    1 - hatK S A T (proj ξ) ≤ 2 * (1 - hatK S A T (proj a)) +
      4 * π * ((absZ (ξ - a) : ℝ) / M') * ∑ t, betaK S A T t * (absZ t : ℝ) := by
  have h := one_sub_hatK_add_le (S := S) (A := A) (T := T) (proj a) (proj (ξ - a))
  rw [← map_add, add_sub_cancel] at h
  refine h.trans ?_
  have hM : (0 : ℝ) < M' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M')
  have hs : 0 ≤ ∑ t, betaK S A T t * (absZ t : ℝ) :=
    sum_nonneg fun t _ => mul_nonneg (betaK_pos S A T t).le (Nat.cast_nonneg _)
  have hp : (absZ (proj (ξ - a)) : ℝ) ≤ absZ (ξ - a) := by exact_mod_cast absZ_proj_le _
  gcongr

end smooth

end RamseyGoldbach.TR
