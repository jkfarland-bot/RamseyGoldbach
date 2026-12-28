module

public import Mathlib

@[expose] public section

/-!
# Fourier analysis on `ZMod N`

A small self-contained toolkit for the residue-model arguments of `NOTE_THETA3_v1_1` §3 (unnormalised
conventions; the note's expectations are recovered by dividing by `N`):

* `ft f k = ∑ₓ f x · e(-xk/N)` (the transform),
* `conv f g z = ∑ₓ f x · g (z - x)` (convolution),
* `ft_conv`: `ft (conv f g) = ft f · ft g`,
* `orth`: `∑ᵢ e(ti/N) = N · [t = 0]`,
* `parseval`: `∑ₖ ft f k · conj (ft g k) = N · ∑ₓ f x · conj (g x)`,
* `energy_eq`: `N · ∑_z |conv f f z|² = ∑ₖ |ft f k|⁴` (additive energy).
-/

namespace RamseyGoldbach.Fourier

open Finset ZMod ComplexConjugate

variable {N : ℕ} [NeZero N]

/-- `e(a/N)` as a complex number. -/
noncomputable abbrev ch (a : ZMod N) : ℂ := stdAddChar a

theorem ch_add (a b : ZMod N) : ch (a + b) = ch a * ch b := AddChar.map_add_eq_mul _ _ _

theorem ch_zero : ch (0 : ZMod N) = 1 := AddChar.map_zero_eq_one _

theorem conj_ch (a : ZMod N) : conj (ch a) = ch (-a) := by
  rw [ch, ch, stdAddChar_apply, stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

theorem norm_ch (a : ZMod N) : ‖ch a‖ = 1 := by simp [ch, stdAddChar_apply]

theorem ch_mul_ch_neg (a : ZMod N) : ch a * ch (-a) = 1 := by
  rw [← ch_add, add_neg_cancel, ch_zero]

/-- Orthogonality: `∑ᵢ e(ti/N) = N` if `t = 0`, else `0`. -/
theorem orth (t : ZMod N) : ∑ i : ZMod N, ch (t * i) = if t = 0 then (N : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · exact AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar N h)

/-- The (unnormalised) Fourier transform. -/
noncomputable def ft (f : ZMod N → ℂ) (k : ZMod N) : ℂ := ∑ x, f x * ch (-(x * k))

/-- Convolution `(f ⋆ g)(z) = ∑ₓ f x g(z - x)`. -/
noncomputable def conv (f g : ZMod N → ℂ) (z : ZMod N) : ℂ := ∑ x, f x * g (z - x)

theorem ft_conv (f g : ZMod N → ℂ) (k : ZMod N) : ft (conv f g) k = ft f k * ft g k := by
  simp only [ft, conv, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum, ← Equiv.sum_comp (Equiv.addLeft x)]
  refine sum_congr rfl fun y _ => ?_
  simp only [Equiv.coe_addLeft, add_sub_cancel_left]
  have : ch (-((x + y) * k)) = ch (-(x * k)) * ch (-(y * k)) := by rw [← ch_add]; ring_nf
  rw [this]; ring

theorem conv_comm (f g : ZMod N → ℂ) : conv f g = conv g f := by
  funext z
  simp only [conv]
  rw [← Equiv.sum_comp (Equiv.subLeft z)]
  refine sum_congr rfl fun x _ => ?_
  simp [mul_comm]

/-- Parseval / Plancherel. -/
theorem parseval (f g : ZMod N → ℂ) :
    ∑ k, ft f k * conj (ft g k) = (N : ℂ) * ∑ x, f x * conj (g x) := by
  simp only [ft, map_sum, map_mul, conj_ch, neg_neg, sum_mul, mul_sum]
  rw [sum_comm]
  simp_rw [show ∀ k x y, f x * ch (-(x * k)) * (conj (g y) * ch (y * k)) =
      f x * conj (g y) * ch ((y - x) * k) by intro k x y; rw [mul_mul_mul_comm, ← ch_add]; ring_nf]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  simp_rw [← mul_sum, orth, sub_eq_zero]
  simp [mul_comm]

theorem sum_normSq_ft (f : ZMod N → ℂ) :
    ∑ k, (‖ft f k‖ ^ 2 : ℝ) = N * ∑ x, (‖f x‖ ^ 2 : ℝ) := by
  have h := parseval f f
  simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h

/-- Additive energy: `N · ∑_z |f ⋆ f (z)|² = ∑ₖ |f̂(k)|⁴`. -/
theorem energy_eq (f : ZMod N → ℂ) :
    (N : ℝ) * ∑ z, ‖conv f f z‖ ^ 2 = ∑ k, ‖ft f k‖ ^ 4 := by
  rw [← sum_normSq_ft]
  refine sum_congr rfl fun k _ => ?_
  rw [ft_conv, norm_mul]; ring

end RamseyGoldbach.Fourier
