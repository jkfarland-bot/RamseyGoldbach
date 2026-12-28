/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.Kernel

@[expose] public section

/-!
# The cyclic setting of Lemma TR

The integers `[0, X]` are embedded in `G = ZMod (W M')` with `M'` much larger than `X`, and the
kernels of Lemma K live on the fibre group `H = ZMod M'`, acting on `G` through `ι t = W t`.
The smoothing `sm β f (x) = ∑_t β(t) f(x - W t)` has Fourier transform `f̂(ξ) β̂(ξ mod M')`.
-/

namespace RamseyGoldbach.TR

open Finset Real Kernel RamseyGoldbach.Fourier

set_option linter.unusedSectionVars false

variable {W M' : ℕ} [NeZero W] [NeZero M']

instance instNeZeroMul : NeZero (W * M') := ⟨mul_ne_zero (NeZero.ne W) (NeZero.ne M')⟩

/-- `ι t = W t`, the embedding `ZMod M' → ZMod (W M')`. -/
def iota (t : ZMod M') : ZMod (W * M') := (W : ZMod (W * M')) * (t.val : ZMod (W * M'))

theorem natCast_mod_mul (a : ℕ) :
    ((W : ZMod (W * M')) * ((a % M' : ℕ) : ZMod (W * M'))) = (W : ZMod (W * M')) * (a : ZMod (W * M')) := by
  conv_rhs => rw [← Nat.mod_add_div a M']
  push_cast
  rw [mul_add, ← mul_assoc, ← Nat.cast_mul (W) M', ZMod.natCast_self, zero_mul, add_zero]

theorem iota_natCast (a : ℕ) : iota (W := W) (a : ZMod M') = (W : ZMod (W * M')) * (a : ZMod (W * M')) := by
  unfold iota; rw [ZMod.val_natCast, natCast_mod_mul]

theorem iota_add (s t : ZMod M') : iota (W := W) (s + t) = iota s + iota t := by
  unfold iota; rw [ZMod.val_add, natCast_mod_mul]; push_cast; ring

theorem iota_zero : iota (W := W) (0 : ZMod M') = 0 := by simp [iota]

theorem iota_neg (t : ZMod M') : iota (W := W) (-t) = -iota t := by
  have := iota_add (W := W) t (-t)
  rw [add_neg_cancel, iota_zero] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem iota_sub (s t : ZMod M') : iota (W := W) (s - t) = iota s - iota t := by
  rw [sub_eq_add_neg, iota_add, iota_neg, ← sub_eq_add_neg]

theorem iota_intCast (z : ℤ) : iota (W := W) (z : ZMod M') = (W : ZMod (W * M')) * (z : ZMod (W * M')) := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · push_cast; exact iota_natCast n
  · push_cast; rw [iota_neg, iota_natCast]; ring

theorem iota_injective : Function.Injective (iota (W := W) (M' := M')) := by
  intro s t h
  unfold iota at h
  have h1 : ((W * s.val : ℕ) : ZMod (W * M')) = ((W * t.val : ℕ) : ZMod (W * M')) := by
    push_cast; exact h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt, Nat.mod_eq_of_lt] at h1
  · exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne W)) h1)
  · exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt t) (Nat.pos_of_ne_zero (NeZero.ne W))
  · exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt s) (Nat.pos_of_ne_zero (NeZero.ne W))

/-- Reduction `ZMod (W M') → ZMod M'`. -/
def proj : ZMod (W * M') →+* ZMod M' := ZMod.castHom (dvd_mul_left M' W) (ZMod M')

theorem proj_apply (ξ : ZMod (W * M')) : proj ξ = (ξ.val : ZMod M') := by
  unfold proj; rw [ZMod.castHom_apply, ZMod.cast_eq_val]

theorem ch_iota_mul (t : ZMod M') (ξ : ZMod (W * M')) : ch (iota (W := W) t * ξ) = ch (t * proj ξ) := by
  have h1 : iota (W := W) t * ξ = (((W * t.val * ξ.val : ℕ) : ℤ) : ZMod (W * M')) := by
    unfold iota; push_cast; rw [ZMod.natCast_zmod_val]
  have h2 : t * proj ξ = (((t.val * ξ.val : ℕ) : ℤ) : ZMod M') := by
    rw [proj_apply]; push_cast; rw [ZMod.natCast_zmod_val]
  rw [h1, h2]
  change ZMod.stdAddChar _ = ZMod.stdAddChar _
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  have hW : (W : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne W
  push_cast
  field_simp

/-! ## Smoothing -/

/-- `sm β f (x) = ∑_t β(t) f(x - W t)`. -/
noncomputable def sm (β : ZMod M' → ℝ) (f : ZMod (W * M') → ℝ) (x : ZMod (W * M')) : ℝ :=
  ∑ t, β t * f (x - iota t)

theorem sm_nonneg {β : ZMod M' → ℝ} {f : ZMod (W * M') → ℝ} (hβ : ∀ t, 0 ≤ β t) (hf : ∀ x, 0 ≤ f x)
    (x : ZMod (W * M')) : 0 ≤ sm β f x :=
  sum_nonneg fun t _ => mul_nonneg (hβ t) (hf _)

theorem sum_sm {β : ZMod M' → ℝ} (hβ : ∑ t, β t = 1) (f : ZMod (W * M') → ℝ) :
    ∑ x, sm β f x = ∑ x, f x := by
  unfold sm
  rw [sum_comm]
  simp_rw [← mul_sum]
  have : ∀ t : ZMod M', ∑ x, f (x - iota (W := W) t) = ∑ x, f x := fun t =>
    Fintype.sum_equiv (Equiv.subRight (iota t)) _ _ (fun x => rfl)
  simp_rw [this, ← sum_mul, hβ, one_mul]

theorem sm_le_of_le {β : ZMod M' → ℝ} (hβ0 : ∀ t, 0 ≤ β t) (hβ : ∑ t, β t = 1) {f : ZMod (W * M') → ℝ}
    {c : ℝ} (hf : ∀ x, f x ≤ c) (x : ZMod (W * M')) : sm β f x ≤ c := by
  unfold sm
  calc ∑ t, β t * f (x - iota t) ≤ ∑ t, β t * c :=
        sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hf _) (hβ0 t)
    _ = c := by rw [← sum_mul, hβ, one_mul]

theorem sm_add (β : ZMod M' → ℝ) (f g : ZMod (W * M') → ℝ) (x : ZMod (W * M')) :
    sm β (fun y => f y + g y) x = sm β f x + sm β g x := by
  unfold sm; rw [← sum_add_distrib]; exact sum_congr rfl fun t _ => by ring

theorem sm_sum {ι : Type*} (s : Finset ι) (β : ZMod M' → ℝ) (f : ι → ZMod (W * M') → ℝ) (x : ZMod (W * M')) :
    sm β (fun y => ∑ j ∈ s, f j y) x = ∑ j ∈ s, sm β (f j) x := by
  unfold sm; simp_rw [mul_sum]; rw [sum_comm]

/-- Fourier transform of the smoothing. -/
theorem ft_sm (β : ZMod M' → ℝ) (f : ZMod (W * M') → ℝ) (ξ : ZMod (W * M')) :
    ft (fun x => (sm β f x : ℂ)) ξ = ft (fun x => (f x : ℂ)) ξ * ft (fun t => (β t : ℂ)) (proj ξ) := by
  have key : ∀ t : ZMod M', ∑ x, (f (x - iota t) : ℂ) * ch (-(x * ξ)) =
      ch (-(t * proj ξ)) * ∑ y, (f y : ℂ) * ch (-(y * ξ)) := by
    intro t
    rw [mul_sum, ← Fintype.sum_equiv (Equiv.addRight (iota (W := W) t))
      (fun y => (f (y + iota t - iota t) : ℂ) * ch (-((y + iota t) * ξ)))
      (fun x => (f (x - iota t) : ℂ) * ch (-(x * ξ))) (fun y => by rw [Equiv.coe_addRight])]
    refine sum_congr rfl fun y _ => ?_
    rw [add_sub_cancel_right, show -((y + iota (W := W) t) * ξ) = -(y * ξ) + iota t * (-ξ) by ring,
      ch_add, ch_iota_mul, map_neg, show t * -proj ξ = -(t * proj ξ) by ring]
    ring
  unfold ft sm
  push_cast
  calc ∑ x, (∑ t, (β t : ℂ) * (f (x - iota t) : ℂ)) * ch (-(x * ξ))
      = ∑ t, (β t : ℂ) * ∑ x, (f (x - iota t) : ℂ) * ch (-(x * ξ)) := by
        simp_rw [sum_mul, mul_assoc]; rw [sum_comm]; simp_rw [← mul_sum]
    _ = ∑ t, (β t : ℂ) * (ch (-(t * proj ξ)) * ∑ y, (f y : ℂ) * ch (-(y * ξ))) := by simp_rw [key]
    _ = (∑ y, (f y : ℂ) * ch (-(y * ξ))) * ∑ t, (β t : ℂ) * ch (-(t * proj ξ)) := by
        rw [mul_sum]; exact sum_congr rfl fun t _ => by ring

/-! ## Smoothing by a kernel of Lemma K -/

section kernel

variable {S : Finset (ZMod M')} {A T : ℝ}

/-- Lemma K (c) passes to `sm β f` for `f ≥ 0`: `sm(x - W k) ≤ e^{ω(k)} sm(x)`. -/
theorem sm_shift_le (hT : 0 < T) (hA : 0 ≤ A) {f : ZMod (W * M') → ℝ} (hf : ∀ x, 0 ≤ f x)
    (x : ZMod (W * M')) (k : ZMod M') :
    sm (betaK S A T) f (x - iota k) ≤ exp (omegaK S A T k) * sm (betaK S A T) f x := by
  unfold sm
  rw [mul_sum]
  rw [← Fintype.sum_equiv (Equiv.subRight k) (fun t' => betaK S A T (t' - k) * f (x - iota k - iota (t' - k)))
    (fun t => betaK S A T t * f (x - iota k - iota t)) (fun t' => rfl)]
  refine sum_le_sum fun t' _ => ?_
  rw [iota_sub, show x - iota (W := W) k - (iota t' - iota k) = x - iota t' by ring]
  have h := betaK_shift (S := S) hT hA t' (-k)
  rw [omegaK_neg, ← sub_eq_add_neg] at h
  have := hf (x - iota t')
  nlinarith

theorem sm_shift_ge (hT : 0 < T) (hA : 0 ≤ A) {f : ZMod (W * M') → ℝ} (hf : ∀ x, 0 ≤ f x)
    (x : ZMod (W * M')) (k : ZMod M') :
    exp (-omegaK S A T k) * sm (betaK S A T) f x ≤ sm (betaK S A T) f (x - iota k) := by
  have h := sm_shift_le (S := S) hT hA hf (x - iota k) (-k)
  rw [iota_neg, sub_neg_eq_add, sub_add_cancel, omegaK_neg] at h
  rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
  exact h

/-- Symmetry of the smoothing in the inner product (`β` even). -/
theorem sum_mul_sm (a f : ZMod (W * M') → ℝ) :
    ∑ x, a x * sm (betaK S A T) f x = ∑ y, f y * sm (betaK S A T) a y := by
  have hL : ∀ t : ZMod M', ∑ x, a x * (betaK S A T t * f (x - iota t)) =
      betaK S A T t * ∑ y, f y * a (y + iota t) := by
    intro t
    rw [mul_sum, ← Fintype.sum_equiv (Equiv.addRight (iota (W := W) t))
      (fun y => a (y + iota t) * (betaK S A T t * f (y + iota t - iota t)))
      (fun x => a x * (betaK S A T t * f (x - iota t))) (fun y => by rw [Equiv.coe_addRight])]
    exact sum_congr rfl fun y _ => by rw [add_sub_cancel_right]; ring
  have hR : ∀ t : ZMod M', ∑ y, f y * (betaK S A T t * a (y - iota t)) =
      betaK S A T t * ∑ y, f y * a (y - iota t) := by
    intro t; rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
  unfold sm
  simp_rw [mul_sum]
  rw [sum_comm]; conv_rhs => rw [sum_comm]
  simp_rw [hL, hR]
  rw [← Fintype.sum_equiv (Equiv.neg (ZMod M'))
    (fun t => betaK S A T (-t) * ∑ y, f y * a (y - iota (-t)))
    (fun t => betaK S A T t * ∑ y, f y * a (y - iota t)) (fun t => rfl)]
  refine sum_congr rfl fun t _ => ?_
  rw [betaK_neg, iota_neg]; simp only [sub_neg_eq_add]

end kernel

end RamseyGoldbach.TR
