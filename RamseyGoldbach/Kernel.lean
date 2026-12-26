/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import RamseyGoldbach.Fourier

/-!
# Lemma K: positive-definite, log-Lipschitz kernels on `ZMod M`

The note's kernel `w(t) = exp(-|t|/T - A ∑_{θ ∈ S} sin²(π θ t))` is used here through its
*convolution square* `β = w ⋆ w / (∑ w)²`. Then `β̂ = ŵ² / (∑ w)² ≥ 0` without Jacobi–Anger, and the
log-Lipschitz property, the concentration on the Bohr set and the tail bounds pass from `w` to `β`.

Everything lives on `ZMod M`: `|t|` is the distance of `t` to `0` and `‖x‖ = |x|/M`.
-/

namespace RamseyGoldbach.Kernel

open Finset Real

set_option linter.unusedSectionVars false

variable {M : ℕ} [NeZero M]

/-! ## Distance to zero -/

/-- `|t|`, the distance of `t` to `0` in `ZMod M`. -/
def absZ (t : ZMod M) : ℕ := t.valMinAbs.natAbs

/-- `‖x / M‖`, the distance of `x/M` to the nearest integer. -/
noncomputable def nrm (x : ZMod M) : ℝ := (absZ x : ℝ) / M

theorem absZ_zero : absZ (0 : ZMod M) = 0 := by simp [absZ]

theorem absZ_neg (x : ZMod M) : absZ (-x) = absZ x := ZMod.natAbs_valMinAbs_neg x

theorem absZ_add_le (a b : ZMod M) : absZ (a + b) ≤ absZ a + absZ b :=
  (ZMod.natAbs_valMinAbs_add_le a b).trans (Int.natAbs_add_le _ _)

theorem absZ_sub_le (a b : ZMod M) : absZ (a - b) ≤ absZ a + absZ b := by
  rw [sub_eq_add_neg]; exact (absZ_add_le _ _).trans (by rw [absZ_neg])

theorem absZ_le_half (x : ZMod M) : absZ x ≤ M / 2 := ZMod.natAbs_valMinAbs_le x

/-- Minimality: `|x| ≤ |z|` for every integer `z` representing `x`. -/
theorem absZ_le_of_cast (x : ZMod M) (z : ℤ) (h : (z : ZMod M) = x) : absZ x ≤ z.natAbs :=
  ZMod.natAbs_min_of_le_div_two M _ _ (by rw [ZMod.coe_valMinAbs, h]) (absZ_le_half x)

theorem absZ_mul_le (a b : ZMod M) : absZ (a * b) ≤ absZ a * absZ b := by
  have := absZ_le_of_cast (a * b) (a.valMinAbs * b.valMinAbs) (by push_cast; simp [ZMod.coe_valMinAbs])
  rwa [Int.natAbs_mul] at this

theorem absZ_natCast {n : ℕ} (h : n ≤ M / 2) : absZ (n : ZMod M) = n := by
  simp [absZ, ZMod.valMinAbs_natCast_of_le_half h]

theorem absZ_intCast {z : ℤ} (h : z.natAbs ≤ M / 2) : absZ (z : ZMod M) = z.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · simp only [Int.natAbs_natCast] at h ⊢; push_cast; exact absZ_natCast h
  · simp only [Int.natAbs_neg, Int.natAbs_natCast] at h ⊢; push_cast; rw [absZ_neg]
    exact absZ_natCast h

theorem nrm_nonneg (x : ZMod M) : 0 ≤ nrm x := by unfold nrm; positivity

theorem nrm_neg (x : ZMod M) : nrm (-x) = nrm x := by simp [nrm, absZ_neg]

theorem nrm_add_le (a b : ZMod M) : nrm (a + b) ≤ nrm a + nrm b := by
  unfold nrm; rw [← add_div]
  gcongr; exact_mod_cast absZ_add_le a b

theorem nrm_le_half (x : ZMod M) : nrm x ≤ 1 / 2 := by
  unfold nrm
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  rw [div_le_iff₀ hM]
  have : (absZ x : ℝ) * 2 ≤ M := by
    have h := absZ_le_half x
    have : absZ x * 2 ≤ M := by omega
    exact_mod_cast this
  linarith

theorem nrm_eq_abs (x : ZMod M) : nrm x = |(x.valMinAbs : ℝ)| / M := by
  simp [nrm, absZ, Nat.cast_natAbs]

/-! ## `sin²(π x / M)` -/

/-- `sin²(π x/M)`, computed from the representative of least absolute value. -/
noncomputable def ssq (x : ZMod M) : ℝ := Real.sin (π * x.valMinAbs / M) ^ 2

theorem ssq_nonneg (x : ZMod M) : 0 ≤ ssq x := sq_nonneg _

theorem ssq_le_one (x : ZMod M) : ssq x ≤ 1 := by
  unfold ssq; rw [sq_le_one_iff_abs_le_one]; exact abs_sin_le_one _

/-- `sin²` is `1`-periodic, so `ssq` may be computed from any representative. -/
theorem ssq_eq_of_cast (x : ZMod M) (z : ℤ) (h : (z : ZMod M) = x) :
    ssq x = Real.sin (π * z / M) ^ 2 := by
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have : ((x.valMinAbs : ℤ) : ZMod M) = (z : ZMod M) := by rw [ZMod.coe_valMinAbs, h]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at this
  obtain ⟨m, hm⟩ := this
  have hz : (z : ℝ) = x.valMinAbs + M * m := by
    have : (z : ℝ) - x.valMinAbs = M * m := by exact_mod_cast hm
    linarith
  unfold ssq
  rw [hz, show π * ((x.valMinAbs : ℝ) + M * m) / M = π * x.valMinAbs / M + m * π by
    field_simp]
  rw [Real.sin_add_int_mul_pi]
  have h1 : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
  rw [mul_pow, h1, one_mul]

theorem ssq_neg (x : ZMod M) : ssq (-x) = ssq x := by
  rw [ssq_eq_of_cast (-x) (-x.valMinAbs) (by simp [ZMod.coe_valMinAbs])]
  unfold ssq; push_cast
  rw [show π * -(x.valMinAbs : ℝ) / M = -(π * x.valMinAbs / M) by ring, Real.sin_neg, neg_sq]

theorem sin_sq_sub_sin_sq (a b : ℝ) : sin a ^ 2 - sin b ^ 2 = sin (a + b) * sin (a - b) := by
  rw [sin_add, sin_sub]
  have ha := sin_sq_add_cos_sq a
  have hb := sin_sq_add_cos_sq b
  nlinarith [ha, hb]

/-- `|sin²(π(x+y)) - sin²(πx)| ≤ π ‖y‖`. -/
theorem abs_ssq_add_sub_le (x y : ZMod M) : |ssq (x + y) - ssq x| ≤ π * nrm y := by
  rw [ssq_eq_of_cast (x + y) (x.valMinAbs + y.valMinAbs) (by push_cast; simp [ZMod.coe_valMinAbs])]
  unfold ssq
  rw [sin_sq_sub_sin_sq, abs_mul]
  have h1 : |sin (π * ((x.valMinAbs + y.valMinAbs : ℤ) : ℝ) / M + π * x.valMinAbs / M)| ≤ 1 :=
    abs_sin_le_one _
  have h2 : |sin (π * ((x.valMinAbs + y.valMinAbs : ℤ) : ℝ) / M - π * x.valMinAbs / M)| ≤ π * nrm y := by
    refine (abs_sin_le_abs).trans (le_of_eq ?_)
    rw [nrm_eq_abs]; push_cast
    rw [show π * ((x.valMinAbs : ℝ) + y.valMinAbs) / M - π * x.valMinAbs / M =
      π * (y.valMinAbs / M) by ring]
    have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
    rw [abs_mul, abs_of_pos pi_pos, abs_div, abs_of_pos hM]
  calc _ ≤ 1 * (π * nrm y) := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = π * nrm y := one_mul _

theorem ssq_le_pi_nrm (x : ZMod M) : ssq x ≤ π * nrm x := by
  have := abs_ssq_add_sub_le 0 x
  rw [zero_add] at this
  have h0 : ssq (0 : ZMod M) = 0 := by simp [ssq]
  rw [h0, sub_zero, abs_of_nonneg (ssq_nonneg _)] at this
  exact this

/-- `sin²(πx) ≥ 4 ‖x‖²` (Jordan). -/
theorem four_nrm_sq_le_ssq (x : ZMod M) : 4 * nrm x ^ 2 ≤ ssq x := by
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  set u : ℝ := |(x.valMinAbs : ℝ)| / M with hu
  have hn : nrm x = u := nrm_eq_abs x
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 / 2 := hn ▸ nrm_le_half x
  have hs : ssq x = sin (π * u) ^ 2 := by
    unfold ssq
    rcases abs_cases (x.valMinAbs : ℝ) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [hu, h]; ring_nf
    · rw [hu, h, neg_div, mul_neg, sin_neg, neg_sq]; ring_nf
  rw [hn, hs]
  have h1 := mul_le_sin (x := π * u) (by positivity) (by nlinarith [pi_pos])
  have h2 : 2 / π * (π * u) = 2 * u := by field_simp
  rw [h2] at h1
  nlinarith

theorem ssq_le_sq (x : ZMod M) : ssq x ≤ (π * nrm x) ^ 2 := by
  unfold ssq
  refine sin_sq_le_sq.trans (le_of_eq ?_)
  rw [nrm_eq_abs, mul_div_assoc, mul_pow, mul_pow, div_pow, div_pow, sq_abs]

theorem ssq_zero : ssq (0 : ZMod M) = 0 := by simp [ssq]

/-- `Re e(x/M) = 1 - 2 sin²(πx/M)`. -/
theorem re_ch (x : ZMod M) : (Fourier.ch x).re = 1 - 2 * ssq x := by
  have hx : Fourier.ch x = Complex.exp (2 * π * Complex.I * (x.valMinAbs : ℤ) / M) := by
    conv_lhs => rw [← ZMod.coe_valMinAbs x]
    exact ZMod.stdAddChar_coe _
  rw [hx, show 2 * (π : ℂ) * Complex.I * ((x.valMinAbs : ℤ) : ℂ) / (M : ℂ) =
    ((2 * π * x.valMinAbs / M : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_ofReal_mul_I_re]
  unfold ssq
  rw [show 2 * π * (x.valMinAbs : ℝ) / M = 2 * (π * x.valMinAbs / M) by ring, cos_two_mul,
    cos_sq']
  ring

/-! ## The kernel `β = w ⋆ w / (∑ w)²` -/

section kernel

variable (S : Finset (ZMod M)) (A T : ℝ)

/-- `w(t) = exp(-|t|/T - A ∑_{θ ∈ S} sin²(π θ t/M))`. -/
noncomputable def wK (t : ZMod M) : ℝ :=
  Real.exp (-(absZ t : ℝ) / T - A * ∑ θ ∈ S, ssq (θ * t))

/-- `∑ w`. -/
noncomputable def Zw : ℝ := ∑ t, wK S A T t

/-- The kernel `β = w ⋆ w / (∑ w)²`. -/
noncomputable def betaK (t : ZMod M) : ℝ := (∑ s, wK S A T s * wK S A T (t - s)) / Zw S A T ^ 2

/-- The log-Lipschitz modulus `ω(k) = |k|/T + π A ∑_{θ ∈ S} ‖θ k‖`. -/
noncomputable def omegaK (k : ZMod M) : ℝ := absZ k / T + π * A * ∑ θ ∈ S, nrm (θ * k)

theorem wK_pos (t : ZMod M) : 0 < wK S A T t := exp_pos _

theorem wK_neg (t : ZMod M) : wK S A T (-t) = wK S A T t := by
  unfold wK; simp only [absZ_neg, mul_neg, ssq_neg]

variable {S A T}

theorem wK_le_exp (hA : 0 ≤ A) (t : ZMod M) : wK S A T t ≤ exp (-(absZ t : ℝ) / T) := by
  unfold wK
  apply exp_le_exp.mpr
  have : 0 ≤ A * ∑ θ ∈ S, ssq (θ * t) := mul_nonneg hA (sum_nonneg fun _ _ => ssq_nonneg _)
  linarith

theorem wK_le_one (hT : 0 < T) (hA : 0 ≤ A) (t : ZMod M) : wK S A T t ≤ 1 := by
  refine (wK_le_exp hA t).trans ?_
  rw [exp_le_one_iff, neg_div]
  have : 0 ≤ (absZ t : ℝ) / T := by positivity
  linarith

variable (S A T) in
theorem Zw_pos : 0 < Zw S A T := sum_pos (fun t _ => wK_pos S A T t) univ_nonempty

theorem omegaK_neg (k : ZMod M) : omegaK S A T (-k) = omegaK S A T k := by
  unfold omegaK; simp only [absZ_neg, mul_neg, nrm_neg]

theorem omegaK_nonneg (hT : 0 < T) (hA : 0 ≤ A) (k : ZMod M) : 0 ≤ omegaK S A T k := by
  unfold omegaK
  have := sum_nonneg fun θ (_ : θ ∈ S) => nrm_nonneg (θ * k)
  have : 0 ≤ π * A := mul_nonneg pi_pos.le hA
  positivity

/-- **Lemma K (c)** for `w`. -/
theorem wK_shift (hT : 0 < T) (hA : 0 ≤ A) (t k : ZMod M) :
    wK S A T (t + k) ≤ exp (omegaK S A T k) * wK S A T t := by
  unfold wK omegaK
  rw [← exp_add]
  apply exp_le_exp.mpr
  have h1 : (absZ t : ℝ) ≤ absZ (t + k) + absZ k := by
    have := absZ_add_le (t + k) (-k)
    rw [add_neg_cancel_right, absZ_neg] at this
    exact_mod_cast this
  have h1' : (absZ t : ℝ) / T ≤ absZ (t + k) / T + absZ k / T := by
    rw [← add_div]; exact div_le_div_of_nonneg_right h1 hT.le
  have h2 : ∑ θ ∈ S, ssq (θ * t) ≤ ∑ θ ∈ S, ssq (θ * (t + k)) + π * ∑ θ ∈ S, nrm (θ * k) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun θ _ => ?_
    have := abs_ssq_add_sub_le (θ * t) (θ * k)
    rw [← mul_add] at this
    linarith [le_abs_self (ssq (θ * (t + k)) - ssq (θ * t)), neg_abs_le (ssq (θ * (t + k)) - ssq (θ * t))]
  have h3 := mul_le_mul_of_nonneg_left h2 hA
  rw [neg_div, neg_div]
  nlinarith

/-- `β(t) (∑ w)² = ∑_s w(s) w(t - s)`. -/
theorem betaK_mul (t : ZMod M) :
    betaK S A T t * Zw S A T ^ 2 = ∑ s, wK S A T s * wK S A T (t - s) := by
  unfold betaK; field_simp [(Zw_pos S A T).ne']

variable (S A T) in
/-- **Lemma K (a)**: `β > 0`. -/
theorem betaK_pos (t : ZMod M) : 0 < betaK S A T t := by
  unfold betaK
  have := Zw_pos S A T
  exact div_pos (sum_pos (fun s _ => mul_pos (wK_pos S A T s) (wK_pos S A T _)) univ_nonempty)
    (by positivity)

variable (S A T) in
/-- **Lemma K (a)**: `β` is even. -/
theorem betaK_neg (t : ZMod M) : betaK S A T (-t) = betaK S A T t := by
  have h : ∑ s, wK S A T s * wK S A T (-t - s) = ∑ s, wK S A T s * wK S A T (t - s) := by
    rw [← Fintype.sum_equiv (Equiv.neg (ZMod M)) (fun s => wK S A T (-s) * wK S A T (-t - -s))
      (fun s => wK S A T s * wK S A T (-t - s)) (fun s => by simp)]
    refine sum_congr rfl fun s _ => ?_
    rw [wK_neg, show -t - -s = -(t - s) by ring, wK_neg]
  simp only [betaK, h]

variable (S A T) in
/-- `∑_t β(t) F(t) = (∑ w)⁻² ∑_{s,u} w(s) w(u) F(s + u)`. -/
theorem sum_betaK_mul (F : ZMod M → ℝ) :
    ∑ t, betaK S A T t * F t =
      (∑ s, ∑ u, wK S A T s * wK S A T u * F (s + u)) / Zw S A T ^ 2 := by
  unfold betaK
  simp_rw [div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [div_left_inj₀ (pow_ne_zero 2 (Zw_pos S A T).ne')]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [← Fintype.sum_equiv (Equiv.addLeft s) (fun u => wK S A T s * wK S A T (s + u - s) * F (s + u))
    (fun t => wK S A T s * wK S A T (t - s) * F t) (fun u => by simp)]
  simp

variable (S A T) in
/-- **Lemma K (a)**: `∑ β = 1`. -/
theorem sum_betaK : ∑ t, betaK S A T t = 1 := by
  have h := sum_betaK_mul S A T (fun _ => 1)
  simp only [mul_one] at h
  rw [h, ← sum_mul_sum, ← Zw, sq, div_self (mul_pos (Zw_pos S A T) (Zw_pos S A T)).ne']

/-- **Lemma K (c)**: `β(t + k) ≤ e^{ω(k)} β(t)`. -/
theorem betaK_shift (hT : 0 < T) (hA : 0 ≤ A) (t k : ZMod M) :
    betaK S A T (t + k) ≤ exp (omegaK S A T k) * betaK S A T t := by
  unfold betaK
  rw [mul_div_assoc', mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun s _ => ?_) (by positivity)
  rw [show t + k - s = (t - s) + k by ring]
  have := wK_shift (S := S) hT hA (t - s) k
  have := wK_pos S A T s
  nlinarith

/-- **Lemma K (c)**, lower bound: `e^{-ω(k)} β(t) ≤ β(t + k)`. -/
theorem betaK_shift_ge (hT : 0 < T) (hA : 0 ≤ A) (t k : ZMod M) :
    exp (-omegaK S A T k) * betaK S A T t ≤ betaK S A T (t + k) := by
  have h := betaK_shift (S := S) hT hA (t + k) (-k)
  rw [add_neg_cancel_right, omegaK_neg] at h
  rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
  exact h

/-! ### Fourier side: `β̂ = ŵ² / (∑ w)² ∈ [0, 1]` -/

variable (S A T) in
/-- `β̂(ξ) = (Re ŵ(ξ))² / (∑ w)²`. -/
noncomputable def hatK (ξ : ZMod M) : ℝ := (Fourier.ft (fun t => (wK S A T t : ℂ)) ξ).re ^ 2 / Zw S A T ^ 2

theorem ft_wK_real (ξ : ZMod M) :
    Fourier.ft (fun t => (wK S A T t : ℂ)) ξ = ((Fourier.ft (fun t => (wK S A T t : ℂ)) ξ).re : ℂ) := by
  rw [eq_comm, ← Complex.conj_eq_iff_re]
  unfold Fourier.ft
  rw [map_sum]
  simp only [map_mul, Complex.conj_ofReal, Fourier.conj_ch, neg_neg]
  rw [← Fintype.sum_equiv (Equiv.neg (ZMod M)) (fun x => (wK S A T (-x) : ℂ) * Fourier.ch (-x * ξ))
    (fun x => (wK S A T x : ℂ) * Fourier.ch (x * ξ)) (fun x => by simp)]
  refine sum_congr rfl fun x _ => ?_
  rw [wK_neg, neg_mul]

variable (S A T) in
/-- **Lemma K (b)**: `β̂(ξ) = hatK ξ`, a real number. -/
theorem ft_betaK (ξ : ZMod M) :
    Fourier.ft (fun t => (betaK S A T t : ℂ)) ξ = (hatK S A T ξ : ℂ) := by
  have hZ := (Zw_pos S A T).ne'
  have h1 : (fun t => (betaK S A T t : ℂ)) =
      fun t => ((Zw S A T ^ 2)⁻¹ : ℂ) * Fourier.conv (fun t => (wK S A T t : ℂ))
        (fun t => (wK S A T t : ℂ)) t := by
    funext t; unfold betaK Fourier.conv; push_cast; rw [div_eq_inv_mul]
  have h2 : ∀ (c : ℂ) (f : ZMod M → ℂ) (k : ZMod M),
      Fourier.ft (fun t => c * f t) k = c * Fourier.ft f k := by
    intro c f k; unfold Fourier.ft; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  rw [h1, h2, Fourier.ft_conv, ft_wK_real]
  unfold hatK; push_cast; ring

theorem norm_ft_wK_le (ξ : ZMod M) : ‖Fourier.ft (fun t => (wK S A T t : ℂ)) ξ‖ ≤ Zw S A T := by
  unfold Fourier.ft Zw
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun x _ => ?_))
  rw [norm_mul, Fourier.norm_ch, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (wK_pos S A T x)]

variable (S A T) in
theorem hatK_nonneg (ξ : ZMod M) : 0 ≤ hatK S A T ξ := by unfold hatK; positivity

variable (S A T) in
theorem hatK_le_one (ξ : ZMod M) : hatK S A T ξ ≤ 1 := by
  unfold hatK
  have hZ := Zw_pos S A T
  rw [div_le_one (by positivity)]
  have h1 := (Complex.abs_re_le_norm (Fourier.ft (fun t => (wK S A T t : ℂ)) ξ)).trans
    (norm_ft_wK_le ξ)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h1 2

variable (S A T) in
/-- `β̂(ξ) = ∑_t β(t) (1 - 2 sin²(π ξ t/M))`. -/
theorem hatK_eq_sum (ξ : ZMod M) : hatK S A T ξ = ∑ t, betaK S A T t * (1 - 2 * ssq (t * ξ)) := by
  have h := congrArg Complex.re (ft_betaK S A T ξ)
  rw [Complex.ofReal_re] at h
  rw [← h]
  unfold Fourier.ft
  rw [Complex.re_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [Complex.re_ofReal_mul, re_ch, ssq_neg]

variable (S A T) in
/-- `1 - β̂(ξ) = 2 ∑_t β(t) sin²(π ξ t/M)`. -/
theorem one_sub_hatK (ξ : ZMod M) : 1 - hatK S A T ξ = 2 * ∑ t, betaK S A T t * ssq (t * ξ) := by
  rw [hatK_eq_sum]
  have : ∑ t, betaK S A T t * (1 - 2 * ssq (t * ξ)) =
      ∑ t, betaK S A T t - 2 * ∑ t, betaK S A T t * ssq (t * ξ) := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun t _ => by ring
  rw [this, sum_betaK]; ring

variable (S A T) in
/-- **Lemma K (b)**: `M⁻¹ ∑_ξ β̂(ξ) = β(0)`. -/
theorem sum_hatK : ∑ ξ, hatK S A T ξ = M * betaK S A T 0 := by
  have h : ∑ ξ, Fourier.ft (fun t => (betaK S A T t : ℂ)) ξ = (M : ℂ) * (betaK S A T 0 : ℂ) := by
    unfold Fourier.ft
    rw [sum_comm]
    simp_rw [← mul_sum, show ∀ x ξ : ZMod M, -(x * ξ) = -x * ξ from fun x ξ => by ring,
      Fourier.orth, neg_eq_zero]
    simp [mul_comm]
  simp_rw [ft_betaK] at h
  exact_mod_cast h

/-- `β(0) ≤ 1/∑ w`. -/
theorem betaK_zero_le (hT : 0 < T) (hA : 0 ≤ A) : betaK S A T 0 ≤ 1 / Zw S A T := by
  have hZ := Zw_pos S A T
  have h := betaK_mul (S := S) (A := A) (T := T) 0
  have h2 : ∑ s, wK S A T s * wK S A T (0 - s) ≤ Zw S A T := by
    unfold Zw
    refine sum_le_sum fun s _ => ?_
    rw [zero_sub, wK_neg]
    have := wK_le_one (S := S) hT hA s
    have := wK_pos S A T s
    nlinarith
  rw [le_div_iff₀ hZ]
  nlinarith

end kernel

/-! ## Sums over `ZMod M` of functions of `|t|` -/

theorem card_absZ_fiber_le (k : ℕ) : #{t : ZMod M | absZ t = k} ≤ 2 := by
  classical
  have : ({t : ZMod M | absZ t = k} : Finset (ZMod M)) ⊆ {((k : ℤ) : ZMod M), -((k : ℤ) : ZMod M)} := by
    intro t ht
    have ht : t.valMinAbs.natAbs = k := (Finset.mem_filter.mp ht).2
    simp only [mem_insert, mem_singleton]
    rcases Int.natAbs_eq t.valMinAbs with h | h
    · left; rw [← ZMod.coe_valMinAbs t, h, ht]
    · right; rw [← ZMod.coe_valMinAbs t, h, ht]; push_cast; ring
  exact (card_le_card this).trans (card_insert_le _ _ |>.trans (by simp))

theorem sum_absZ_le (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) :
    ∑ t : ZMod M, g (absZ t) ≤ 2 * ∑ k ∈ range (M / 2 + 1), g k := by
  classical
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := range (M / 2 + 1)) (g := absZ)
    (fun t _ => mem_range.mpr (Nat.lt_succ_of_le (absZ_le_half t)))]
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [sum_congr rfl (fun t ht => by rw [(mem_filter.mp ht).2]), sum_const, nsmul_eq_mul]
  have := card_absZ_fiber_le (M := M) k
  have h2 : ((#{t : ZMod M | absZ t = k} : ℕ) : ℝ) ≤ 2 := by exact_mod_cast this
  exact mul_le_mul_of_nonneg_right h2 (hg k)

theorem geom_exp_le {c : ℝ} (hc : 0 < c) (K : ℕ) :
    ∑ k ∈ range K, exp (-c * k) ≤ 1 + 1 / c := by
  set r := exp (-c) with hr
  have hr0 : 0 < r := exp_pos _
  have hr1 : r ≤ 1 / (1 + c) := by
    rw [hr, exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [add_one_le_exp c])
  have hr1' : r < 1 := by
    have : 1 / (1 + c) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hk : ∀ k : ℕ, exp (-c * k) = r ^ k := fun k => by
    rw [hr, ← exp_natCast_mul]; ring_nf
  simp_rw [hk]
  rw [geom_sum_eq hr1'.ne]
  have h1 : (r ^ K - 1) / (r - 1) ≤ 1 / (1 - r) := by
    rw [show (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) by
      rw [← neg_sub 1 (r ^ K), ← neg_sub 1 r, neg_div_neg_eq]]
    exact div_le_div_of_nonneg_right (by linarith [pow_pos hr0 K]) (by linarith)
  refine h1.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have : 1 - 1 / (1 + c) = c / (1 + c) := by field_simp; ring
  have h3 : c / (1 + c) ≤ 1 - r := by linarith
  calc (1 : ℝ) = (1 + 1 / c) * (c / (1 + c)) := by field_simp; ring
    _ ≤ (1 + 1 / c) * (1 - r) := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- `∑_t e^{-c|t|} ≤ 2 + 2/c`. -/
theorem sum_exp_absZ_le {c : ℝ} (hc : 0 < c) :
    ∑ t : ZMod M, exp (-c * absZ t) ≤ 2 + 2 / c := by
  refine (sum_absZ_le (fun k => exp (-c * k)) (fun k => (exp_pos _).le)).trans ?_
  have := geom_exp_le hc (M / 2 + 1)
  have h2 : 2 * (1 / c) = 2 / c := by ring
  linarith

/-- `∑_t |t| e^{-c|t|} ≤ (2/c)(2 + 4/c)`. -/
theorem sum_absZ_mul_exp_le {c : ℝ} (hc : 0 < c) :
    ∑ t : ZMod M, (absZ t : ℝ) * exp (-c * absZ t) ≤ 2 / c * (2 + 4 / c) := by
  have h1 : ∀ t : ZMod M, (absZ t : ℝ) * exp (-c * absZ t) ≤ 2 / c * exp (-(c / 2) * absZ t) := by
    intro t
    have hx : (0 : ℝ) ≤ absZ t := Nat.cast_nonneg _
    have h := add_one_le_exp (c / 2 * absZ t)
    have h2 : exp (-c * absZ t) = exp (-(c / 2) * absZ t) * exp (-(c / 2) * absZ t) := by
      rw [← exp_add]; ring_nf
    have h3 : exp (c / 2 * absZ t) * exp (-(c / 2) * absZ t) = 1 := by
      rw [← exp_add]; ring_nf; exact exp_zero
    have h4 : (absZ t : ℝ) ≤ 2 / c * exp (c / 2 * absZ t) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]; nlinarith
    calc (absZ t : ℝ) * exp (-c * absZ t)
        ≤ 2 / c * exp (c / 2 * absZ t) * exp (-c * absZ t) :=
          mul_le_mul_of_nonneg_right h4 (exp_pos _).le
      _ = 2 / c * exp (-(c / 2) * absZ t) := by
          rw [h2, mul_assoc, ← mul_assoc (exp _), h3, one_mul]
  refine (sum_le_sum fun t _ => h1 t).trans ?_
  rw [← mul_sum]
  have := sum_exp_absZ_le (M := M) (half_pos hc)
  rw [show 2 / (c / 2) = 4 / c by field_simp; ring] at this
  exact mul_le_mul_of_nonneg_left this (by positivity)

section kernel2

variable {S : Finset (ZMod M)} {A T : ℝ}

/-- Pair bound: if `F(s + u) ≤ G(s) H(u) + H(s) G(u)` then `∑ β F ≤ 2 (∑ w G)(∑ w H)/(∑ w)²`. -/
theorem sum_betaK_le_pair (F G H : ZMod M → ℝ) (hG : ∀ s, 0 ≤ G s) (hH : ∀ s, 0 ≤ H s)
    (hF : ∀ s u, F (s + u) ≤ G s * H u + H s * G u) :
    ∑ t, betaK S A T t * F t ≤
      2 * (∑ s, wK S A T s * G s) * (∑ u, wK S A T u * H u) / Zw S A T ^ 2 := by
  rw [sum_betaK_mul]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  calc ∑ s, ∑ u, wK S A T s * wK S A T u * F (s + u)
      ≤ ∑ s, ∑ u, (wK S A T s * G s * (wK S A T u * H u) + wK S A T u * G u * (wK S A T s * H s)) :=
        sum_le_sum fun s _ => sum_le_sum fun u _ => by
          have := mul_le_mul_of_nonneg_left (hF s u)
            (mul_pos (wK_pos S A T s) (wK_pos S A T u)).le
          nlinarith
    _ = 2 * (∑ s, wK S A T s * G s) * (∑ u, wK S A T u * H u) := by
        simp_rw [sum_add_distrib]
        rw [sum_comm (f := fun s u => wK S A T u * G u * (wK S A T s * H s))]
        simp_rw [← mul_sum, ← sum_mul]; ring

/-- `w(t) e^{|t|/T'} ≤ e^{-|t|/(2T)}` for `T' ≥ 2T`. -/
theorem wK_mul_exp_le (hT : 0 < T) (hA : 0 ≤ A) {T' : ℝ} (hT' : 2 * T ≤ T') (t : ZMod M) :
    wK S A T t * exp ((absZ t : ℝ) / T') ≤ exp (-(1 / (2 * T)) * absZ t) := by
  refine (mul_le_mul_of_nonneg_right (wK_le_exp hA t) (exp_pos _).le).trans ?_
  rw [← exp_add]; apply exp_le_exp.mpr
  have hx : (0 : ℝ) ≤ absZ t := Nat.cast_nonneg _
  have h1 : (absZ t : ℝ) / T' ≤ absZ t / (2 * T) := div_le_div_of_nonneg_left hx (by positivity) hT'
  have h2 : -(absZ t : ℝ) / T + absZ t / (2 * T) = -(1 / (2 * T)) * absZ t := by field_simp; ring
  linarith

/-- **Lemma K (K0)** (Dirichlet box principle): `∑ w ≥ T n^{-|S|} e^{-1 - A |S| π²/n²}`. -/
theorem Zw_ge (hT1 : 1 ≤ T) (hTM : 2 * T ≤ M) (hA : 0 ≤ A) (n : ℕ) (hn : 0 < n) :
    T / (n : ℝ) ^ S.card * exp (-1 - A * S.card * π ^ 2 / (n : ℝ) ^ 2) ≤ Zw S A T := by
  classical
  set N := ⌊T⌋₊ with hN
  have hNT : (N : ℝ) ≤ T := Nat.floor_le (by linarith)
  have hTN : T ≤ N + 1 := (Nat.lt_floor_add_one T).le
  have hNM : N < M := by
    have : (N : ℝ) < M := by linarith
    exact_mod_cast this
  have hM0 : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  haveI : NeZero n := ⟨hn.ne'⟩
  -- boxes
  let box : ℕ → (S → Fin n) := fun t θ =>
    ⟨n * ((θ : ZMod M) * (t : ZMod M)).val / M, by
      rw [Nat.div_lt_iff_lt_mul hM0]
      exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hn⟩
  have hcard : ((univ : Finset (S → Fin n)).card : ℝ) = (n : ℝ) ^ S.card := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]; push_cast; ring
  have hnd : (0 : ℝ) < (n : ℝ) ^ S.card := by positivity
  obtain ⟨y, -, hy⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to (s := range (N + 1))
    (t := (univ : Finset (S → Fin n))) (f := box) (fun _ _ => mem_univ _) univ_nonempty
    (b := ((N : ℝ) + 1) / (n : ℝ) ^ S.card) (by
      rw [nsmul_eq_mul, hcard, card_range]; push_cast; field_simp; rfl)
  set F := (range (N + 1)).filter (fun x => box x = y) with hF
  have hFne : F.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < ((N : ℝ) + 1) / (n : ℝ) ^ S.card := by positivity
    exact_mod_cast this.trans_le hy
  obtain ⟨t₀, ht₀⟩ := hFne
  have ht₀' := mem_filter.mp ht₀
  -- the shifted fibre
  let G := F.image (fun t : ℕ => ((t : ℤ) - t₀ : ℤ))
  have hinj : Set.InjOn (fun t : ℕ => ((t : ℤ) - t₀ : ℤ)) F := by
    intro a _ b _ h; simp only at h; omega
  have hGcard : G.card = F.card := card_image_of_injOn hinj
  let G' := G.image (fun z : ℤ => (z : ZMod M))
  have hinj' : Set.InjOn (fun z : ℤ => (z : ZMod M)) G := by
    intro a ha b hb h
    simp only [G, coe_image, Set.mem_image, mem_coe] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    have ha'' := (mem_filter.mp ha').1; have hb'' := (mem_filter.mp hb').1
    rw [mem_range] at ha'' hb''
    simp only at h
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
    obtain ⟨m, hm⟩ := h
    have : m = 0 := by
      by_contra hm0
      have : (M : ℤ) ≤ |(M : ℤ) * m| := by
        rw [abs_mul, abs_of_pos (by exact_mod_cast hM0 : (0 : ℤ) < M)]
        exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hm0)
      rw [← hm] at this
      have : |((b' : ℤ) - t₀) - ((a' : ℤ) - t₀)| < M := by rw [abs_lt]; constructor <;> omega
      omega
    rw [this, mul_zero] at hm; omega
  have hG'card : G'.card = F.card := by rw [card_image_of_injOn hinj', hGcard]
  -- each element of `G'` has a large weight
  have hlow : ∀ x ∈ G', exp (-1 - A * S.card * π ^ 2 / (n : ℝ) ^ 2) ≤ wK S A T x := by
    intro x hx
    simp only [G', G, mem_image] at hx
    obtain ⟨z, ⟨t, ht, rfl⟩, rfl⟩ := hx
    have ht' := mem_filter.mp ht
    have htN := mem_range.mp ht'.1; have ht₀N := mem_range.mp ht₀'.1
    unfold wK
    apply exp_le_exp.mpr
    have habs : (absZ (((t : ℤ) - t₀ : ℤ) : ZMod M) : ℝ) ≤ T := by
      have := absZ_le_of_cast (((t : ℤ) - t₀ : ℤ) : ZMod M) ((t : ℤ) - t₀) rfl
      have h2 : ((t : ℤ) - t₀).natAbs ≤ N := by omega
      have : (absZ (((t : ℤ) - t₀ : ℤ) : ZMod M) : ℝ) ≤ N := by exact_mod_cast this.trans h2
      linarith
    have hθ : ∀ θ ∈ S, ssq (θ * (((t : ℤ) - t₀ : ℤ) : ZMod M)) ≤ π ^ 2 / (n : ℝ) ^ 2 := by
      intro θ hθ
      refine (ssq_le_sq _).trans ?_
      have hbox := congrFun (ht'.2.trans ht₀'.2.symm) ⟨θ, hθ⟩
      simp only [box, Fin.mk.injEq] at hbox
      set a := (θ * (t : ZMod M)).val with ha
      set b := (θ * (t₀ : ZMod M)).val with hb
      set q := n * a / M with hq
      have e1 := Nat.div_add_mod (n * a) M
      have e2 := Nat.div_add_mod (n * b) M
      have m1 := Nat.mod_lt (n * a) hM0
      have m2 := Nat.mod_lt (n * b) hM0
      rw [← hq] at e1; rw [← hbox] at e2
      have h1 : n * a < n * b + M ∧ n * b < n * a + M := by
        clear_value q a b
        generalize n * a = P at e1 m1; generalize n * b = Q at e2 m2
        generalize M * q = R at e1 e2
        generalize P % M = u at e1 m1; generalize Q % M = v at e2 m2
        omega
      have hlt : (n : ℝ) * |(a : ℝ) - b| ≤ M := by
        have c1 : (n : ℝ) * a < n * b + M := by exact_mod_cast h1.1
        have c2 : (n : ℝ) * b < n * a + M := by exact_mod_cast h1.2
        rcases abs_cases ((a : ℝ) - b) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith
      have hrep : (((a : ℤ) - b : ℤ) : ZMod M) = θ * (((t : ℤ) - t₀ : ℤ) : ZMod M) := by
        push_cast; rw [ha, hb, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
      have habs2 := absZ_le_of_cast _ _ hrep
      have hnrm : nrm (θ * (((t : ℤ) - t₀ : ℤ) : ZMod M)) ≤ 1 / n := by
        unfold nrm
        have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
        have hnr : (0 : ℝ) < n := by exact_mod_cast hn
        rw [div_le_div_iff₀ hMr hnr]
        have h1 : (absZ (θ * (((t : ℤ) - t₀ : ℤ) : ZMod M)) : ℝ) ≤ |(a : ℝ) - b| := by
          have := (Nat.cast_le (α := ℝ)).mpr habs2
          rw [Nat.cast_natAbs] at this; push_cast at this ⊢; exact this
        nlinarith
      have hπ : π * nrm (θ * (((t : ℤ) - t₀ : ℤ) : ZMod M)) ≤ π / n := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hnrm pi_pos.le
      have h0 : 0 ≤ π * nrm (θ * (((t : ℤ) - t₀ : ℤ) : ZMod M)) :=
        mul_nonneg pi_pos.le (nrm_nonneg _)
      calc (π * nrm (θ * (((t : ℤ) - t₀ : ℤ) : ZMod M))) ^ 2 ≤ (π / n) ^ 2 :=
            pow_le_pow_left₀ h0 hπ 2
        _ = π ^ 2 / (n : ℝ) ^ 2 := by rw [div_pow]
    have hsum : ∑ θ ∈ S, ssq (θ * (((t : ℤ) - t₀ : ℤ) : ZMod M)) ≤ S.card * (π ^ 2 / (n : ℝ) ^ 2) := by
      rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hθ
    have h1 : (absZ (((t : ℤ) - t₀ : ℤ) : ZMod M) : ℝ) / T ≤ 1 := by
      rw [div_le_one (by linarith)]; exact habs
    have h2 := mul_le_mul_of_nonneg_left hsum hA
    rw [neg_div]
    have : A * S.card * π ^ 2 / (n : ℝ) ^ 2 = A * (S.card * (π ^ 2 / (n : ℝ) ^ 2)) := by ring
    linarith
  -- conclude
  calc T / (n : ℝ) ^ S.card * exp (-1 - A * S.card * π ^ 2 / (n : ℝ) ^ 2)
      ≤ ((N : ℝ) + 1) / (n : ℝ) ^ S.card * exp (-1 - A * S.card * π ^ 2 / (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hTN hnd.le) (exp_pos _).le
    _ ≤ (G'.card : ℝ) * exp (-1 - A * S.card * π ^ 2 / (n : ℝ) ^ 2) := by
        rw [hG'card]; exact mul_le_mul_of_nonneg_right hy (exp_pos _).le
    _ = ∑ x ∈ G', exp (-1 - A * S.card * π ^ 2 / (n : ℝ) ^ 2) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ G', wK S A T x := sum_le_sum hlow
    _ ≤ Zw S A T := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun x _ _ => (wK_pos S A T x).le)

end kernel2

/-! ## Concentration, moments and tails -/

/-- `sin²(π(x+y)) ≤ 2 sin²(πx) + 2 sin²(πy)`. -/
theorem ssq_add_le (x y : ZMod M) : ssq (x + y) ≤ 2 * ssq x + 2 * ssq y := by
  rw [ssq_eq_of_cast (x + y) (x.valMinAbs + y.valMinAbs) (by push_cast; simp [ZMod.coe_valMinAbs])]
  unfold ssq
  push_cast
  rw [show π * ((x.valMinAbs : ℝ) + y.valMinAbs) / M = π * x.valMinAbs / M + π * y.valMinAbs / M by
    ring, sin_add]
  set a := π * (x.valMinAbs : ℝ) / M
  set b := π * (y.valMinAbs : ℝ) / M
  have hca := abs_cos_le_one a
  have hcb := abs_cos_le_one b
  have h1 : |sin a * cos b + cos a * sin b| ≤ |sin a| + |sin b| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := abs_nonneg (sin a); have := abs_nonneg (sin b)
    nlinarith [abs_nonneg (cos a), abs_nonneg (cos b)]
  have h2 : (sin a * cos b + cos a * sin b) ^ 2 ≤ (|sin a| + |sin b|) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  nlinarith [sq_abs (sin a), sq_abs (sin b), sq_nonneg (|sin a| - |sin b|)]

/-- The complement of the Bohr set of `S'` with radius `ρ`. -/
noncomputable def badSet (S' : Finset (ZMod M)) (ρ : ℝ) : Finset (ZMod M) := by
  classical exact univ.filter fun t => ∃ θ ∈ S', ρ < nrm (θ * t)

theorem mem_badSet {S' : Finset (ZMod M)} {ρ : ℝ} {t : ZMod M} :
    t ∈ badSet S' ρ ↔ ∃ θ ∈ S', ρ < nrm (θ * t) := by
  classical
  unfold badSet; simp

theorem mem_badSet_add {S' : Finset (ZMod M)} {ρ : ℝ} {s u : ZMod M} (h : s + u ∈ badSet S' ρ) :
    s ∈ badSet S' (ρ / 2) ∨ u ∈ badSet S' (ρ / 2) := by
  obtain ⟨θ, hθ, hlt⟩ := mem_badSet.mp h
  have := nrm_add_le (θ * s) (θ * u)
  rw [← mul_add] at this
  by_cases hs : ρ / 2 < nrm (θ * s)
  · exact Or.inl (mem_badSet.mpr ⟨θ, hθ, hs⟩)
  · exact Or.inr (mem_badSet.mpr ⟨θ, hθ, by linarith⟩)

section kernel3

variable {S : Finset (ZMod M)} {A T : ℝ}

theorem wK_bad (hA : 0 ≤ A) {S' : Finset (ZMod M)} (hS' : S' ⊆ S) {ρ : ℝ} (hρ : 0 ≤ ρ) {t : ZMod M}
    (ht : t ∈ badSet S' ρ) : wK S A T t ≤ exp (-(absZ t : ℝ) / T - 4 * A * ρ ^ 2) := by
  obtain ⟨θ, hθ, hlt⟩ := mem_badSet.mp ht
  unfold wK
  apply exp_le_exp.mpr
  have h1 : 4 * ρ ^ 2 ≤ ssq (θ * t) := by
    refine le_trans ?_ (four_nrm_sq_le_ssq _)
    have : ρ ^ 2 ≤ nrm (θ * t) ^ 2 := pow_le_pow_left₀ hρ hlt.le 2
    linarith
  have h2 : ssq (θ * t) ≤ ∑ θ' ∈ S, ssq (θ' * t) :=
    single_le_sum (f := fun θ' => ssq (θ' * t)) (fun _ _ => ssq_nonneg _) (hS' hθ)
  have := mul_le_mul_of_nonneg_left (h1.trans h2) hA
  linarith

/-- **Lemma K (d)**: the mass of `β e^{|t|/T'}` off the Bohr set of `S' ⊆ S` with radius `ρ`. -/
theorem sum_bad_betaK_le (hT : 0 < T) (hA : 0 ≤ A) {S' : Finset (ZMod M)} (hS' : S' ⊆ S) {ρ : ℝ}
    (hρ : 0 ≤ ρ) {T' : ℝ} (hT' : 2 * T ≤ T') :
    ∑ t ∈ badSet S' ρ, betaK S A T t * exp ((absZ t : ℝ) / T') ≤
      2 * exp (-A * ρ ^ 2) * (2 + 4 * T) ^ 2 / Zw S A T ^ 2 := by
  classical
  set G : ZMod M → ℝ := fun s => (if s ∈ badSet S' (ρ / 2) then 1 else 0) * exp ((absZ s : ℝ) / T')
  set H : ZMod M → ℝ := fun s => exp ((absZ s : ℝ) / T')
  set F : ZMod M → ℝ := fun t => if t ∈ badSet S' ρ then exp ((absZ t : ℝ) / T') else 0
  have hsum : ∑ t ∈ badSet S' ρ, betaK S A T t * exp ((absZ t : ℝ) / T') = ∑ t, betaK S A T t * F t := by
    rw [← sum_filter_add_sum_filter_not univ (fun t => t ∈ badSet S' ρ)]
    have h0 : ∑ t ∈ univ.filter (fun t => t ∉ badSet S' ρ), betaK S A T t * F t = 0 :=
      sum_eq_zero fun t ht => by simp [F, (mem_filter.mp ht).2]
    rw [h0, add_zero, filter_mem_eq_inter, univ_inter]
    exact sum_congr rfl fun t ht => by simp [F, ht]
  have hexp : ∀ s u : ZMod M, exp ((absZ (s + u) : ℝ) / T') ≤ H s * H u := by
    intro s u
    simp only [H]; rw [← exp_add]; apply exp_le_exp.mpr
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast absZ_add_le s u) (by linarith)
  have hF : ∀ s u, F (s + u) ≤ G s * H u + H s * G u := by
    intro s u
    have hG0 : 0 ≤ G s * H u + H s * G u := by simp only [G, H]; split_ifs <;> positivity
    by_cases h : s + u ∈ badSet S' ρ
    · simp only [F, if_pos h]
      rcases mem_badSet_add h with hs | hu
      · have : G s = H s := by simp [G, H, hs]
        rw [this]
        have : 0 ≤ H s * G u := by simp only [G, H]; split_ifs <;> positivity
        linarith [hexp s u]
      · have : G u = H u := by simp [G, H, hu]
        rw [this]
        have : 0 ≤ G s * H u := by simp only [G, H]; split_ifs <;> positivity
        linarith [hexp s u]
    · simp only [F, if_neg h]; exact hG0
  have hpair := sum_betaK_le_pair (S := S) (A := A) (T := T) F G H
    (fun s => by simp only [G]; split_ifs <;> positivity) (fun s => by positivity) hF
  have hc : 0 < 1 / (2 * T) := by positivity
  have hgeo := sum_exp_absZ_le (M := M) hc
  rw [show 2 + 2 / (1 / (2 * T)) = 2 + 4 * T by field_simp; ring] at hgeo
  have hwG : ∑ s, wK S A T s * G s ≤ exp (-A * ρ ^ 2) * (2 + 4 * T) := by
    have hpt : ∀ s, wK S A T s * G s ≤ exp (-A * ρ ^ 2) * exp (-(1 / (2 * T)) * absZ s) := by
      intro s
      simp only [G]
      split_ifs with hs
      · rw [one_mul]
        have h1 := wK_bad (T := T) hA hS' (by linarith : 0 ≤ ρ / 2) hs
        have h2 := mul_le_mul_of_nonneg_right h1 (exp_pos ((absZ s : ℝ) / T')).le
        refine h2.trans ?_
        rw [← exp_add, ← exp_add]; apply exp_le_exp.mpr
        have hx : (0 : ℝ) ≤ absZ s := Nat.cast_nonneg _
        have : (absZ s : ℝ) / T' ≤ absZ s / (2 * T) := div_le_div_of_nonneg_left hx (by positivity) hT'
        have : -(absZ s : ℝ) / T + absZ s / (2 * T) = -(1 / (2 * T)) * absZ s := by field_simp; ring
        have : 4 * A * (ρ / 2) ^ 2 = A * ρ ^ 2 := by ring
        linarith
      · rw [zero_mul, mul_zero]; positivity
    calc ∑ s, wK S A T s * G s ≤ ∑ s, exp (-A * ρ ^ 2) * exp (-(1 / (2 * T)) * absZ s) :=
          sum_le_sum fun s _ => hpt s
      _ = exp (-A * ρ ^ 2) * ∑ s : ZMod M, exp (-(1 / (2 * T)) * absZ s) := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hgeo (exp_pos _).le
  have hwH : ∑ u, wK S A T u * H u ≤ 2 + 4 * T :=
    (sum_le_sum fun u _ => wK_mul_exp_le hT hA hT' u).trans hgeo
  have hZ := Zw_pos S A T
  rw [hsum]
  refine hpair.trans ?_
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have h0 : 0 ≤ ∑ s, wK S A T s * G s :=
    sum_nonneg fun s _ => mul_nonneg (wK_pos S A T s).le (by simp only [G]; split_ifs <;> positivity)
  have h0' : 0 ≤ ∑ u, wK S A T u * H u :=
    sum_nonneg fun u _ => mul_nonneg (wK_pos S A T u).le (exp_pos _).le
  calc 2 * (∑ s, wK S A T s * G s) * (∑ u, wK S A T u * H u)
      ≤ 2 * (exp (-A * ρ ^ 2) * (2 + 4 * T)) * (2 + 4 * T) := by gcongr
    _ = _ := by ring

/-- **Lemma K (d)** without the weight. -/
theorem sum_bad_betaK_le' (hT : 0 < T) (hA : 0 ≤ A) {S' : Finset (ZMod M)} (hS' : S' ⊆ S) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    ∑ t ∈ badSet S' ρ, betaK S A T t ≤ 2 * exp (-A * ρ ^ 2) * (2 + 4 * T) ^ 2 / Zw S A T ^ 2 := by
  refine le_trans (sum_le_sum fun t _ => ?_) (sum_bad_betaK_le hT hA hS' hρ (le_refl (2 * T)))
  have := betaK_pos S A T t
  have : 1 ≤ exp ((absZ t : ℝ) / (2 * T)) := one_le_exp (by positivity)
  nlinarith

/-- **Lemma K (d)**, Fourier form: `1 - β̂(θ) ≤ 2 (π ρ + β(off the Bohr set))` for `θ ∈ S'`. -/
theorem one_sub_hatK_le {S' : Finset (ZMod M)} {ρ : ℝ} (hρ : 0 ≤ ρ) {θ : ZMod M} (hθ : θ ∈ S') :
    1 - hatK S A T θ ≤ 2 * (π * ρ + ∑ t ∈ badSet S' ρ, betaK S A T t) := by
  classical
  rw [one_sub_hatK]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h : ∀ t, ssq (t * θ) ≤ π * ρ + (if t ∈ badSet S' ρ then 1 else 0) := by
    intro t
    by_cases ht : t ∈ badSet S' ρ
    · rw [if_pos ht]
      have h1 := ssq_le_one (t * θ)
      nlinarith [pi_pos]
    · rw [if_neg ht, add_zero, mul_comm]
      have : nrm (θ * t) ≤ ρ := by
        by_contra hc; exact ht (mem_badSet.mpr ⟨θ, hθ, lt_of_not_ge hc⟩)
      exact (ssq_le_pi_nrm _).trans (mul_le_mul_of_nonneg_left this pi_pos.le)
  calc ∑ t, betaK S A T t * ssq (t * θ)
      ≤ ∑ t, betaK S A T t * (π * ρ + (if t ∈ badSet S' ρ then 1 else 0)) :=
        sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h t) (betaK_pos S A T t).le
    _ = π * ρ + ∑ t ∈ badSet S' ρ, betaK S A T t := by
        simp_rw [mul_add, sum_add_distrib, ← sum_mul, sum_betaK, one_mul, mul_ite, mul_one, mul_zero,
          ← sum_filter, filter_mem_eq_inter, univ_inter]

/-- **Lemma K (e)**: first moment `∑ β(t)|t| ≤ 4T(2 + 4T)/∑ w`. -/
theorem sum_betaK_absZ_le (hT : 0 < T) (hA : 0 ≤ A) :
    ∑ t, betaK S A T t * (absZ t : ℝ) ≤ 4 * T * (2 + 4 * T) / Zw S A T := by
  have hpair := sum_betaK_le_pair (S := S) (A := A) (T := T) (fun t => (absZ t : ℝ))
    (fun t => (absZ t : ℝ)) (fun _ => 1) (fun _ => Nat.cast_nonneg _) (fun _ => zero_le_one)
    (fun s u => by simp only [mul_one, one_mul]; exact_mod_cast absZ_add_le s u)
  have hZ := Zw_pos S A T
  have h1 : ∑ s, wK S A T s * (absZ s : ℝ) ≤ 2 * T * (2 + 4 * T) := by
    have hc : 0 < 1 / T := by positivity
    have := sum_absZ_mul_exp_le (M := M) hc
    rw [show 2 / (1 / T) * (2 + 4 / (1 / T)) = 2 * T * (2 + 4 * T) by field_simp] at this
    refine le_trans (sum_le_sum fun s _ => ?_) this
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ((wK_le_exp hA s).trans (le_of_eq ?_)) (Nat.cast_nonneg _)
    congr 1; ring
  simp only [mul_one] at hpair
  refine hpair.trans ?_
  rw [← Zw, sq, div_le_div_iff₀ (by positivity) hZ]
  have : 0 ≤ ∑ s, wK S A T s * (absZ s : ℝ) := sum_nonneg fun s _ => by
    have := wK_pos S A T s; positivity
  nlinarith

/-- **Lemma K (e)** for Step 3: `∑ β(t)(e^{|t|/T'} - 1) ≤ 2 · 4T(2+8T)(2+4T)/(T' (∑ w)²)`. -/
theorem sum_betaK_exp_sub_one_le (hT : 0 < T) (hA : 0 ≤ A) {T' : ℝ} (hT' : 2 * T ≤ T') :
    ∑ t, betaK S A T t * (exp ((absZ t : ℝ) / T') - 1) ≤
      2 * (4 * T * (2 + 8 * T) / T') * (2 + 4 * T) / Zw S A T ^ 2 := by
  have hT'0 : 0 < T' := by linarith
  set G : ZMod M → ℝ := fun s => (absZ s : ℝ) / T' * exp ((absZ s : ℝ) / T')
  set H : ZMod M → ℝ := fun s => exp ((absZ s : ℝ) / T')
  have hF : ∀ s u, exp ((absZ (s + u) : ℝ) / T') - 1 ≤ G s * H u + H s * G u := by
    intro s u
    set a := (absZ s : ℝ) / T'; set b := (absZ u : ℝ) / T'
    have ha : 0 ≤ a := by positivity
    have hb : 0 ≤ b := by positivity
    have h1 : exp ((absZ (s + u) : ℝ) / T') ≤ exp (a + b) := by
      apply exp_le_exp.mpr; rw [← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast absZ_add_le s u) hT'0.le
    have h2 : exp (a + b) - 1 ≤ (a + b) * exp (a + b) := by
      have := add_one_le_exp (-(a + b))
      have h3 : exp (-(a + b)) * exp (a + b) = 1 := by rw [← exp_add]; simp
      nlinarith [exp_pos (a + b)]
    have : (a + b) * exp (a + b) = G s * H u + H s * G u := by
      simp only [G, H]; rw [exp_add]; ring
    linarith
  have hpair := sum_betaK_le_pair (S := S) (A := A) (T := T)
    (fun t => exp ((absZ t : ℝ) / T') - 1) G H (fun s => by positivity) (fun s => by positivity) hF
  have hc : 0 < 1 / (2 * T) := by positivity
  have hgeo := sum_exp_absZ_le (M := M) hc
  rw [show 2 + 2 / (1 / (2 * T)) = 2 + 4 * T by field_simp; ring] at hgeo
  have hmom := sum_absZ_mul_exp_le (M := M) hc
  rw [show 2 / (1 / (2 * T)) * (2 + 4 / (1 / (2 * T))) = 4 * T * (2 + 8 * T) by field_simp; ring]
    at hmom
  have hwG : ∑ s, wK S A T s * G s ≤ 4 * T * (2 + 8 * T) / T' := by
    have hpt : ∀ s, wK S A T s * G s ≤ 1 / T' * ((absZ s : ℝ) * exp (-(1 / (2 * T)) * absZ s)) := by
      intro s
      simp only [G]
      have := wK_mul_exp_le hT hA hT' (S := S) s
      have hx : (0 : ℝ) ≤ absZ s := Nat.cast_nonneg _
      rw [show wK S A T s * ((absZ s : ℝ) / T' * exp ((absZ s : ℝ) / T')) =
        1 / T' * ((absZ s : ℝ) * (wK S A T s * exp ((absZ s : ℝ) / T'))) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this hx) (by positivity)
    calc ∑ s, wK S A T s * G s ≤ ∑ s, 1 / T' * ((absZ s : ℝ) * exp (-(1 / (2 * T)) * absZ s)) :=
          sum_le_sum fun s _ => hpt s
      _ = 1 / T' * ∑ s : ZMod M, (absZ s : ℝ) * exp (-(1 / (2 * T)) * absZ s) := (mul_sum _ _ _).symm
      _ ≤ 1 / T' * (4 * T * (2 + 8 * T)) := mul_le_mul_of_nonneg_left hmom (by positivity)
      _ = _ := by ring
  have hwH : ∑ u, wK S A T u * H u ≤ 2 + 4 * T :=
    (sum_le_sum fun u _ => wK_mul_exp_le hT hA hT' u).trans hgeo
  refine hpair.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
  have h0 : 0 ≤ ∑ s, wK S A T s * G s := sum_nonneg fun s _ =>
    mul_nonneg (wK_pos S A T s).le (mul_nonneg (by positivity) (exp_pos _).le)
  have h0' : 0 ≤ ∑ u, wK S A T u * H u :=
    sum_nonneg fun u _ => mul_nonneg (wK_pos S A T u).le (exp_pos _).le
  gcongr

/-- **Lemma K (e)**, tail: `∑_{|t| > V} β(t) ≤ 2 e^{-V/(4T)} (2 + 4T)/∑ w`. -/
theorem sum_tail_betaK_le (hT : 0 < T) (hA : 0 ≤ A) (V : ℝ) :
    ∑ t ∈ univ.filter (fun t : ZMod M => V < absZ t), betaK S A T t ≤
      2 * exp (-V / (4 * T)) * (2 + 4 * T) / Zw S A T := by
  classical
  set G : ZMod M → ℝ := fun s => if V / 2 < (absZ s : ℝ) then 1 else 0
  have hF : ∀ s u, (if V < (absZ (s + u) : ℝ) then (1 : ℝ) else 0) ≤ G s * 1 + 1 * G u := by
    intro s u
    simp only [G, mul_one, one_mul]
    have := absZ_add_le s u
    have h' : (absZ (s + u) : ℝ) ≤ absZ s + absZ u := by exact_mod_cast this
    split_ifs <;> (try simp only [not_lt] at *) <;> linarith
  have hpair := sum_betaK_le_pair (S := S) (A := A) (T := T)
    (fun t => if V < (absZ t : ℝ) then (1 : ℝ) else 0) G (fun _ => 1)
    (fun s => by simp only [G]; split_ifs <;> norm_num) (fun _ => zero_le_one) hF
  have hlhs : ∑ t ∈ univ.filter (fun t : ZMod M => V < absZ t), betaK S A T t =
      ∑ t, betaK S A T t * (if V < (absZ t : ℝ) then (1 : ℝ) else 0) := by
    rw [sum_filter]; exact sum_congr rfl fun t _ => by split_ifs <;> simp
  have hc : 0 < 1 / (2 * T) := by positivity
  have hgeo := sum_exp_absZ_le (M := M) hc
  rw [show 2 + 2 / (1 / (2 * T)) = 2 + 4 * T by field_simp; ring] at hgeo
  have hwG : ∑ s, wK S A T s * G s ≤ exp (-V / (4 * T)) * (2 + 4 * T) := by
    have hpt : ∀ s, wK S A T s * G s ≤ exp (-V / (4 * T)) * exp (-(1 / (2 * T)) * absZ s) := by
      intro s
      simp only [G]
      split_ifs with hs
      · rw [mul_one, ← exp_add]
        refine (wK_le_exp hA s).trans (exp_le_exp.mpr ?_)
        have : -(absZ s : ℝ) / T = -(1 / (2 * T)) * absZ s - (absZ s : ℝ) / (2 * T) := by
          field_simp; ring
        rw [this]
        have : V / (4 * T) ≤ (absZ s : ℝ) / (2 * T) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        rw [neg_div]; linarith
      · rw [mul_zero]; positivity
    calc ∑ s, wK S A T s * G s ≤ ∑ s, exp (-V / (4 * T)) * exp (-(1 / (2 * T)) * absZ s) :=
          sum_le_sum fun s _ => hpt s
      _ = exp (-V / (4 * T)) * ∑ s : ZMod M, exp (-(1 / (2 * T)) * absZ s) := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hgeo (exp_pos _).le
  have hZ := Zw_pos S A T
  rw [hlhs]
  refine hpair.trans ?_
  simp only [mul_one]
  rw [← Zw, sq, div_le_div_iff₀ (by positivity) hZ]
  have : 0 ≤ ∑ s, wK S A T s * G s := sum_nonneg fun s _ => mul_nonneg (wK_pos S A T s).le
    (by simp only [G]; split_ifs <;> norm_num)
  nlinarith

/-- Lipschitz bound in the frequency:
`1 - β̂(ξ + η) ≤ 2(1 - β̂(ξ)) + 4π (|η|/M) ∑ β(t)|t|`. -/
theorem one_sub_hatK_add_le (ξ η : ZMod M) :
    1 - hatK S A T (ξ + η) ≤
      2 * (1 - hatK S A T ξ) + 4 * π * ((absZ η : ℝ) / M) * ∑ t, betaK S A T t * (absZ t : ℝ) := by
  rw [one_sub_hatK, one_sub_hatK]
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have h : ∀ t : ZMod M, ssq (t * (ξ + η)) ≤ 2 * ssq (t * ξ) + 2 * π * ((absZ η : ℝ) / M) * absZ t := by
    intro t
    rw [mul_add]
    refine (ssq_add_le _ _).trans ?_
    have h1 : ssq (t * η) ≤ π * ((absZ η : ℝ) / M) * absZ t := by
      refine (ssq_le_pi_nrm _).trans ?_
      unfold nrm
      have : (absZ (t * η) : ℝ) ≤ absZ t * absZ η := by exact_mod_cast absZ_mul_le t η
      rw [show π * ((absZ η : ℝ) / M) * absZ t = π * ((absZ t * absZ η : ℝ) / M) by ring]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right this hM.le) pi_pos.le
    linarith
  calc 2 * ∑ t, betaK S A T t * ssq (t * (ξ + η))
      ≤ 2 * ∑ t, betaK S A T t * (2 * ssq (t * ξ) + 2 * π * ((absZ η : ℝ) / M) * absZ t) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_left (h t) (betaK_pos S A T t).le) (by norm_num)
    _ = _ := by
        simp only [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun t _ => by ring

end kernel3

end RamseyGoldbach.Kernel
