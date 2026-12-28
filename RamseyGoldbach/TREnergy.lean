/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.TRCompare

@[expose] public section

/-!
# Lemma TR, Step 3: the energy increment

For `f ≥ 0` on `G = ZMod (W M')`, `s = sm β f` and `g = sm β' f` (two kernels of Lemma K):

* `inner_sm_le`: `⟨s, s⟩ ≤ ⟨s, f⟩` (Plancherel and `0 ≤ β̂ ≤ 1`);
* `sm_sm_ge`: `sm β' s ≥ (1 - Z) s` pointwise, `Z = ∑_k β'(k)(e^{ω(k)} - 1)`, with `ω` the
  log-Lipschitz weight of `β`;
* `energy_step` (†): `‖g - s‖² ≤ ‖g‖² - ‖s‖² + 2 Z ⟨s, f⟩`;
* `Zbound`: an explicit bound for `Z` when the frequencies of `β` are among those of `β'`.
-/

namespace RamseyGoldbach.TR

open Finset Real Kernel RamseyGoldbach.Fourier

variable {W M' : ℕ} [NeZero W] [NeZero M']

section energy

variable {S : Finset (ZMod M')} {A T : ℝ}

/-- Plancherel for two real functions. -/
theorem sum_mul_eq_ft (a b : ZMod (W * M') → ℝ) :
    ((W * M' : ℕ) : ℝ) * ∑ x, a x * b x =
      (∑ k, ft (fun x => (a x : ℂ)) k * (starRingEnd ℂ) (ft (fun x => (b x : ℂ)) k)).re := by
  rw [parseval]
  simp only [Complex.conj_ofReal]
  rw [show ((W * M' : ℕ) : ℂ) * ∑ x, (a x : ℂ) * (b x : ℂ) =
    (((W * M' : ℕ) : ℝ) * ∑ x, a x * b x : ℝ) by push_cast; ring]
  · rw [Complex.ofReal_re]

/-- **Step 3 (1)**: `⟨s, s⟩ ≤ ⟨s, f⟩`. -/
theorem inner_sm_le (f : ZMod (W * M') → ℝ) :
    ∑ x, sm (betaK S A T) f x * sm (betaK S A T) f x ≤ ∑ x, sm (betaK S A T) f x * f x := by
  have hN : (0 : ℝ) < ((W * M' : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  refine le_of_mul_le_mul_left ?_ hN
  rw [sum_mul_eq_ft, sum_mul_eq_ft, Complex.re_sum, Complex.re_sum]
  refine sum_le_sum fun k _ => ?_
  rw [ft_sm_betaK, map_mul, Complex.conj_ofReal]
  set z := ft (fun x => (f x : ℂ)) k
  set h := hatK S A T (proj k)
  have h0 := hatK_nonneg S A T (proj k)
  have h1 := hatK_le_one S A T (proj k)
  have e1 : (z * (h : ℂ) * ((starRingEnd ℂ) z * (h : ℂ))).re = Complex.normSq z * h ^ 2 := by
    rw [show z * (h : ℂ) * ((starRingEnd ℂ) z * (h : ℂ)) = (z * (starRingEnd ℂ) z) * ((h ^ 2 : ℝ) : ℂ) by
      push_cast; ring, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  have e2 : (z * (h : ℂ) * (starRingEnd ℂ) z).re = Complex.normSq z * h := by
    rw [show z * (h : ℂ) * (starRingEnd ℂ) z = (z * (starRingEnd ℂ) z) * (h : ℂ) by ring,
      Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [e1, e2]
  have := Complex.normSq_nonneg z
  have : h ^ 2 ≤ h := by nlinarith
  exact mul_le_mul_of_nonneg_left this (Complex.normSq_nonneg z)

end energy

section shift

variable {S S' : Finset (ZMod M')} {A A' T T' : ℝ}

/-- The log-Lipschitz defect of `β` against the kernel `β'`. -/
noncomputable def Zdef (S S' : Finset (ZMod M')) (A A' T T' : ℝ) : ℝ :=
  ∑ k, betaK S' A' T' k * (exp (omegaK S A T k) - 1)

theorem Zdef_nonneg (hT : 0 < T) (hA : 0 ≤ A) : 0 ≤ Zdef S S' A A' T T' :=
  sum_nonneg fun k _ => mul_nonneg (betaK_pos S' A' T' k).le
    (sub_nonneg.mpr (one_le_exp (omegaK_nonneg hT hA k)))

/-- **Step 3 (2)**: `sm β' s ≥ (1 - Z) s`. -/
theorem sm_sm_ge (hT : 0 < T) (hA : 0 ≤ A) {f : ZMod (W * M') → ℝ} (hf : ∀ x, 0 ≤ f x)
    (x : ZMod (W * M')) :
    (1 - Zdef S S' A A' T T') * sm (betaK S A T) f x ≤
      sm (betaK S' A' T') (sm (betaK S A T) f) x := by
  unfold Zdef
  conv_rhs => unfold sm
  have hs := sm_nonneg (β := betaK S A T) (fun t => (betaK_pos S A T t).le) hf x
  have key : ∀ k, betaK S' A' T' k * ((2 - exp (omegaK S A T k)) * sm (betaK S A T) f x) ≤
      betaK S' A' T' k * sm (betaK S A T) f (x - iota k) := by
    intro k
    refine mul_le_mul_of_nonneg_left ?_ (betaK_pos S' A' T' k).le
    have h1 := sm_shift_ge (S := S) hT hA hf x k
    have h2 : 2 - exp (omegaK S A T k) ≤ exp (-omegaK S A T k) := by
      have := add_one_le_exp (omegaK S A T k)
      have := add_one_le_exp (-omegaK S A T k)
      have h3 : exp (omegaK S A T k) * exp (-omegaK S A T k) = 1 := by
        rw [← exp_add, add_neg_cancel, exp_zero]
      nlinarith [exp_pos (omegaK S A T k), exp_pos (-omegaK S A T k)]
    exact (mul_le_mul_of_nonneg_right h2 hs).trans h1
  refine le_trans (le_of_eq ?_) (sum_le_sum fun k _ => key k)
  calc (1 - ∑ k, betaK S' A' T' k * (exp (omegaK S A T k) - 1)) * sm (betaK S A T) f x
      = ∑ k, (betaK S' A' T' k - betaK S' A' T' k * (exp (omegaK S A T k) - 1)) *
          sm (betaK S A T) f x := by rw [← sum_mul, sum_sub_distrib, sum_betaK]
    _ = _ := sum_congr rfl fun k _ => by ring

/-- **Step 3 (†)**: `‖g - s‖² ≤ ‖g‖² - ‖s‖² + 2 Z ⟨s, f⟩`. -/
theorem energy_step (hT : 0 < T) (hA : 0 ≤ A) {f : ZMod (W * M') → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x, (sm (betaK S' A' T') f x - sm (betaK S A T) f x) ^ 2 ≤
      ∑ x, sm (betaK S' A' T') f x ^ 2 - ∑ x, sm (betaK S A T) f x ^ 2 +
        2 * Zdef S S' A A' T T' * ∑ x, sm (betaK S A T) f x * f x := by
  set s := sm (betaK S A T) f
  set g := sm (betaK S' A' T') f
  have h1 := inner_sm_le (S := S) (A := A) (T := T) f
  have hsym := sum_mul_sm (S := S') (A := A') (T := T') s f
  have h2 : (1 - Zdef S S' A A' T T') * ∑ x, s x * f x ≤ ∑ x, s x * g x := by
    rw [hsym, mul_sum]
    refine sum_le_sum fun y _ => ?_
    have := sm_sm_ge (S := S) (S' := S') (A' := A') (T' := T') hT hA hf y
    nlinarith [hf y]
  have e : ∑ x, (g x - s x) ^ 2 = ∑ x, g x ^ 2 - ∑ x, s x ^ 2 - 2 * (∑ x, s x * g x - ∑ x, s x * s x) := by
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [e]
  nlinarith


/-- **Step 3 (3)**: the defect `Z` is small when the new kernel lives on the Bohr set of the old
frequencies (`S ⊆ S'`) and on a shorter scale (`2T' ≤ T`). -/
theorem Zbound (hT : 0 < T) (hA : 0 ≤ A) (hT' : 0 < T') (hA' : 0 ≤ A') (h2 : 2 * T' ≤ T)
    (hS : S ⊆ S') {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Zdef S S' A A' T T' ≤
      exp (π * A * S.card * ρ) * (2 * (4 * T' * (2 + 8 * T') / T) * (2 + 4 * T') / Zw S' A' T' ^ 2) +
      (exp (π * A * S.card * ρ) - 1) +
      exp (π * A * S.card / 2) * (2 * exp (-A' * ρ ^ 2) * (2 + 4 * T') ^ 2 / Zw S' A' T' ^ 2) := by
  classical
  set c := π * A * S.card * ρ
  set c2 := π * A * S.card / 2
  have hc : 0 ≤ c := by positivity
  have hpt : ∀ k, exp (omegaK S A T k) - 1 ≤ exp c * (exp ((absZ k : ℝ) / T) - 1) + (exp c - 1) +
      (if k ∈ badSet S ρ then exp c2 * exp ((absZ k : ℝ) / T) else 0) := by
    intro k
    have hk0 : 0 ≤ exp ((absZ k : ℝ) / T) - 1 := by
      have : 0 ≤ (absZ k : ℝ) / T := by positivity
      linarith [one_le_exp this]
    split_ifs with hk
    · have hω : omegaK S A T k ≤ (absZ k : ℝ) / T + c2 := by
        unfold omegaK
        have : ∑ θ ∈ S, nrm (θ * k) ≤ S.card * (1 / 2) := by
          have := sum_le_sum fun θ (_ : θ ∈ S) => nrm_le_half (θ * k)
          simpa [sum_const, nsmul_eq_mul] using this
        have : π * A * ∑ θ ∈ S, nrm (θ * k) ≤ π * A * (S.card * (1 / 2)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
        simp only [c2]; linarith
      have h1 : exp (omegaK S A T k) ≤ exp c2 * exp ((absZ k : ℝ) / T) := by
        rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
      have h3 : 0 ≤ exp c * (exp ((absZ k : ℝ) / T) - 1) := mul_nonneg (exp_pos _).le hk0
      have h4 : 0 ≤ exp c - 1 := by linarith [one_le_exp hc]
      linarith
    · have hgood : ∀ θ ∈ S, nrm (θ * k) ≤ ρ := by
        intro θ hθ; by_contra h; exact hk (mem_badSet.mpr ⟨θ, hθ, lt_of_not_ge h⟩)
      have hω : omegaK S A T k ≤ (absZ k : ℝ) / T + c := by
        unfold omegaK
        have : ∑ θ ∈ S, nrm (θ * k) ≤ S.card * ρ := by
          have := sum_le_sum hgood
          simpa [sum_const, nsmul_eq_mul] using this
        have : π * A * ∑ θ ∈ S, nrm (θ * k) ≤ π * A * (S.card * ρ) :=
          mul_le_mul_of_nonneg_left this (by positivity)
        simp only [c]; linarith
      have h1 : exp (omegaK S A T k) ≤ exp c * exp ((absZ k : ℝ) / T) := by
        rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
      nlinarith
  unfold Zdef
  have hβ := fun k => (betaK_pos S' A' T' k).le
  calc ∑ k, betaK S' A' T' k * (exp (omegaK S A T k) - 1)
      ≤ ∑ k, betaK S' A' T' k * (exp c * (exp ((absZ k : ℝ) / T) - 1) + (exp c - 1) +
          (if k ∈ badSet S ρ then exp c2 * exp ((absZ k : ℝ) / T) else 0)) :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hpt k) (hβ k)
    _ = exp c * ∑ k, betaK S' A' T' k * (exp ((absZ k : ℝ) / T) - 1) + (exp c - 1) * ∑ k, betaK S' A' T' k +
          exp c2 * ∑ k ∈ badSet S ρ, betaK S' A' T' k * exp ((absZ k : ℝ) / T) := by
        rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
        unfold badSet
        rw [sum_filter, ← sum_add_distrib]
        refine sum_congr rfl fun k _ => ?_
        split_ifs with h1 h2 <;> first | ring1 | (simp only [mem_filter, mem_univ, true_and] at h1; tauto)
    _ ≤ _ := by
        rw [sum_betaK, mul_one]
        have e1 := sum_betaK_exp_sub_one_le (S := S') (A := A') hT' hA' h2
        have e2 := sum_bad_betaK_le (S := S') (A := A') (T := T') hT' hA' hS hρ h2
        have := exp_pos c; have := exp_pos c2
        gcongr

end shift

end RamseyGoldbach.TR
