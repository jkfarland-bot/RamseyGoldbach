module

public import RamseyGoldbach.EnergyFormula

@[expose] public section

/-!
# The sparse weight `ν` and fact (F1)

On `ZMod N` let `ν = 1_U · N/φ(N)` (mean `1`), `𝔼 f = N⁻¹ ∑ f`, and `(f ⋆ g)(z) = N⁻¹ ∑ₓ f(x) g(z-x)`.
Fact (F1) of `NOTE_THETA3_v1_1` §2: `𝔼 (ν⋆ν - 1)² = η`, hence `𝔼|ν⋆ν - 1| ≤ √η` and
`μ{ν⋆ν > 2} ≤ η`, where `1 + η = ∏_{p ∣ N} (1 + (p-1)⁻³)` (`energyRatio_eq_prod`).
-/

namespace RamseyGoldbach.Sparse

open Finset

variable {N : ℕ} [NeZero N]

/-- The sparse weight `ν = 1_U · N/φ(N)`. -/
noncomputable def nu (N : ℕ) [NeZero N] (x : ZMod N) : ℝ :=
  open Classical in if IsUnit x then (N : ℝ) / Nat.totient N else 0

/-- Normalised convolution `(f ⋆ g)(z) = N⁻¹ ∑ₓ f(x) g(z - x)`. -/
noncomputable def nconv (f g : ZMod N → ℝ) (z : ZMod N) : ℝ := (N : ℝ)⁻¹ * ∑ x, f x * g (z - x)

/-- Mean `𝔼 f = N⁻¹ ∑ f`. -/
noncomputable def mean (f : ZMod N → ℝ) : ℝ := (N : ℝ)⁻¹ * ∑ x, f x

theorem card_units_eq_totient : #{x : ZMod N | IsUnit x} = Nat.totient N := by
  classical
  rw [← ZMod.card_units_eq_totient, ← Fintype.card_subtype]
  exact (Fintype.card_congr
    { toFun := fun u : (ZMod N)ˣ => (⟨u.1, u.isUnit⟩ : {x : ZMod N // IsUnit x})
      invFun := fun x => x.2.unit
      left_inv := fun u => by ext; rfl
      right_inv := fun x => rfl }).symm

theorem totient_pos' : (0 : ℝ) < Nat.totient N := by
  exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))

theorem mean_nu : mean (nu N) = 1 := by
  classical
  unfold mean nu
  rw [← sum_filter, sum_const, card_units_eq_totient, nsmul_eq_mul]
  have h1 : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h2 := (totient_pos' (N := N)).ne'
  field_simp

theorem nconv_nu (z : ZMod N) :
    nconv (nu N) (nu N) z = (N : ℝ) / (Nat.totient N : ℝ) ^ 2 * unitPairs (ZMod N) z := by
  classical
  unfold nconv nu unitPairs
  have : ∀ x : ZMod N, (if IsUnit x then (N : ℝ) / Nat.totient N else 0) *
      (if IsUnit (z - x) then (N : ℝ) / Nat.totient N else 0) =
      if IsUnit x ∧ IsUnit (z - x) then ((N : ℝ) / Nat.totient N) ^ 2 else 0 := by
    intro x; split_ifs <;> simp_all [sq]
  simp_rw [this]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have h1 : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp

theorem mean_nconv_nu_sq : mean (fun z => nconv (nu N) (nu N) z ^ 2) = energyRatio N := by
  unfold mean energyRatio
  rw [show unitEnergyNat N = unitEnergy (ZMod N) by simp [unitEnergyNat, NeZero.ne N]]
  simp_rw [nconv_nu, mul_pow]
  rw [← mul_sum]
  unfold unitEnergy
  push_cast
  have h1 : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h2 := (totient_pos' (N := N)).ne'
  field_simp

theorem sum_unitPairs : ∑ z : ZMod N, (unitPairs (ZMod N) z : ℝ) = (Nat.totient N : ℝ) ^ 2 := by
  classical
  unfold unitPairs
  simp_rw [card_filter]
  push_cast
  rw [sum_comm]
  have : ∀ x : ZMod N, ∑ z : ZMod N, (if IsUnit x ∧ IsUnit (z - x) then (1 : ℝ) else 0) =
      if IsUnit x then (Nat.totient N : ℝ) else 0 := by
    intro x
    split_ifs with hx
    · simp only [hx, true_and]
      rw [← Equiv.sum_comp (Equiv.addRight x)]
      simp only [Equiv.coe_addRight, add_sub_cancel_right]
      rw [← sum_filter, sum_const, card_units_eq_totient, nsmul_one]
    · simp [hx]
  simp_rw [this]
  rw [← sum_filter, sum_const, card_units_eq_totient, nsmul_eq_mul, sq]

theorem mean_nconv_nu : mean (nconv (nu N) (nu N)) = 1 := by
  unfold mean
  simp_rw [nconv_nu]
  rw [← mul_sum, sum_unitPairs]
  have h1 : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h2 := (totient_pos' (N := N)).ne'
  field_simp

/-- **(F1)** `𝔼 (ν⋆ν - 1)² = η`, where `1 + η = energyRatio N = ∏_{p ∣ N} (1 + (p-1)⁻³)`. -/
theorem mean_sq_sub_one : mean (fun z => (nconv (nu N) (nu N) z - 1) ^ 2) = energyRatio N - 1 := by
  have e : ∀ z, (nconv (nu N) (nu N) z - 1) ^ 2 =
      nconv (nu N) (nu N) z ^ 2 - 2 * nconv (nu N) (nu N) z + 1 := fun z => by ring
  simp_rw [e]
  have := mean_nconv_nu_sq (N := N)
  have h2 := mean_nconv_nu (N := N)
  unfold mean at *
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  have h1 : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [mul_add, mul_sub, this, mul_left_comm, h2]
  field_simp
  ring

/-- **(F1), Chebyshev.** `μ{ν⋆ν > 2} ≤ η`. -/
theorem measure_nconv_gt_two_le :
    (#{z : ZMod N | 2 < nconv (nu N) (nu N) z} : ℝ) / N ≤ energyRatio N - 1 := by
  classical
  rw [← mean_sq_sub_one]
  unfold mean
  have h1 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr h1.le)
  rw [card_filter]
  push_cast
  apply sum_le_sum
  intro z _
  split_ifs with h
  · nlinarith
  · positivity

/-- **(F1), Cauchy–Schwarz.** `𝔼 |ν⋆ν - 1| ≤ √η`. -/
theorem mean_abs_sub_one_le :
    mean (fun z => |nconv (nu N) (nu N) z - 1|) ≤ Real.sqrt (energyRatio N - 1) := by
  rw [← mean_sq_sub_one]
  apply Real.le_sqrt_of_sq_le
  unfold mean
  set h : ZMod N → ℝ := fun z => nconv (nu N) (nu N) z - 1
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod N)) (fun _ => (1 : ℝ))
    (fun z => |h z|)
  simp only [one_mul, one_pow, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one,
    sq_abs] at cs
  rw [mul_pow, inv_pow]
  calc ((N : ℝ) ^ 2)⁻¹ * (∑ z, |h z|) ^ 2 ≤ ((N : ℝ) ^ 2)⁻¹ * (N * ∑ z, h z ^ 2) :=
        mul_le_mul_of_nonneg_left cs (by positivity)
    _ = (N : ℝ)⁻¹ * ∑ z, h z ^ 2 := by field_simp

end RamseyGoldbach.Sparse
