module

public import RamseyGoldbach.SparseEnergy

@[expose] public section

/-!
# `‖ν ⋆ ν‖² = ∏_{p ∣ N} (1 + (p-1)⁻³)`

`energyRatio N = N · E(ZMod N) / φ(N)⁴` is, for `ν = 1_U · N/φ(N)` on `ZMod N` and the normalised convolution
`(ν ⋆ ν)(z) = N⁻¹ ∑ₓ ν(x)ν(z-x) = N/φ(N)² · J(z)`, exactly `𝔼_z (ν ⋆ ν)(z)²`. We prove
`energyRatio N = ∏_{p ∣ N} (1 + 1/(p-1)³)`, i.e. `𝔼(ν⋆ν)² = 1 + η` with `η = ∏(1 + u_p³) - 1`, `u_p = 1/(p-1)`
(`NOTE_THETA3_v1_1` §2, fact (F1) and the definition of `η`).
-/

namespace RamseyGoldbach

open Finset

/-- `E(ZMod N)` as a function of `N` (`0` at `N = 0`). -/
noncomputable def unitEnergyNat (N : ℕ) : ℕ :=
  if h : N = 0 then 0 else haveI : NeZero N := ⟨h⟩; unitEnergy (ZMod N)

/-- `N · E(ZMod N) / φ(N)⁴`, which equals `𝔼 (ν ⋆ ν)²`. -/
noncomputable def energyRatio (N : ℕ) : ℝ := (N : ℝ) * unitEnergyNat N / (Nat.totient N : ℝ) ^ 4

theorem unitEnergyNat_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (h : m.Coprime n) :
    unitEnergyNat (m * n) = unitEnergyNat m * unitEnergyNat n := by
  haveI : NeZero m := ⟨hm⟩
  haveI : NeZero n := ⟨hn⟩
  unfold unitEnergyNat
  rw [dite_eq_right (mul_ne_zero hm hn), dite_eq_right hm, dite_eq_right hn]
  exact unitEnergy_mul h

theorem unitEnergyNat_one : unitEnergyNat 1 = 1 := by
  classical
  unfold unitEnergyNat unitEnergy unitPairs
  simp only [one_ne_zero, dite_false]
  rw [Fintype.sum_subsingleton _ 0]
  have : (univ.filter fun x : ZMod 1 => IsUnit x ∧ IsUnit ((0 : ZMod 1) - x)) = univ := by
    ext x; simp only [mem_filter, mem_univ, true_and, iff_true]
    exact ⟨isUnit_of_subsingleton _, isUnit_of_subsingleton _⟩
  rw [this]
  simp

theorem energyRatio_mul (m n : ℕ) (h : m.Coprime n) :
    energyRatio (m * n) = energyRatio m * energyRatio n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.coprime_zero_left] at h; subst h
    simp [energyRatio, unitEnergyNat_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.coprime_zero_right] at h; subst h
    simp [energyRatio, unitEnergyNat_one]
  unfold energyRatio
  rw [unitEnergyNat_mul hm.ne' hn.ne' h, Nat.totient_mul h]
  push_cast
  have h1 : (Nat.totient m : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hm).ne'
  have h2 : (Nat.totient n : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hn).ne'
  field_simp

theorem energyRatio_one : energyRatio 1 = 1 := by simp [energyRatio, unitEnergyNat_one]

/-- The prime-power value: `energyRatio (p^b) = 1 + 1/(p-1)³` for `b ≥ 1`. -/
theorem energyRatio_primePow {p b : ℕ} (hp : p.Prime) (hb : 0 < b) :
    energyRatio (p ^ b) = 1 + 1 / ((p : ℝ) - 1) ^ 3 := by
  haveI := Fact.mk hp
  have hp2 := hp.two_le
  have hE := unitEnergy_primePow (p := p) hb
  unfold energyRatio unitEnergyNat
  rw [dite_eq_right (pow_ne_zero _ hp.ne_zero), Nat.totient_prime_pow hp hb]
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hE ⊢
  generalize unitEnergy (ZMod (p ^ (c + 1))) = E at hE ⊢
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hER : (E : ℝ) * p =
      (p : ℝ) ^ (c + 1) * ((p : ℝ) ^ c) ^ 2 * (((p : ℝ) - 1) ^ 2 + ((p : ℝ) - 1) * ((p : ℝ) - 2) ^ 2) := by
    have := congrArg (fun t : ℕ => (t : ℝ)) hE
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add] at this
    rw [this, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  have hEval : (E : ℝ) =
      (p : ℝ) ^ c * ((p : ℝ) ^ c) ^ 2 * (((p : ℝ) - 1) ^ 2 + ((p : ℝ) - 1) * ((p : ℝ) - 2) ^ 2) := by
    apply mul_right_cancel₀ hp0
    rw [hER]; ring
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega)]
  push_cast
  rw [hEval]
  field_simp
  ring

/-- **The energy formula.** For `N ≥ 1`, `N · E(ZMod N) / φ(N)⁴ = ∏_{p ∣ N} (1 + 1/(p-1)³)`. -/
theorem energyRatio_eq_prod {N : ℕ} (hN : N ≠ 0) :
    energyRatio N = ∏ p ∈ N.primeFactors, (1 + 1 / ((p : ℝ) - 1) ^ 3) := by
  rw [Nat.multiplicative_factorization energyRatio energyRatio_mul energyRatio_one hN,
    Nat.prod_factorization_eq_prod_primeFactors]
  refine prod_congr rfl fun p hp => ?_
  exact energyRatio_primePow (Nat.prime_of_mem_primeFactors hp)
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp))

/-- `1 + η ≤ exp(S₃)` with `S₃ = ∑_{p ∣ N} (p-1)⁻³` (`NOTE_THETA3_v1_1` §2: `η ≤ exp(S₃) - 1`). -/
theorem energyRatio_le_exp {N : ℕ} (hN : N ≠ 0) :
    energyRatio N ≤ Real.exp (∑ p ∈ N.primeFactors, 1 / ((p : ℝ) - 1) ^ 3) := by
  rw [energyRatio_eq_prod hN, Real.exp_sum]
  refine prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
  · have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 3 := by
      apply div_nonneg zero_le_one; apply pow_nonneg; linarith
    linarith
  · rw [add_comm]; exact Real.add_one_le_exp _

end RamseyGoldbach
