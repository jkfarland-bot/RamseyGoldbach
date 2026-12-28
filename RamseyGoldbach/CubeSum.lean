module

public import RamseyGoldbach.EnergyFormula

@[expose] public section

/-!
# The explicit bound on `S₃` for primes above `L`

`NOTE_THETA3_v1_1` §2: for a finite set `T` of primes, all `> L` (`L ≥ 2` an integer),
`S₃ = ∑_{l ∈ T} (l-1)⁻³ ≤ (1/8)(k₀⁻³ + k₀⁻²/2)` with `k₀ = ⌈L/2⌉`.
Hence `1 + η ≤ exp((1/8)(k₀⁻³ + k₀⁻²/2))` whenever every prime factor of `N` exceeds `L`.

Proof: `l ↦ j = (l-1)/2` is injective on odd primes, `j ≥ k₀`, and
`∑_{j ≥ k₀} j⁻³ ≤ k₀⁻³ + 1/(2k₀²)` by the telescoping bound `j⁻³ ≤ 1/(2(j-1)²) - 1/(2j²)`.
-/

namespace RamseyGoldbach

open Finset

/-- The bound `(1/8)(k₀⁻³ + k₀⁻²/2)`, `k₀ = ⌈L/2⌉ = (L+1)/2`. -/
noncomputable def s3Bound (L : ℕ) : ℝ :=
  (1 / 8) * (1 / (((L + 1) / 2 : ℕ) : ℝ) ^ 3 + 1 / (2 * (((L + 1) / 2 : ℕ) : ℝ) ^ 2))

theorem cube_le_telescope {j : ℕ} (hj : 2 ≤ j) :
    1 / (j : ℝ) ^ 3 ≤ 1 / (2 * ((j : ℝ) - 1) ^ 2) - 1 / (2 * (j : ℝ) ^ 2) := by
  have h : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have h1 : (0 : ℝ) < (j : ℝ) - 1 := by linarith
  have h0 : (0 : ℝ) < j := by linarith
  rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos h1 h0, mul_pos (mul_pos h1 h0) h0, mul_pos (mul_pos h1 h1) h0]

theorem sum_Ico_cube_le {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    ∑ j ∈ Ico k (k + 1 + m), 1 / (j : ℝ) ^ 3 ≤
      1 / (k : ℝ) ^ 3 + 1 / (2 * (k : ℝ) ^ 2) - 1 / (2 * ((k + m : ℕ) : ℝ) ^ 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show k + 1 + (m + 1) = (k + 1 + m) + 1 by ring, sum_Ico_succ_top (by omega)]
    have t := cube_le_telescope (j := k + 1 + m) (by omega)
    have e1 : ((k + 1 + m : ℕ) : ℝ) - 1 = ((k + m : ℕ) : ℝ) := by push_cast; ring
    have e2 : ((k + (m + 1) : ℕ) : ℝ) = ((k + 1 + m : ℕ) : ℝ) := by push_cast; ring
    rw [e1] at t
    rw [e2]
    linarith

/-- `∑_{j ∈ s} j⁻³ ≤ k⁻³ + 1/(2k²)` for any finite set `s` of integers `≥ k ≥ 1`. -/
theorem sum_cube_le {k : ℕ} (hk : 1 ≤ k) (s : Finset ℕ) (hs : ∀ j ∈ s, k ≤ j) :
    ∑ j ∈ s, 1 / (j : ℝ) ^ 3 ≤ 1 / (k : ℝ) ^ 3 + 1 / (2 * (k : ℝ) ^ 2) := by
  set m := s.sup id
  have hsub : s ⊆ Ico k (k + 1 + m) := by
    intro j hj
    have := le_sup (f := id) hj
    simp only [id] at this
    rw [mem_Ico]; exact ⟨hs j hj, by omega⟩
  calc ∑ j ∈ s, 1 / (j : ℝ) ^ 3 ≤ ∑ j ∈ Ico k (k + 1 + m), 1 / (j : ℝ) ^ 3 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 1 / (k : ℝ) ^ 3 + 1 / (2 * (k : ℝ) ^ 2) - 1 / (2 * ((k + m : ℕ) : ℝ) ^ 2) :=
        sum_Ico_cube_le hk m
    _ ≤ _ := by have : (0 : ℝ) ≤ 1 / (2 * ((k + m : ℕ) : ℝ) ^ 2) := by positivity
                linarith

/-- **The `S₃` bound.** If every element of `T` is a prime `> L` and `L ≥ 2`, then
`∑_{l ∈ T} (l-1)⁻³ ≤ (1/8)(k₀⁻³ + k₀⁻²/2)`, `k₀ = ⌈L/2⌉`. -/
theorem s3_le {L : ℕ} (hL : 2 ≤ L) (T : Finset ℕ) (hT : ∀ l ∈ T, l.Prime ∧ L < l) :
    ∑ l ∈ T, 1 / ((l : ℝ) - 1) ^ 3 ≤ s3Bound L := by
  have hodd : ∀ l ∈ T, l % 2 = 1 := fun l hl =>
    Nat.odd_iff.mp ((hT l hl).1.odd_of_ne_two (by have := (hT l hl).2; omega))
  have hinj : Set.InjOn (fun l => (l - 1) / 2) T := by
    intro a ha b hb h
    have := hodd a ha; have := hodd b hb
    simp only at h; omega
  have hterm : ∀ l ∈ T, 1 / ((l : ℝ) - 1) ^ 3 = (1 / 8) * (1 / (((l - 1) / 2 : ℕ) : ℝ) ^ 3) := by
    intro l hl
    have ho := hodd l hl
    have hl1 : 1 ≤ l := by omega
    have e : ((l : ℝ) - 1) = 2 * (((l - 1) / 2 : ℕ) : ℝ) := by
      set q := (l - 1) / 2 with hq
      have : l - 1 = 2 * q := by omega
      rw [← Nat.cast_one, ← Nat.cast_sub hl1, this]; push_cast; ring
    rw [e]; field_simp; ring
  rw [sum_congr rfl hterm, ← mul_sum, ← sum_image (f := fun j : ℕ => 1 / (j : ℝ) ^ 3) hinj]
  unfold s3Bound
  refine mul_le_mul_of_nonneg_left (sum_cube_le (by omega) _ ?_) (by norm_num)
  intro j hj
  obtain ⟨l, hl, rfl⟩ := mem_image.mp hj
  have := hodd l hl; have := (hT l hl).2
  omega

/-- **Corollary.** If every prime factor of `N ≠ 0` exceeds `L ≥ 2`, then
`1 + η = energyRatio N ≤ exp((1/8)(k₀⁻³ + k₀⁻²/2))`. -/
theorem energyRatio_le_exp_s3Bound {L N : ℕ} (hL : 2 ≤ L) (hN : N ≠ 0)
    (hP : ∀ p ∈ N.primeFactors, L < p) : energyRatio N ≤ Real.exp (s3Bound L) :=
  (energyRatio_le_exp hN).trans (Real.exp_le_exp.mpr
    (s3_le hL _ fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, hP p hp⟩))

end RamseyGoldbach
