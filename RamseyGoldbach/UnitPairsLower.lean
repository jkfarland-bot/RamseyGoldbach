/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.Moments

@[expose] public section

/-!
# A lower bound for the number of unit pairs

For `c = 2y` in `ZMod Q`:
`J(c) · Q ≥ φ(Q)² ∏_{p ∣ Q, p odd} (1 - 1/(p-1)²) ≥ φ(Q)²/2`.
-/

namespace RamseyGoldbach

open Finset

/-- `∏_{p ∣ Q, p ≠ 2} (1 - 1/(p-1)²)`. -/
noncomputable def oddFactor (Q : ℕ) : ℝ :=
  ∏ p ∈ Q.primeFactors.erase 2, (1 - 1 / ((p : ℝ) - 1) ^ 2)

/-- The statement proved by multiplicative induction. -/
def UPLower (Q : ℕ) : Prop :=
  ∀ _ : NeZero Q, ∀ c : ZMod Q, (∃ y, c = 2 * y) →
    (Nat.totient Q : ℝ) ^ 2 * oddFactor Q ≤ (unitPairs (ZMod Q) c : ℝ) * Q

theorem upLower_one : UPLower 1 := by
  classical
  intro _ c _
  unfold oddFactor
  have : unitPairs (ZMod 1) c = 1 := by
    unfold unitPairs
    rw [card_eq_one]; refine ⟨0, ?_⟩
    ext x; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ => ⟨isUnit_of_subsingleton _, isUnit_of_subsingleton _⟩⟩
  simp [this]

theorem upLower_primePow {p : ℕ} (hp : p.Prime) {b : ℕ} (hb : 0 < b) : UPLower (p ^ b) := by
  haveI := Fact.mk hp
  intro _ c ⟨y, hy⟩
  have h := unitPairs_primePow (p := p) hb c
  have hp2 : 2 ≤ p := hp.two_le
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  rw [Nat.totient_prime_pow hp hb]
  unfold oddFactor
  rw [Nat.primeFactors_prime_pow hb.ne' hp]
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at *
  set J := unitPairs (ZMod (p ^ (b' + 1))) c
  set π := ZMod.castHom (dvd_pow_self p hb.ne') (ZMod p)
  have hJ : (J : ℝ) * p = (p : ℝ) ^ (b' + 1) * (if π c = 0 then ((p : ℝ) - 1) else ((p : ℝ) - 2)) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) h
    push_cast at this
    rw [this]; split_ifs <;> push_cast [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub hp2] <;> ring
  have hpp : (0 : ℝ) < p := by linarith
  -- reduce to `p (p-1 or p-2) ≥ (p-1)² · factor`
  have key : ((p : ℝ) - 1) ^ 2 * (∏ q ∈ ({p} : Finset ℕ).erase 2, (1 - 1 / ((q : ℝ) - 1) ^ 2)) ≤
      p * (if π c = 0 then ((p : ℝ) - 1) else ((p : ℝ) - 2)) := by
    split_ifs with hc
    · have : (∏ q ∈ ({p} : Finset ℕ).erase 2, (1 - 1 / ((q : ℝ) - 1) ^ 2)) ≤ 1 := by
        by_cases hp' : p = 2
        · subst hp'; simp
        · rw [erase_eq_of_notMem (by simpa using Ne.symm hp'), prod_singleton]
          have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
          linarith
      nlinarith
    · have hp' : p ≠ 2 := by
        rintro rfl
        apply hc; rw [hy, map_mul]
        have : π 2 = 0 := by rw [map_ofNat]; rfl
        rw [this, zero_mul]
      have hp3 : (3 : ℝ) ≤ p := by
        have : 3 ≤ p := by omega
        exact_mod_cast this
      rw [erase_eq_of_notMem (by simpa using Ne.symm hp'), prod_singleton]
      have h1 : ((p : ℝ) - 1) ^ 2 ≠ 0 := by
        have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        positivity
      rw [mul_sub, mul_one, mul_one_div_cancel h1]
      nlinarith
  -- assemble
  have e1 : ((p : ℝ) ^ b' * ((p : ℝ) - 1)) ^ 2 = (p : ℝ) ^ (2 * b') * ((p : ℝ) - 1) ^ 2 := by ring
  push_cast [Nat.cast_sub (by omega : 1 ≤ p)]
  rw [e1]
  have e2 : (J : ℝ) * (p : ℝ) ^ (b' + 1) = (p : ℝ) ^ (b' + 1) * ((J : ℝ) * p) / p := by
    field_simp
  rw [e2, hJ]
  rw [le_div_iff₀ hpp]
  have hpow : (0 : ℝ) ≤ (p : ℝ) ^ (2 * b') := by positivity
  calc (p : ℝ) ^ (2 * b') * ((p : ℝ) - 1) ^ 2 * (∏ q ∈ ({p} : Finset ℕ).erase 2,
        (1 - 1 / ((q : ℝ) - 1) ^ 2)) * p
      = (p : ℝ) ^ (2 * b') * p * (((p : ℝ) - 1) ^ 2 * (∏ q ∈ ({p} : Finset ℕ).erase 2,
        (1 - 1 / ((q : ℝ) - 1) ^ 2))) := by ring
    _ ≤ (p : ℝ) ^ (2 * b') * p * (p * (if π c = 0 then ((p : ℝ) - 1) else ((p : ℝ) - 2))) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring


theorem upLower_mul {m n : ℕ} (hmn : m.Coprime n) (hm : UPLower m) (hn : UPLower n) :
    UPLower (m * n) := by
  intro hQ c ⟨y, hy⟩
  have hm0 : m ≠ 0 := by rintro rfl; exact hQ.out (by simp)
  have hn0 : n ≠ 0 := by rintro rfl; exact hQ.out (by simp)
  haveI : NeZero m := ⟨hm0⟩
  haveI : NeZero n := ⟨hn0⟩
  set e := ZMod.chineseRemainder hmn
  have hJ : unitPairs (ZMod (m * n)) c = unitPairs (ZMod m) (e c).1 * unitPairs (ZMod n) (e c).2 := by
    rw [← unitPairs_congr e c, unitPairs_prod]
  have hc1 : ∃ y, (e c).1 = 2 * y := ⟨(e y).1, by rw [hy, map_mul, map_ofNat]; rfl⟩
  have hc2 : ∃ y, (e c).2 = 2 * y := ⟨(e y).2, by rw [hy, map_mul, map_ofNat]; rfl⟩
  have h1 := hm inferInstance _ hc1
  have h2 := hn inferInstance _ hc2
  have hodd : oddFactor (m * n) = oddFactor m * oddFactor n := by
    unfold oddFactor
    rw [Nat.Coprime.primeFactors_mul hmn, erase_union_distrib, prod_union]
    exact disjoint_of_subset_left (erase_subset _ _) (disjoint_of_subset_right (erase_subset _ _)
      (Nat.Coprime.disjoint_primeFactors hmn))
  rw [Nat.totient_mul hmn, hodd, hJ]
  have hm1 : 0 ≤ oddFactor m := by
    unfold oddFactor
    refine prod_nonneg fun p hp => ?_
    have hp2 : p ≠ 2 := (mem_erase.mp hp).1
    have hpp := Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2
    have : (3 : ℝ) ≤ p := by have := hpp.two_le; exact_mod_cast (by omega : 3 ≤ p)
    have h4 : (2 : ℝ) ^ 2 ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 2 ^ 2 := one_div_le_one_div_of_le (by norm_num) h4
    linarith
  have hn1 : 0 ≤ oddFactor n := by
    unfold oddFactor
    refine prod_nonneg fun p hp => ?_
    have hp2 : p ≠ 2 := (mem_erase.mp hp).1
    have hpp := Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2
    have : (3 : ℝ) ≤ p := by have := hpp.two_le; exact_mod_cast (by omega : 3 ≤ p)
    have h4 : (2 : ℝ) ^ 2 ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 2 ^ 2 := one_div_le_one_div_of_le (by norm_num) h4
    linarith
  push_cast
  calc ((Nat.totient m : ℝ) * Nat.totient n) ^ 2 * (oddFactor m * oddFactor n)
      = ((Nat.totient m : ℝ) ^ 2 * oddFactor m) * ((Nat.totient n : ℝ) ^ 2 * oddFactor n) := by ring
    _ ≤ ((unitPairs (ZMod m) (e c).1 : ℝ) * m) * ((unitPairs (ZMod n) (e c).2 : ℝ) * n) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = _ := by ring

theorem upLower (Q : ℕ) : UPLower Q := by
  induction Q using Nat.recOnPosPrimePosCoprime with
  | prime_pow p b hp hb => exact upLower_primePow hp hb
  | zero => intro h; exact absurd rfl h.out
  | one => exact upLower_one
  | coprime m n hm hn hmn ihm ihn => exact upLower_mul hmn ihm ihn

/-- `∏_{m=2}^{K} (1 - 1/m²) = (K+1)/(2K)`. -/
theorem prod_one_sub_inv_sq (K : ℕ) (hK : 1 ≤ K) :
    ∏ m ∈ Icc 2 K, (1 - 1 / (m : ℝ) ^ 2) = ((K : ℝ) + 1) / (2 * K) := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ K hK ih =>
    rw [prod_Icc_succ_top (by omega), ih]
    have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
    push_cast
    field_simp
    ring

theorem oddFactor_ge (Q : ℕ) : 1 / 2 ≤ oddFactor Q := by
  unfold oddFactor
  set P := Q.primeFactors.erase 2
  set K := Q + 1
  have hsub : P.image (fun p : ℕ => (p - 1 : ℕ)) ⊆ Icc 2 K := by
    intro m hm
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hm
    have hp2 := (mem_erase.mp hp).1
    have hpp := Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2
    have hle := Nat.le_of_mem_primeFactors (mem_erase.mp hp).2
    have := hpp.two_le
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hinj : Set.InjOn (fun p : ℕ => (p - 1 : ℕ)) P := by
    intro a ha b hb h
    have := (Nat.prime_of_mem_primeFactors (mem_erase.mp ha).2).two_le
    have := (Nat.prime_of_mem_primeFactors (mem_erase.mp hb).2).two_le
    simp only at h; omega
  have hf : ∀ m ∈ Icc 2 K, 0 ≤ 1 - 1 / (m : ℝ) ^ 2 ∧ 1 - 1 / (m : ℝ) ^ 2 ≤ 1 := by
    intro m hm
    have : (2 : ℝ) ≤ m := by exact_mod_cast (mem_Icc.mp hm).1
    have h4 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    have : 1 / (m : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact h4
    exact ⟨by linarith, by have : 0 ≤ 1 / (m : ℝ) ^ 2 := by positivity
                           linarith⟩
  have e : ∏ p ∈ P, (1 - 1 / ((p : ℝ) - 1) ^ 2) = ∏ m ∈ P.image (fun p : ℕ => (p - 1 : ℕ)), (1 - 1 / (m : ℝ) ^ 2) := by
    rw [prod_image hinj]
    refine prod_congr rfl fun p hp => ?_
    have := (Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2).two_le
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [e]
  have h2 : ∏ m ∈ Icc 2 K, (1 - 1 / (m : ℝ) ^ 2) ≤ ∏ m ∈ P.image (fun p : ℕ => (p - 1 : ℕ)), (1 - 1 / (m : ℝ) ^ 2) :=
    by
      rw [← prod_sdiff hsub]
      have h0 : 0 ≤ ∏ m ∈ P.image (fun p : ℕ => (p - 1 : ℕ)), (1 - 1 / (m : ℝ) ^ 2) :=
        prod_nonneg fun m hm => (hf m (hsub hm)).1
      have h1 : ∏ m ∈ Icc 2 K \ P.image (fun p : ℕ => (p - 1 : ℕ)), (1 - 1 / (m : ℝ) ^ 2) ≤ 1 :=
        prod_le_one₀ (fun m hm => (hf m (sdiff_subset hm)).1) (fun m hm => (hf m (sdiff_subset hm)).2)
      nlinarith
  refine le_trans ?_ h2
  rw [prod_one_sub_inv_sq K (by omega)]
  have hK : (0 : ℝ) < K := by positivity
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **Unit pairs.** `J(2y) · Q ≥ φ(Q)²/2`. -/
theorem unitPairs_even_ge {Q : ℕ} [NeZero Q] (y : ZMod Q) :
    (Nat.totient Q : ℝ) ^ 2 / 2 ≤ (unitPairs (ZMod Q) (2 * y) : ℝ) * Q := by
  have h := upLower Q inferInstance (2 * y) ⟨y, rfl⟩
  have h2 := oddFactor_ge Q
  have : (Nat.totient Q : ℝ) ^ 2 / 2 ≤ (Nat.totient Q : ℝ) ^ 2 * oddFactor Q := by
    have := sq_nonneg (Nat.totient Q : ℝ); nlinarith
  linarith

end RamseyGoldbach
