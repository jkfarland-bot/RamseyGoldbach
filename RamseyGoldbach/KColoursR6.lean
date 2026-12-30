module

public import RamseyGoldbach.KColours

@[expose] public section

/-!
# Coupled half-systems: `θ_k ≤ 3/10` (`k ≥ 6`) and `θ_k ≤ 26/105` (`k ≥ 12`)

`KColours.lean` colours by `p mod 4` and `p mod 3` (`θ_k ≤ 1/3`, `k ≥ 4`) and adds a half-system
mod `5` for all primes (`θ_k ≤ 4/15`, `k ≥ 8`). Here the half-system mod `5` is added only on the
primes `p ≢ 2 mod 3` (rule R6): six colours, `3 · [p ≡ 3 mod 4] + c(p)` with `c(p) = 0` if `p ≡ 2 mod 3`
and `c(p) = 1 + [p mod 5 ∈ {3,4}]` otherwise.

The two branches mod `3` have disjoint hit slices: two primes `≡ 2 mod 3` sum to `1 mod 3`, two primes
`≡ 1 mod 3` sum to `2 mod 3`, and in the second branch the half-system keeps the sum off `0 mod 5`.
So every monochromatic sum of two odd primes is `≡ 2 mod 4` and either `≡ 1 mod 3`, or `≡ 2 mod 3` and
prime to `5`: `9` of the `30` even classes mod `60`, a share `(1/2)(1/3)(1 + 4/5) = 3/10`
(`thetaK_le_three_tenths`).

Rule R12 adds a half-system mod `5` for all primes and a half-system mod `7` on the primes
`p ≢ 2 mod 3`: twelve colours, and every monochromatic sum of two odd primes is `≡ 2 mod 4`, prime to `5`,
and either `≡ 1 mod 3`, or `≡ 2 mod 3` and prime to `7`: `52` of the `210` even classes mod `420`, a share
`(1/2)(1/3)(4/5)(1 + 6/7) = 26/105` (`thetaK_le_twentysix_over_105`). Both improve the product
colourings of `KColours.lean` (`1/3` with `4` colours, `4/15` with `8`).
-/

namespace RamseyGoldbach

open Finset

/-- If `S` lies in a union of `s.card` even classes mod `2m`, it has at most `s.card · (Z/(2m) + 1)`
even elements up to `Z`. -/
theorem evenCount_mod_mem_le (m : ℕ) (s : Finset ℕ) (Z : ℕ) :
    evenCount {N | N % (2 * m) ∈ s} Z ≤ s.card * (Z / (2 * m) + 1) := by
  have h : {N | N % (2 * m) ∈ s} = ⋃ r ∈ s, {N | N % (2 * m) = r} := by
    ext N; simp
  have key : ∀ s : Finset ℕ, evenCount (⋃ r ∈ s, {N | N % (2 * m) = r}) Z ≤ s.card * (Z / (2 * m) + 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [evenCount]
    | insert r s hr ih =>
      rw [Finset.set_biUnion_insert, card_insert_of_notMem hr]
      calc _ ≤ evenCount {N | N % (2 * m) = r} Z + evenCount (⋃ r ∈ s, {N | N % (2 * m) = r}) Z :=
            evenCount_union_le _ _ _
        _ ≤ (Z / (2 * m) + 1) + s.card * (Z / (2 * m) + 1) :=
            add_le_add (evenCount_mod_le m r Z) ih
        _ = (s.card + 1) * (Z / (2 * m) + 1) := by ring
  rw [h]
  exact key s

/-! ## Six colours (rule R6) -/

/-- The colour of the mod-`3` branch: `0` if `a ≡ 2 mod 3`, else `1 + [a mod 5 ∈ {3,4}]`. -/
def r6Branch (a : ℕ) : ℕ := if a % 3 = 2 then 0 else 1 + a % 5 / 3

theorem r6Branch_lt (a : ℕ) : r6Branch a < 3 := by
  unfold r6Branch; split <;> omega

/-- Six colours: `p mod 4`, `p mod 3`, and a half-system mod `5` on the primes `p ≢ 2 mod 3`. -/
def col6 : PrimeColouring 6 := fun p => ⟨3 * (p % 4 / 3) + r6Branch p, by
  have := r6Branch_lt p; omega⟩

/-- The nine even residues mod `60` that are `2 mod 4` and either `1 mod 3`, or `2 mod 3` and
prime to `5`. -/
def res60R6 : Finset ℕ := {2, 10, 14, 22, 26, 34, 38, 46, 58}

set_option maxRecDepth 100000 in
theorem res_col6 : ∀ a ∈ Finset.range 60, ∀ b ∈ Finset.range 60, OK60 a → OK60 b →
    3 * (a % 4 / 3) + (if a % 3 = 2 then 0 else 1 + a % 5 / 3) =
      3 * (b % 4 / 3) + (if b % 3 = 2 then 0 else 1 + b % 5 / 3) →
    (a + b) % 60 ∈ res60R6 ∨ (a + b) % 2 = 1 ∨ (a = b ∧ (a = 2 ∨ a = 3 ∨ a = 5)) := by
  decide

theorem monoSums_col6_subset :
    monoSums col6 ⊆ {N | N % (2 * 30) ∈ res60R6} ∪ {N | N % 2 = 1} ∪ {4, 6, 10} := by
  rintro N ⟨p, q, hp, hq, rfl, hc⟩
  have hc0 : 3 * (p % 4 / 3) + r6Branch p = 3 * (q % 4 / 3) + r6Branch q := Fin.mk.inj_iff.mp hc
  unfold r6Branch at hc0
  have hc' : 3 * (p % 60 % 4 / 3) + (if p % 60 % 3 = 2 then 0 else 1 + p % 60 % 5 / 3) =
      3 * (q % 60 % 4 / 3) + (if q % 60 % 3 = 2 then 0 else 1 + q % 60 % 5 / 3) := by
    simp only [Nat.mod_mod_of_dvd _ (show 4 ∣ 60 by norm_num),
      Nat.mod_mod_of_dvd _ (show 3 ∣ 60 by norm_num), Nat.mod_mod_of_dvd _ (show 5 ∣ 60 by norm_num)]
    exact hc0
  have key := res_col6 _ (Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num))) _ (Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
    (ok60_of_prime hp) (ok60_of_prime hq) hc'
  have fp := prime_res60 hp
  have fq := prime_res60 hq
  have hadd : (p % 60 + q % 60) % 60 = (p + q) % (2 * 30) := by rw [← Nat.add_mod]
  rw [hadd] at key
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases key with h | h | h
  · exact Or.inl (Or.inl h)
  · left; right; clear hc hc0 hc' hp hq; omega
  · right; clear hc hc0 hc' hp hq; omega

theorem evenCount_monoSums_col6_le (Z : ℕ) : evenCount (monoSums col6) Z ≤ 9 * (Z / (2 * 30)) + 12 := by
  calc evenCount (monoSums col6) Z
      ≤ evenCount ({N | N % (2 * 30) ∈ res60R6} ∪ {N | N % 2 = 1} ∪ {4, 6, 10}) Z :=
        evenCount_mono monoSums_col6_subset Z
    _ ≤ evenCount {N | N % (2 * 30) ∈ res60R6} Z + evenCount {N | N % 2 = 1} Z + evenCount {4, 6, 10} Z :=
        (evenCount_union_le _ _ _).trans (by gcongr; exact evenCount_union_le _ _ _)
    _ ≤ 9 * (Z / (2 * 30) + 1) + 0 + 3 := by
        gcongr
        · exact (evenCount_mod_mem_le 30 res60R6 Z).trans (by simp [res60R6])
        · exact (evenCount_odd Z).le
        · exact (evenCount_finite_le (Set.toFinite {4, 6, 10}) Z).trans (by
            simp only [Set.Finite.toFinset_insert, Set.Finite.toFinset_singleton]
            exact card_le_three)
    _ = 9 * (Z / (2 * 30)) + 12 := by ring

/-- **`θ_k ≤ 3/10` for every `k ≥ 6`** (rule R6). -/
theorem thetaK_le_three_tenths {k : ℕ} (hk : 6 ≤ k) {δ : ℝ} (hδ : 3 / 10 < δ) :
    ¬ LowerEvenDensityGe (monoSums (liftCol hk col6)) δ := by
  rw [monoSums_liftCol]
  exact not_lowerEvenDensityGe_of_count_le_mul 30 9 12 (by norm_num) evenCount_monoSums_col6_le
    (by norm_num at hδ ⊢; linarith)

/-! ## Twelve colours (rule R12) -/

/-- A residue mod `420` that a prime can have: `2`, `3`, `5`, `7`, or prime to `210`. -/
abbrev OK420 (a : ℕ) : Prop :=
  a = 2 ∨ a = 3 ∨ a = 5 ∨ a = 7 ∨ (a % 2 = 1 ∧ a % 3 ≠ 0 ∧ a % 5 ≠ 0 ∧ a % 7 ≠ 0)

theorem ok420_of_prime {p : ℕ} (hp : p.Prime) : OK420 (p % 420) := by
  have h60 := prime_res60 hp
  have h7 : p = 7 ∨ p % 7 ≠ 0 := by
    by_cases h : p % 7 = 0
    · left
      exact ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp (Nat.dvd_of_mod_eq_zero h)).symm
    · exact Or.inr h
  unfold OK420
  omega

/-- The colour of the mod-`3` branch: `0` if `a ≡ 2 mod 3`, else `1 + [a mod 7 ∈ {4,5,6}]`. -/
def r12Branch (a : ℕ) : ℕ := if a % 3 = 2 then 0 else 1 + a % 7 / 4

theorem r12Branch_lt (a : ℕ) : r12Branch a < 3 := by
  unfold r12Branch; split <;> omega

/-- Twelve colours: `p mod 4`, `p mod 3`, a half-system mod `5`, and a half-system mod `7` on the
primes `p ≢ 2 mod 3`. -/
def col12 : PrimeColouring 12 := fun p => ⟨6 * (p % 4 / 3) + 3 * (p % 5 / 3) + r12Branch p, by
  have := r12Branch_lt p; omega⟩

/-- The `52` even residues mod `420` that are `2 mod 4`, prime to `5`, and either `1 mod 3`, or
`2 mod 3` and prime to `7`. -/
def res420R12 : Finset ℕ := {2, 22, 26, 34, 38, 46, 58, 62, 74, 82, 86, 94, 106, 118, 122, 134, 142,
  146, 154, 158, 166, 178, 194, 202, 206, 214, 218, 226, 238, 242, 254, 262, 274, 278, 286, 298, 302,
  314, 322, 326, 334, 338, 346, 358, 362, 374, 382, 386, 394, 398, 406, 418}

set_option maxRecDepth 100000 in
theorem res_col12 : ∀ a ∈ (Finset.range 420).filter OK420, ∀ b ∈ (Finset.range 420).filter OK420,
    6 * (a % 4 / 3) + 3 * (a % 5 / 3) + (if a % 3 = 2 then 0 else 1 + a % 7 / 4) =
      6 * (b % 4 / 3) + 3 * (b % 5 / 3) + (if b % 3 = 2 then 0 else 1 + b % 7 / 4) →
    (a + b) % 420 ∈ res420R12 ∨ (a + b) % 2 = 1 ∨ (a = b ∧ (a = 2 ∨ a = 3 ∨ a = 5 ∨ a = 7)) := by
  decide +kernel

theorem prime_mod7 {p : ℕ} (hp : p.Prime) : p = 7 ∨ p % 7 ≠ 0 := by
  by_cases h : p % 7 = 0
  · left
    exact ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp (Nat.dvd_of_mod_eq_zero h)).symm
  · exact Or.inr h

theorem monoSums_col12_subset :
    monoSums col12 ⊆ {N | N % (2 * 210) ∈ res420R12} ∪ {N | N % 2 = 1} ∪ {4, 6, 10, 14} := by
  rintro N ⟨p, q, hp, hq, rfl, hc⟩
  have hc0 : 6 * (p % 4 / 3) + 3 * (p % 5 / 3) + r12Branch p =
      6 * (q % 4 / 3) + 3 * (q % 5 / 3) + r12Branch q := Fin.mk.inj_iff.mp hc
  unfold r12Branch at hc0
  have hc' : 6 * (p % 420 % 4 / 3) + 3 * (p % 420 % 5 / 3) +
        (if p % 420 % 3 = 2 then 0 else 1 + p % 420 % 7 / 4) =
      6 * (q % 420 % 4 / 3) + 3 * (q % 420 % 5 / 3) +
        (if q % 420 % 3 = 2 then 0 else 1 + q % 420 % 7 / 4) := by
    simp only [Nat.mod_mod_of_dvd _ (show 4 ∣ 420 by norm_num),
      Nat.mod_mod_of_dvd _ (show 3 ∣ 420 by norm_num), Nat.mod_mod_of_dvd _ (show 5 ∣ 420 by norm_num),
      Nat.mod_mod_of_dvd _ (show 7 ∣ 420 by norm_num)]
    exact hc0
  have key := res_col12 _
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)), ok420_of_prime hp⟩) _
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)), ok420_of_prime hq⟩) hc'
  have fp := prime_res60 hp
  have fq := prime_res60 hq
  have fp7 := prime_mod7 hp
  have fq7 := prime_mod7 hq
  have hadd : (p % 420 + q % 420) % 420 = (p + q) % (2 * 210) := by rw [← Nat.add_mod]
  rw [hadd] at key
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases key with h | h | h
  · exact Or.inl (Or.inl h)
  · left; right; clear hc hc0 hc' hp hq; omega
  · right; clear hc hc0 hc' hp hq; omega

theorem evenCount_monoSums_col12_le (Z : ℕ) :
    evenCount (monoSums col12) Z ≤ 52 * (Z / (2 * 210)) + 56 := by
  calc evenCount (monoSums col12) Z
      ≤ evenCount ({N | N % (2 * 210) ∈ res420R12} ∪ {N | N % 2 = 1} ∪ {4, 6, 10, 14}) Z :=
        evenCount_mono monoSums_col12_subset Z
    _ ≤ evenCount {N | N % (2 * 210) ∈ res420R12} Z + evenCount {N | N % 2 = 1} Z +
          evenCount {4, 6, 10, 14} Z :=
        (evenCount_union_le _ _ _).trans (by gcongr; exact evenCount_union_le _ _ _)
    _ ≤ 52 * (Z / (2 * 210) + 1) + 0 + 4 := by
        gcongr
        · exact (evenCount_mod_mem_le 210 res420R12 Z).trans (by simp [res420R12])
        · exact (evenCount_odd Z).le
        · exact (evenCount_finite_le (Set.toFinite {4, 6, 10, 14}) Z).trans (by
            simp only [Set.Finite.toFinset_insert, Set.Finite.toFinset_singleton]
            exact card_le_four)
    _ = 52 * (Z / (2 * 210)) + 56 := by ring

/-- **`θ_k ≤ 26/105` for every `k ≥ 12`** (rule R12). -/
theorem thetaK_le_twentysix_over_105 {k : ℕ} (hk : 12 ≤ k) {δ : ℝ} (hδ : 26 / 105 < δ) :
    ¬ LowerEvenDensityGe (monoSums (liftCol hk col12)) δ := by
  rw [monoSums_liftCol]
  exact not_lowerEvenDensityGe_of_count_le_mul 210 52 56 (by norm_num) evenCount_monoSums_col12_le
    (by norm_num at hδ ⊢; linarith)

end RamseyGoldbach
