import RamseyGoldbach.Ceiling
import RamseyGoldbach.SingleClass

/-!
# More colours: ceilings for `θ_k`

`θ_k` is the largest `δ` such that for every `k`-colouring of the primes the union `⋃ (Cᵢ + Cᵢ)` of the
monochromatic sumsets has lower density at least `δ` among the even numbers. `Ceiling.lean` shows `θ₃ ≤ 1/2`.
Here, by explicit colourings by residues:

* `theta2_le_half`: `θ₂ ≤ 1/2` (colour by `p mod 4`);
* `thetaK_le_third`: `θ_k ≤ 1/3` for every `k ≥ 4` (colour by `p mod 4` and `p mod 3`);
* `thetaK_le_four_fifteenths`: `θ_k ≤ 4/15` for every `k ≥ 8` (add a half-system mod `5`).

In each case every monochromatic sum of two odd primes lies in a fixed set of residues, and only a few
small sums (`4, 6, 10`) escape. The same construction with the odd primes `3, 5, …, p_s` and `2^{s+1}`
colours gives `θ_{2^{s+1}} ≤ (1/2)∏(1 − 1/p_i)`, which tends to `0`; only `s ≤ 2` is formalized.
-/

namespace RamseyGoldbach

open Finset

/-- If `S` has at most `a · (Z / (2m)) + b` even elements up to `Z`, its lower density among the even
numbers is at most `a/m`. -/
theorem not_lowerEvenDensityGe_of_count_le_mul {S : Set ℕ} (m a b : ℕ) (hm : 0 < m)
    (h : ∀ Z, evenCount S Z ≤ a * (Z / (2 * m)) + b) {δ : ℝ} (hδ : (a : ℝ) / m < δ) :
    ¬ LowerEvenDensityGe S δ := by
  intro hS
  set ε := (δ - a / m) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  obtain ⟨Z₀, hZ₀⟩ := hS ε hεpos
  set Z := max Z₀ (Nat.ceil ((2 * b + 2) / ε)) with hZ
  have h1 := hZ₀ Z (le_max_left _ _)
  have h2 : (evenCount S Z : ℝ) ≤ a * ((Z : ℝ) / (2 * m)) + b := by
    have := h Z
    have hd : ((Z / (2 * m) : ℕ) : ℝ) ≤ (Z : ℝ) / (2 * m) := by
      have := Nat.cast_div_le (α := ℝ) (m := Z) (n := 2 * m)
      push_cast at this; exact this
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    calc (evenCount S Z : ℝ) ≤ ((a * (Z / (2 * m)) + b : ℕ) : ℝ) := by exact_mod_cast this
      _ = a * ((Z / (2 * m) : ℕ) : ℝ) + b := by push_cast; ring
      _ ≤ _ := by nlinarith
  have hZbig : (2 * b + 2) / ε ≤ (Z : ℝ) := by
    have h3 : Nat.ceil ((2 * b + 2) / ε) ≤ Z := le_max_right _ _
    exact (Nat.le_ceil _).trans (by exact_mod_cast h3)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have key : (δ - ε) * ((Z : ℝ) / 2) = a * ((Z : ℝ) / (2 * m)) + ε * ((Z : ℝ) / 2) := by
    rw [hε]; field_simp; ring
  have hεZ : (2 * b + 2 : ℝ) ≤ ε * Z := by
    rw [div_le_iff₀ hεpos] at hZbig; linarith
  nlinarith

theorem evenCount_odd (Z : ℕ) : evenCount {N | N % 2 = 1} Z = 0 := by
  unfold evenCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro N hN
  simp only [Finset.mem_filter, Set.mem_ofPred_eq, Nat.even_iff] at hN
  omega

/-- Recolour into more colours: `monoSums` does not change. -/
def liftCol {m k : ℕ} (h : m ≤ k) (col : PrimeColouring m) : PrimeColouring k :=
  fun p => Fin.castLE h (col p)

theorem monoSums_liftCol {m k : ℕ} (h : m ≤ k) (col : PrimeColouring m) :
    monoSums (liftCol h col) = monoSums col := by
  ext N
  simp only [monoSums, liftCol, Set.mem_ofPred_eq, (Fin.castLE_injective h).eq_iff]

/-- A residue mod `60` that a prime can have: `2`, `3`, `5`, or prime to `30`. -/
abbrev OK60 (a : ℕ) : Prop := a = 2 ∨ a = 3 ∨ a = 5 ∨ (a % 2 = 1 ∧ a % 3 ≠ 0 ∧ a % 5 ≠ 0)

theorem prime_res60 {p : ℕ} (hp : p.Prime) :
    (p % 60 = 2 ∧ p = 2) ∨ (p % 60 = 3 ∧ p = 3) ∨ (p % 60 = 5 ∧ p = 5) ∨
      (p % 2 = 1 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0) := by
  have h2 : p = 2 ∨ p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact Or.inl h
    · exact Or.inr h
  have h3 : p = 3 ∨ p % 3 ≠ 0 := by
    by_cases h : p % 3 = 0
    · left
      exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)).symm
    · exact Or.inr h
  have h5 : p = 5 ∨ p % 5 ≠ 0 := by
    by_cases h : p % 5 = 0
    · left
      exact ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp (Nat.dvd_of_mod_eq_zero h)).symm
    · exact Or.inr h
  omega

theorem ok60_of_prime {p : ℕ} (hp : p.Prime) : OK60 (p % 60) := by
  have := prime_res60 hp
  unfold OK60
  omega

/-! ## Two colours -/

/-- Two colours: `p mod 4`. -/
def col2 : PrimeColouring 2 := fun p => ⟨p % 4 / 3, by omega⟩

set_option maxRecDepth 100000 in
theorem res_col2 : ∀ a ∈ Finset.range 60, ∀ b ∈ Finset.range 60, OK60 a → OK60 b → a % 4 / 3 = b % 4 / 3 →
    (a + b) % 4 = 2 ∨ (a + b) % 2 = 1 ∨ (a = b ∧ (a = 2 ∨ a = 3 ∨ a = 5)) := by decide

theorem monoSums_col2_subset : monoSums col2 ⊆ {N | N % (2 * 2) = 2} ∪ {N | N % 2 = 1} ∪ {4} := by
  rintro N ⟨p, q, hp, hq, rfl, hc⟩
  have hc0 : p % 4 / 3 = q % 4 / 3 := Fin.mk.inj_iff.mp hc
  have hc' : p % 60 % 4 / 3 = q % 60 % 4 / 3 := by
    rw [Nat.mod_mod_of_dvd _ (by norm_num), Nat.mod_mod_of_dvd _ (by norm_num)]; exact hc0
  have key := res_col2 _ (Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num))) _ (Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
    (ok60_of_prime hp) (ok60_of_prime hq) hc'
  have fp := prime_res60 hp
  have fq := prime_res60 hq
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  clear hc hc0 hc' hp hq
  omega

theorem evenCount_monoSums_col2_le (Z : ℕ) : evenCount (monoSums col2) Z ≤ 1 * (Z / (2 * 2)) + 2 := by
  calc evenCount (monoSums col2) Z
      ≤ evenCount ({N | N % (2 * 2) = 2} ∪ {N | N % 2 = 1} ∪ {4}) Z := evenCount_mono monoSums_col2_subset Z
    _ ≤ evenCount {N | N % (2 * 2) = 2} Z + evenCount {N | N % 2 = 1} Z + evenCount {4} Z :=
        (evenCount_union_le _ _ _).trans (by gcongr; exact evenCount_union_le _ _ _)
    _ ≤ (Z / (2 * 2) + 1) + 0 + 1 := by
        gcongr
        · exact evenCount_mod_le 2 2 (by norm_num) Z
        · exact (evenCount_odd Z).le
        · exact (evenCount_finite_le (Set.finite_singleton 4) Z).trans (by simp)
    _ = 1 * (Z / (2 * 2)) + 2 := by ring

/-- **`θ₂ ≤ 1/2`.** -/
theorem theta2_le_half {δ : ℝ} (hδ : 1 / 2 < δ) : ¬ LowerEvenDensityGe (monoSums col2) δ :=
  not_lowerEvenDensityGe_of_count_le_mul 2 1 2 (by norm_num) evenCount_monoSums_col2_le
    (by norm_num at hδ ⊢; linarith)

/-! ## Four colours -/

/-- Four colours: `p mod 4` and whether `p ≡ 2 mod 3`. -/
def col4 : PrimeColouring 4 := fun p => ⟨2 * (p % 4 / 3) + p % 3 / 2, by omega⟩

set_option maxRecDepth 100000 in
theorem res_col4 : ∀ a ∈ Finset.range 60, ∀ b ∈ Finset.range 60, OK60 a → OK60 b →
    2 * (a % 4 / 3) + a % 3 / 2 = 2 * (b % 4 / 3) + b % 3 / 2 →
    ((a + b) % 12 = 2 ∨ (a + b) % 12 = 10) ∨ (a + b) % 2 = 1 ∨ (a = b ∧ (a = 2 ∨ a = 3 ∨ a = 5)) := by
  decide

theorem monoSums_col4_subset :
    monoSums col4 ⊆ {N | N % (2 * 6) = 2} ∪ {N | N % (2 * 6) = 10} ∪ {N | N % 2 = 1} ∪ {4, 6, 10} := by
  rintro N ⟨p, q, hp, hq, rfl, hc⟩
  have hc0 : 2 * (p % 4 / 3) + p % 3 / 2 = 2 * (q % 4 / 3) + q % 3 / 2 := Fin.mk.inj_iff.mp hc
  have hc' : 2 * (p % 60 % 4 / 3) + p % 60 % 3 / 2 = 2 * (q % 60 % 4 / 3) + q % 60 % 3 / 2 := by
    simp only [Nat.mod_mod_of_dvd _ (show 4 ∣ 60 by norm_num),
      Nat.mod_mod_of_dvd _ (show 3 ∣ 60 by norm_num)]; exact hc0
  have key := res_col4 _ (Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num))) _ (Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
    (ok60_of_prime hp) (ok60_of_prime hq) hc'
  have fp := prime_res60 hp
  have fq := prime_res60 hq
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  clear hc hc0 hc' hp hq
  omega

theorem evenCount_monoSums_col4_le (Z : ℕ) : evenCount (monoSums col4) Z ≤ 2 * (Z / (2 * 6)) + 5 := by
  calc evenCount (monoSums col4) Z
      ≤ evenCount ({N | N % (2 * 6) = 2} ∪ {N | N % (2 * 6) = 10} ∪ {N | N % 2 = 1} ∪ {4, 6, 10}) Z :=
        evenCount_mono monoSums_col4_subset Z
    _ ≤ evenCount {N | N % (2 * 6) = 2} Z + evenCount {N | N % (2 * 6) = 10} Z +
          evenCount {N | N % 2 = 1} Z + evenCount {4, 6, 10} Z := by
        refine (evenCount_union_le _ _ _).trans ?_
        gcongr
        refine (evenCount_union_le _ _ _).trans ?_
        gcongr
        exact evenCount_union_le _ _ _
    _ ≤ (Z / (2 * 6) + 1) + (Z / (2 * 6) + 1) + 0 + 3 := by
        gcongr
        · exact evenCount_mod_le 6 2 (by norm_num) Z
        · exact evenCount_mod_le 6 10 (by norm_num) Z
        · exact (evenCount_odd Z).le
        · exact (evenCount_finite_le (Set.toFinite {4, 6, 10}) Z).trans (by
            simp only [Set.Finite.toFinset_insert, Set.Finite.toFinset_singleton]
            exact card_le_three)
    _ = 2 * (Z / (2 * 6)) + 5 := by ring

/-- **`θ_k ≤ 1/3` for every `k ≥ 4`.** -/
theorem thetaK_le_third {k : ℕ} (hk : 4 ≤ k) {δ : ℝ} (hδ : 1 / 3 < δ) :
    ¬ LowerEvenDensityGe (monoSums (liftCol hk col4)) δ := by
  rw [monoSums_liftCol]
  exact not_lowerEvenDensityGe_of_count_le_mul 6 2 5 (by norm_num) evenCount_monoSums_col4_le
    (by norm_num at hδ ⊢; linarith)

/-! ## Eight colours -/

/-- Eight colours: `p mod 4`, whether `p ≡ 2 mod 3`, and whether `p mod 5 ∈ {3, 4}`. -/
def col8 : PrimeColouring 8 := fun p => ⟨4 * (p % 4 / 3) + 2 * (p % 3 / 2) + p % 5 / 3, by omega⟩

/-- The eight even residues mod `60` that are `2 mod 4` and prime to `15`. -/
def res60 : Finset ℕ := {2, 14, 22, 26, 34, 38, 46, 58}

set_option maxRecDepth 100000 in
theorem res_col8 : ∀ a ∈ Finset.range 60, ∀ b ∈ Finset.range 60, OK60 a → OK60 b →
    4 * (a % 4 / 3) + 2 * (a % 3 / 2) + a % 5 / 3 = 4 * (b % 4 / 3) + 2 * (b % 3 / 2) + b % 5 / 3 →
    (a + b) % 60 ∈ res60 ∨ (a + b) % 2 = 1 ∨ (a = b ∧ (a = 2 ∨ a = 3 ∨ a = 5)) := by
  decide

theorem monoSums_col8_subset :
    monoSums col8 ⊆ {N | N % (2 * 30) ∈ res60} ∪ {N | N % 2 = 1} ∪ {4, 6, 10} := by
  rintro N ⟨p, q, hp, hq, rfl, hc⟩
  have hc0 : 4 * (p % 4 / 3) + 2 * (p % 3 / 2) + p % 5 / 3 =
      4 * (q % 4 / 3) + 2 * (q % 3 / 2) + q % 5 / 3 := Fin.mk.inj_iff.mp hc
  have hc' : 4 * (p % 60 % 4 / 3) + 2 * (p % 60 % 3 / 2) + p % 60 % 5 / 3 =
      4 * (q % 60 % 4 / 3) + 2 * (q % 60 % 3 / 2) + q % 60 % 5 / 3 := by
    simp only [Nat.mod_mod_of_dvd _ (show 4 ∣ 60 by norm_num),
      Nat.mod_mod_of_dvd _ (show 3 ∣ 60 by norm_num), Nat.mod_mod_of_dvd _ (show 5 ∣ 60 by norm_num)]
    exact hc0
  have key := res_col8 _ (Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num))) _ (Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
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

theorem evenCount_res60_le (Z : ℕ) : evenCount {N | N % (2 * 30) ∈ res60} Z ≤ 8 * (Z / (2 * 30) + 1) := by
  have h : {N | N % (2 * 30) ∈ res60} = ⋃ r ∈ res60, {N | N % (2 * 30) = r} := by
    ext N; simp
  have key : ∀ s : Finset ℕ, evenCount (⋃ r ∈ s, {N | N % (2 * 30) = r}) Z ≤ s.card * (Z / (2 * 30) + 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [evenCount]
    | insert r s hr ih =>
      rw [Finset.set_biUnion_insert, card_insert_of_notMem hr]
      calc _ ≤ evenCount {N | N % (2 * 30) = r} Z + evenCount (⋃ r ∈ s, {N | N % (2 * 30) = r}) Z :=
            evenCount_union_le _ _ _
        _ ≤ (Z / (2 * 30) + 1) + s.card * (Z / (2 * 30) + 1) :=
            add_le_add (evenCount_mod_le 30 r (by norm_num) Z) ih
        _ = (s.card + 1) * (Z / (2 * 30) + 1) := by ring
  rw [h]
  exact (key res60).trans (by simp [res60])

theorem evenCount_monoSums_col8_le (Z : ℕ) : evenCount (monoSums col8) Z ≤ 8 * (Z / (2 * 30)) + 11 := by
  calc evenCount (monoSums col8) Z
      ≤ evenCount ({N | N % (2 * 30) ∈ res60} ∪ {N | N % 2 = 1} ∪ {4, 6, 10}) Z :=
        evenCount_mono monoSums_col8_subset Z
    _ ≤ evenCount {N | N % (2 * 30) ∈ res60} Z + evenCount {N | N % 2 = 1} Z + evenCount {4, 6, 10} Z :=
        (evenCount_union_le _ _ _).trans (by gcongr; exact evenCount_union_le _ _ _)
    _ ≤ 8 * (Z / (2 * 30) + 1) + 0 + 3 := by
        gcongr
        · exact evenCount_res60_le Z
        · exact (evenCount_odd Z).le
        · exact (evenCount_finite_le (Set.toFinite {4, 6, 10}) Z).trans (by
            simp only [Set.Finite.toFinset_insert, Set.Finite.toFinset_singleton]
            exact card_le_three)
    _ = 8 * (Z / (2 * 30)) + 11 := by ring

/-- **`θ_k ≤ 4/15` for every `k ≥ 8`.** -/
theorem thetaK_le_four_fifteenths {k : ℕ} (hk : 8 ≤ k) {δ : ℝ} (hδ : 4 / 15 < δ) :
    ¬ LowerEvenDensityGe (monoSums (liftCol hk col8)) δ := by
  rw [monoSums_liftCol]
  exact not_lowerEvenDensityGe_of_count_le_mul 30 8 11 (by norm_num) evenCount_monoSums_col8_le
    (by norm_num at hδ ⊢; linarith)

end RamseyGoldbach
