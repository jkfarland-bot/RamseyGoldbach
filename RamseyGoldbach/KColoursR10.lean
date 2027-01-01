module

public import RamseyGoldbach.KColoursR6

@[expose] public section

/-!
# Non-tree colourings: `θ_k ≤ 11/42` (`k ≥ 10`) and `θ_k ≤ 17/70` (`k ≥ 14`)

AI disclosure: written by Claude (Anthropic).

Rules R10 and R14 of `lb/LC/RESULT.md` (Claim 3; refereed in `lb/VL/REPORT.md` §6). Let
`half₅(u) = [u mod 5 ∉ {1,2}]`, `QR₇ = {1,2,4}`, and let `tri(u)` be `A` if `u mod 5 ∈ {1,3}`, `B` if
`u mod 5 = 2` or (`u mod 5 = 4` and `u mod 7 ∈ QR₇`), and `C` otherwise.

* R10 (10 colours): `(u mod 4, u mod 3, half₅(u) if u ≢ 1 mod 3 else tri(u))`.
* R14 (14 colours): `(u mod 4, u mod 3, (half₅(u), [u mod 7 ∉ QR₇]) if u ≢ 1 mod 3 else tri(u))`.

(The branch test `u ≢ 1 mod 3` instead of `u ≡ 2 mod 3` only moves the prime `3`; for R14 this choice
of colour for `3` keeps the sums `3 + p` inside the hit set.) Every monochromatic sum of two odd primes,
apart from `6, 10, 14` (and `4 = 2 + 2`), lies in `55` (R10) resp. `51` (R14) of the `210` even classes
mod `420`: shares `55/210 = 11/42` and `51/210 = 17/70` (`thetaK_le_eleven_over_42`,
`thetaK_le_seventeen_over_70`). The residue check is done by `decide +kernel` as in `KColoursR6.lean`.
-/

namespace RamseyGoldbach

open Finset

/-- The three-colour rule `tri` on `F₅^* × F₇^*`: `0` if `a mod 5 ∈ {1,3}`; `1` if `a mod 5 = 2`, or
`a mod 5 = 4` and `a mod 7 ∈ {1,2,4}`; `2` otherwise. -/
def triCol (a : ℕ) : ℕ :=
  if a % 5 = 1 ∨ a % 5 = 3 then 0
  else if a % 5 = 2 ∨ (a % 5 = 4 ∧ (a % 7 = 1 ∨ a % 7 = 2 ∨ a % 7 = 4)) then 1 else 2

/-- The half-system mod `5`: `0` if `a mod 5 ∈ {1,2}`, else `1`. -/
def half5 (a : ℕ) : ℕ := if a % 5 = 1 ∨ a % 5 = 2 then 0 else 1

/-- `[a mod 7 ∉ {1,2,4}]`. -/
def nqr7 (a : ℕ) : ℕ := if a % 7 = 1 ∨ a % 7 = 2 ∨ a % 7 = 4 then 0 else 1

/-- The R10 colour as a natural number `< 10`. -/
def r10Val (a : ℕ) : ℕ := 5 * (a % 4 / 3) + (if a % 3 = 1 then 2 + triCol a else half5 a)

/-- The R14 colour as a natural number `< 14`. -/
def r14Val (a : ℕ) : ℕ := 7 * (a % 4 / 3) + (if a % 3 = 1 then 4 + triCol a else 2 * half5 a + nqr7 a)

theorem triCol_lt (a : ℕ) : triCol a < 3 := by unfold triCol; split_ifs <;> omega
theorem half5_lt (a : ℕ) : half5 a < 2 := by unfold half5; split_ifs <;> omega
theorem nqr7_lt (a : ℕ) : nqr7 a < 2 := by unfold nqr7; split_ifs <;> omega

theorem r10Val_lt (a : ℕ) : r10Val a < 10 := by
  have := triCol_lt a; have := half5_lt a; unfold r10Val; split_ifs <;> omega

theorem r14Val_lt (a : ℕ) : r14Val a < 14 := by
  have := triCol_lt a; have := half5_lt a; have := nqr7_lt a; unfold r14Val; split_ifs <;> omega

theorem r10Val_mod (a : ℕ) : r10Val (a % 420) = r10Val a := by
  simp only [r10Val, triCol, half5, Nat.mod_mod_of_dvd _ (show 4 ∣ 420 by norm_num),
    Nat.mod_mod_of_dvd _ (show 3 ∣ 420 by norm_num), Nat.mod_mod_of_dvd _ (show 5 ∣ 420 by norm_num),
    Nat.mod_mod_of_dvd _ (show 7 ∣ 420 by norm_num)]

theorem r14Val_mod (a : ℕ) : r14Val (a % 420) = r14Val a := by
  simp only [r14Val, triCol, half5, nqr7, Nat.mod_mod_of_dvd _ (show 4 ∣ 420 by norm_num),
    Nat.mod_mod_of_dvd _ (show 3 ∣ 420 by norm_num), Nat.mod_mod_of_dvd _ (show 5 ∣ 420 by norm_num),
    Nat.mod_mod_of_dvd _ (show 7 ∣ 420 by norm_num)]

/-- Rule R10: ten colours. -/
def col10 : PrimeColouring 10 := fun p => ⟨r10Val p, r10Val_lt p⟩

/-- Rule R14: fourteen colours. -/
def col14 : PrimeColouring 14 := fun p => ⟨r14Val p, r14Val_lt p⟩

/-- The `55` even residues mod `420` hit by R10. -/
def res420R10 : Finset ℕ := {2, 14, 22, 26, 34, 38, 46, 58, 62, 74, 82, 86, 94, 106, 118, 122, 134,
  142, 146, 154, 158, 166, 178, 182, 194, 202, 206, 214, 218, 226, 238, 242, 254, 262, 266, 274, 278,
  286, 298, 302, 314, 322, 326, 334, 338, 346, 358, 362, 374, 382, 386, 394, 398, 406, 418}

/-- The `51` even residues mod `420` hit by R14. -/
def res420R14 : Finset ℕ := {2, 14, 22, 26, 34, 38, 46, 58, 62, 74, 82, 86, 94, 106, 118, 122, 134,
  142, 146, 158, 166, 178, 182, 194, 202, 206, 214, 218, 226, 242, 254, 262, 266, 274, 278, 286, 298,
  302, 314, 326, 334, 338, 346, 358, 362, 374, 382, 386, 394, 398, 418}

set_option maxRecDepth 100000 in
theorem res_col10 : ∀ a ∈ (Finset.range 420).filter OK420, ∀ b ∈ (Finset.range 420).filter OK420,
    r10Val a = r10Val b →
    (a + b) % 420 ∈ res420R10 ∨ (a + b) % 2 = 1 ∨ (a = b ∧ (a = 2 ∨ a = 3 ∨ a = 5 ∨ a = 7)) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem res_col14 : ∀ a ∈ (Finset.range 420).filter OK420, ∀ b ∈ (Finset.range 420).filter OK420,
    r14Val a = r14Val b →
    (a + b) % 420 ∈ res420R14 ∨ (a + b) % 2 = 1 ∨ (a = b ∧ (a = 2 ∨ a = 3 ∨ a = 5 ∨ a = 7)) := by
  decide +kernel

/-- A residue-level inclusion mod `420` gives the inclusion of `monoSums`. -/
theorem monoSums_subset_of_res420 {k : ℕ} (col : PrimeColouring k) (v : ℕ → ℕ) (s : Finset ℕ)
    (hv : ∀ p, (col p : ℕ) = v p) (hmod : ∀ a, v (a % 420) = v a)
    (hres : ∀ a ∈ (Finset.range 420).filter OK420, ∀ b ∈ (Finset.range 420).filter OK420,
      v a = v b → (a + b) % 420 ∈ s ∨ (a + b) % 2 = 1 ∨ (a = b ∧ (a = 2 ∨ a = 3 ∨ a = 5 ∨ a = 7))) :
    monoSums col ⊆ {N | N % (2 * 210) ∈ s} ∪ {N | N % 2 = 1} ∪ {4, 6, 10, 14} := by
  rintro N ⟨p, q, hp, hq, rfl, hc⟩
  have hc0 : v (p % 420) = v (q % 420) := by
    rw [hmod, hmod, ← hv, ← hv, hc]
  have key := hres _
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)), ok420_of_prime hp⟩) _
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)), ok420_of_prime hq⟩) hc0
  have fp := prime_res60 hp
  have fq := prime_res60 hq
  have fp7 := prime_mod7 hp
  have fq7 := prime_mod7 hq
  have hadd : (p % 420 + q % 420) % 420 = (p + q) % (2 * 210) := by rw [← Nat.add_mod]
  rw [hadd] at key
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases key with h | h | h
  · exact Or.inl (Or.inl h)
  · left; right; clear hc hc0 hp hq; omega
  · right; clear hc hc0 hp hq; omega

theorem evenCount_res420_le (s : Finset ℕ) (Z : ℕ) :
    evenCount ({N | N % (2 * 210) ∈ s} ∪ {N | N % 2 = 1} ∪ {4, 6, 10, 14}) Z ≤
      s.card * (Z / (2 * 210)) + (s.card + 4) := by
  calc evenCount ({N | N % (2 * 210) ∈ s} ∪ {N | N % 2 = 1} ∪ {4, 6, 10, 14}) Z
      ≤ evenCount {N | N % (2 * 210) ∈ s} Z + evenCount {N | N % 2 = 1} Z +
          evenCount {4, 6, 10, 14} Z :=
        (evenCount_union_le _ _ _).trans (by gcongr; exact evenCount_union_le _ _ _)
    _ ≤ s.card * (Z / (2 * 210) + 1) + 0 + 4 := by
        gcongr
        · exact evenCount_mod_mem_le 210 s Z
        · exact (evenCount_odd Z).le
        · exact (evenCount_finite_le (Set.toFinite {4, 6, 10, 14}) Z).trans (by
            simp only [Set.Finite.toFinset_insert, Set.Finite.toFinset_singleton]
            exact card_le_four)
    _ = s.card * (Z / (2 * 210)) + (s.card + 4) := by ring

theorem evenCount_monoSums_col10_le (Z : ℕ) :
    evenCount (monoSums col10) Z ≤ 55 * (Z / (2 * 210)) + 59 :=
  (evenCount_mono (monoSums_subset_of_res420 col10 r10Val res420R10 (fun _ => rfl) r10Val_mod
    res_col10) Z).trans ((evenCount_res420_le res420R10 Z).trans (by simp [res420R10]))

theorem evenCount_monoSums_col14_le (Z : ℕ) :
    evenCount (monoSums col14) Z ≤ 51 * (Z / (2 * 210)) + 55 :=
  (evenCount_mono (monoSums_subset_of_res420 col14 r14Val res420R14 (fun _ => rfl) r14Val_mod
    res_col14) Z).trans ((evenCount_res420_le res420R14 Z).trans (by simp [res420R14]))

/-- **`θ_k ≤ 11/42` for every `k ≥ 10`** (rule R10). -/
theorem thetaK_le_eleven_over_42 {k : ℕ} (hk : 10 ≤ k) {δ : ℝ} (hδ : 11 / 42 < δ) :
    ¬ LowerEvenDensityGe (monoSums (liftCol hk col10)) δ := by
  rw [monoSums_liftCol]
  exact not_lowerEvenDensityGe_of_count_le_mul 210 55 59 (by norm_num) evenCount_monoSums_col10_le
    (by norm_num at hδ ⊢; linarith)

/-- **`θ_k ≤ 17/70` for every `k ≥ 14`** (rule R14). -/
theorem thetaK_le_seventeen_over_70 {k : ℕ} (hk : 14 ≤ k) {δ : ℝ} (hδ : 17 / 70 < δ) :
    ¬ LowerEvenDensityGe (monoSums (liftCol hk col14)) δ := by
  rw [monoSums_liftCol]
  exact not_lowerEvenDensityGe_of_count_le_mul 210 51 55 (by norm_num) evenCount_monoSums_col14_le
    (by norm_num at hδ ⊢; linarith)

end RamseyGoldbach
