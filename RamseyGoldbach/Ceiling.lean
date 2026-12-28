module

public import RamseyGoldbach.Basic

@[expose] public section

/-!
# The ceiling `θ₃ ≤ 1/2`

Colour `p` by `p mod 4` (the prime `2` gets the third colour). Two primes of the same colour sum to
`2 mod 4`, except `2 + 2 = 4`. So the union of the monochromatic sumsets has density at most `1/2` among the even
numbers, and no theorem of the form "every 3-colouring covers lower density `δ`" can hold with `δ > 1/2`.
This is the upper bound `θ₃ ≤ 1/2` of `NOTE_THETA3_v1_1` §1.
-/

namespace RamseyGoldbach

/-- The colouring by `p mod 4`: colour `0` for `p ≡ 1`, colour `1` for `p ≡ 3`, colour `2` otherwise. -/
def colMod4 : PrimeColouring 3 := fun p => if p % 4 = 1 then 0 else if p % 4 = 3 then 1 else 2

theorem prime_mod4 {p : ℕ} (hp : p.Prime) : p % 4 = 1 ∨ p % 4 = 3 ∨ p = 2 := by
  rcases hp.eq_two_or_odd' with h | h
  · exact Or.inr (Or.inr h)
  · obtain ⟨j, rfl⟩ := h; omega

theorem monoSums_colMod4_subset : monoSums colMod4 ⊆ {N | N % 4 = 2} ∪ {4} := by
  rintro N ⟨p, q, hp, hq, rfl, hc⟩
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  rcases prime_mod4 hp with h1 | h1 | h1 <;> rcases prime_mod4 hq with h2 | h2 | h2 <;>
    simp_all [colMod4] <;> omega

theorem evenCount_monoSums_colMod4_le (Z : ℕ) : evenCount (monoSums colMod4) Z ≤ Z / (2 * 2) + 2 := by
  calc evenCount (monoSums colMod4) Z ≤ evenCount ({N | N % (2 * 2) = 2} ∪ {4}) Z :=
        evenCount_mono monoSums_colMod4_subset Z
    _ ≤ evenCount {N | N % (2 * 2) = 2} Z + evenCount {4} Z := evenCount_union_le _ _ _
    _ ≤ (Z / (2 * 2) + 1) + 1 := by
        gcongr
        · exact evenCount_mod_le 2 2 Z
        · exact (evenCount_finite_le (Set.finite_singleton 4) Z).trans (by simp)

/-- **Ceiling.** There is a 3-colouring of the primes whose union of monochromatic sumsets does not have lower
density `δ` among the even numbers, for any `δ > 1/2`. Hence `θ₃ ≤ 1/2`. -/
theorem theta3_le_half {δ : ℝ} (hδ : 1 / 2 < δ) : ¬ LowerEvenDensityGe (monoSums colMod4) δ :=
  not_lowerEvenDensityGe_of_count_le 2 2 (by norm_num) evenCount_monoSums_colMod4_le
    (by norm_num at hδ ⊢; linarith)

end RamseyGoldbach
