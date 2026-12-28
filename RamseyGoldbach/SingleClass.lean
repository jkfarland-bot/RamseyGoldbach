module

public import RamseyGoldbach.Basic

@[expose] public section

/-!
# The single-class form is false

Colour `p` by `p mod 3` (colour `0` for `p ≡ 1`, colour `1` for `p ≡ 2`, the prime `3` gets colour `2`). Then
`C₀ + C₀ ⊆ {N ≡ 2 mod 3}`, `C₁ + C₁ ⊆ {N ≡ 1 mod 3}` and `C₂ + C₂ = {6}`. So every single class has density
at most `1/3` among the even numbers, and "some class `Cᵢ + Cᵢ` has lower density `≥ 1/3 + γ`" is false for every
`γ > 0` (`NOTE_THETA3_v1_1` §1, "The single-class form is false"). The theorem of the project is about the
**union** of the sumsets.
-/

namespace RamseyGoldbach

/-- The colouring by `p mod 3`. -/
def colMod3 : PrimeColouring 3 := fun p => if p % 3 = 1 then 0 else if p % 3 = 2 then 1 else 2

theorem prime_mod3 {p : ℕ} (hp : p.Prime) : p % 3 = 1 ∨ p % 3 = 2 ∨ p = 3 := by
  rcases Nat.lt_or_ge (p % 3) 1 with h | h
  · right; right
    have h3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3).symm
  · omega

/-- Each class sumset lies in one residue class mod 6 among the even numbers, or is `{6}`. -/
theorem classSums_colMod3_subset (i : Fin 3) :
    classSums colMod3 i ∩ {N | Even N} ⊆ {N | N % (2 * 3) = 2} ∨
      classSums colMod3 i ∩ {N | Even N} ⊆ {N | N % (2 * 3) = 4} ∨
      classSums colMod3 i ⊆ {6} := by
  fin_cases i
  · left
    rintro N ⟨⟨p, q, hp, hq, rfl, h1, h2⟩, he⟩
    simp only [Set.mem_ofPred_eq, Nat.even_iff] at he ⊢
    rcases prime_mod3 hp with a | a | a <;> rcases prime_mod3 hq with b | b | b <;>
      simp_all [colMod3] <;> omega
  · right; left
    rintro N ⟨⟨p, q, hp, hq, rfl, h1, h2⟩, he⟩
    simp only [Set.mem_ofPred_eq, Nat.even_iff] at he ⊢
    rcases prime_mod3 hp with a | a | a <;> rcases prime_mod3 hq with b | b | b <;>
      simp_all [colMod3] <;> omega
  · right; right
    rintro N ⟨p, q, hp, hq, rfl, h1, h2⟩
    simp only [Set.mem_singleton_iff]
    rcases prime_mod3 hp with a | a | a <;> rcases prime_mod3 hq with b | b | b <;>
      simp_all [colMod3]

theorem evenCount_inter_even (S : Set ℕ) (Z : ℕ) : evenCount (S ∩ {N | Even N}) Z = evenCount S Z := by
  classical
  unfold evenCount
  congr 1
  ext N; simp only [Finset.mem_filter, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto

theorem evenCount_classSums_colMod3_le (i : Fin 3) (Z : ℕ) :
    evenCount (classSums colMod3 i) Z ≤ Z / (2 * 3) + 1 := by
  rcases classSums_colMod3_subset i with h | h | h
  · rw [← evenCount_inter_even]; exact (evenCount_mono h Z).trans (evenCount_mod_le 3 2 Z)
  · rw [← evenCount_inter_even]; exact (evenCount_mono h Z).trans (evenCount_mod_le 3 4 Z)
  · exact (evenCount_mono h Z).trans ((evenCount_finite_le (Set.finite_singleton 6) Z).trans (by simp))

/-- **The single-class statement fails.** For the colouring by `p mod 3`, no colour class `Cᵢ` has `Cᵢ + Cᵢ` of
lower density more than `1/3` among the even numbers. -/
theorem single_class_false (i : Fin 3) {γ : ℝ} (hγ : 0 < γ) :
    ¬ LowerEvenDensityGe (classSums colMod3 i) (1 / 3 + γ) :=
  not_lowerEvenDensityGe_of_count_le 3 1 (by norm_num) (evenCount_classSums_colMod3_le i)
    (by norm_num; linarith)

end RamseyGoldbach
