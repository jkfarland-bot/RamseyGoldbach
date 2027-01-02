module

public import Mathlib

@[expose] public section

/-!
# The 3-colour Ramsey–Goldbach theorem

A *3-colouring of the primes* is any map `col : ℕ → Fin 3` (only its values on primes matter). For such a
colouring, `rMono col N` counts the primes `p ≤ N` with `N - p` prime and `col p = col (N - p)`, the
monochromatic Goldbach representations of `N`, and `monoSums col` is the set of `N = p + q` with `p, q` prime of
the same colour: the union of the sumsets `Cᵢ + Cᵢ` of the colour classes.

`Π(L) = ∏_{3 ≤ l ≤ L prime} (1 - 2/l)` and `γ_R = Π(10¹⁶) · 2.5·10⁻⁴ · 9/20`.

* `targetR_unconditional`: for every `δ' ∈ (0, 3/100]` there are `c > 0` and `Z₀` such that for every
  3-colouring and every `Z ≥ Z₀`, at least `(1/3 + γ_R - δ') · Z/2` even numbers `N ≤ Z` have at least
  `c N / log² N` monochromatic representations.
* `unionForm_gammaR`: for every 3-colouring, `⋃ᵢ (Cᵢ + Cᵢ)` has lower density at least `1/3 + γ_R` among the even
  numbers.
* `gammaR_lower`: `γ_R ≥ 10⁻¹³` (numerically `γ_R ≥ 6.889 · 10⁻⁸`, not claimed here).

For comparison, `1/2` cannot be replaced by anything larger: colouring the primes by their residue mod 4 leaves
`⋃ᵢ (Cᵢ + Cᵢ)` of density at most `1/2` among the even numbers.
-/

namespace RamseyGoldbach

open Finset Real

/-- A `k`-colouring of the primes. -/
abbrev PrimeColouring (k : ℕ) := ℕ → Fin k

variable {k : ℕ}

/-- The union `⋃ᵢ (Cᵢ + Cᵢ)`. -/
def monoSums (col : PrimeColouring k) : Set ℕ :=
  {N | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N ∧ col p = col q}

/-- The sumset `Cᵢ + Cᵢ` of one colour class. -/
def classSums (col : PrimeColouring k) (i : Fin k) : Set ℕ :=
  {N | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N ∧ col p = i ∧ col q = i}

/-- The number of monochromatic representations `N = p + (N - p)`. -/
def rMono (col : PrimeColouring k) (N : ℕ) : ℕ :=
  #{p ∈ range (N + 1) | p.Prime ∧ (N - p).Prime ∧ col p = col (N - p)}

/-- The number of even `N ≤ Z` in `S`. -/
noncomputable def evenCount (S : Set ℕ) (Z : ℕ) : ℕ :=
  open Classical in #{N ∈ range (Z + 1) | Even N ∧ N ∈ S}

/-- `S` has lower density at least `δ` among the even numbers. -/
def LowerEvenDensityGe (S : Set ℕ) (δ : ℝ) : Prop :=
  ∀ ε > 0, ∃ Z₀ : ℕ, ∀ Z ≥ Z₀, (δ - ε) * ((Z : ℝ) / 2) ≤ evenCount S Z

/-- The counting form of the theorem with gain `γ`. -/
def MainTheorem (γ : ℝ) : Prop :=
  ∀ δ' : ℝ, 0 < δ' → δ' ≤ 3 / 100 → ∃ c : ℝ, 0 < c ∧ ∃ Z₀ : ℕ, ∀ col : PrimeColouring 3, ∀ Z : ℕ, Z₀ ≤ Z →
    (1 / 3 + γ - δ') * ((Z : ℝ) / 2) ≤
      (#((range (Z + 1)).filter (fun N : ℕ => Even N ∧ c * (N : ℝ) / Real.log (N : ℝ) ^ 2 ≤ (rMono col N : ℝ))) : ℝ)

/-- The union form with gain `γ`. -/
def UnionForm (γ : ℝ) : Prop :=
  ∀ col : PrimeColouring 3, LowerEvenDensityGe (monoSums col) (1 / 3 + γ)

/-- `Π(L) = ∏_{3 ≤ l ≤ L prime} (1 - 2/l)`. -/
noncomputable def PiL (L : ℕ) : ℝ := ∏ l ∈ (Finset.Icc 3 L).filter Nat.Prime, (1 - 2 / (l : ℝ))

/-- `c' = 2.5 · 10⁻⁴`. -/
noncomputable def cPrime : ℝ := 2.5e-4

/-- `L₁ = 10¹⁶`. -/
def L1 : ℕ := 10000000000000000

/-- `γ_R = Π(10¹⁶) · c' · 9/20`. -/
noncomputable def gammaR : ℝ := PiL L1 * cPrime * 9 / 20

/-- **The 3-colour Ramsey–Goldbach theorem**, counting form. -/
theorem targetR_unconditional : MainTheorem gammaR := by
  sorry

/-- **The 3-colour Ramsey–Goldbach theorem**, union form. -/
theorem unionForm_gammaR : UnionForm gammaR := by
  sorry

/-- The gain is positive. -/
theorem gammaR_lower : 1 / 10 ^ 13 ≤ gammaR := by
  sorry

end RamseyGoldbach
