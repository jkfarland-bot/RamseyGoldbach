module

public import Mathlib

@[expose] public section

/-!
# The definitions of the main statement

The definitions that the three main theorems use, in the same order as in `Challenge.lean`, which has to repeat
them because Palomar compiles it on its own. Keep the two files in the same order: Lean names the auxiliary
proofs of numerals by their first use in a file, and Comparator compares those names.
-/

namespace RamseyGoldbach

open Finset Real

/-- A `k`-colouring of the primes (values at non-primes are ignored). -/
abbrev PrimeColouring (k : ℕ) := ℕ → Fin k

variable {k : ℕ}

/-- The union of the monochromatic sumsets, `⋃ᵢ (Cᵢ + Cᵢ)`. -/
def monoSums (col : PrimeColouring k) : Set ℕ :=
  {N | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N ∧ col p = col q}

/-- The sumset `Cᵢ + Cᵢ` of one colour class. -/
def classSums (col : PrimeColouring k) (i : Fin k) : Set ℕ :=
  {N | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N ∧ col p = i ∧ col q = i}

/-- Number of ordered pairs of primes `(p, N - p)` of the same colour. -/
def rMono (col : PrimeColouring k) (N : ℕ) : ℕ :=
  #{p ∈ range (N + 1) | p.Prime ∧ (N - p).Prime ∧ col p = col (N - p)}

/-- The number of even `N ≤ Z` that lie in `S`. -/
noncomputable def evenCount (S : Set ℕ) (Z : ℕ) : ℕ :=
  open Classical in #{N ∈ range (Z + 1) | Even N ∧ N ∈ S}

/-- `S` has lower density at least `δ` *among the even numbers*. -/
def LowerEvenDensityGe (S : Set ℕ) (δ : ℝ) : Prop :=
  ∀ ε > 0, ∃ Z₀ : ℕ, ∀ Z ≥ Z₀, (δ - ε) * ((Z : ℝ) / 2) ≤ evenCount S Z

/-- **Main Theorem** (`NOTE_THETA3_v1_1` §1) with gain `γ`: for every `δ' ∈ (0, 3/100]` there are `c > 0` and `Z₀`
such that for every 3-colouring of the primes and every `Z ≥ Z₀`, at least `(1/3 + γ - δ') · Z/2` even `N ≤ Z` have
`r_mono(N) ≥ c N / log² N`. -/
def MainTheorem (γ : ℝ) : Prop :=
  ∀ δ' : ℝ, 0 < δ' → δ' ≤ 3 / 100 → ∃ c : ℝ, 0 < c ∧ ∃ Z₀ : ℕ, ∀ col : PrimeColouring 3, ∀ Z : ℕ, Z₀ ≤ Z →
    (1 / 3 + γ - δ') * ((Z : ℝ) / 2) ≤
      (#((range (Z + 1)).filter (fun N : ℕ => Even N ∧ c * (N : ℝ) / Real.log (N : ℝ) ^ 2 ≤ (rMono col N : ℝ))) : ℝ)

/-- **Union form** (Corollary 1): for every 3-colouring of the primes, `⋃ (Cᵢ + Cᵢ)` has lower density at least
`1/3 + γ` among the even numbers. -/
def UnionForm (γ : ℝ) : Prop :=
  ∀ col : PrimeColouring 3, LowerEvenDensityGe (monoSums col) (1 / 3 + γ)

/-- `Π(L) = ∏_{3 ≤ l ≤ L, l prime} (1 - 2/l)`. -/
noncomputable def PiL (L : ℕ) : ℝ := ∏ l ∈ (Finset.Icc 3 L).filter Nat.Prime, (1 - 2 / (l : ℝ))

/-- `c' = 2.5 · 10⁻⁴`, the gain of the weak sparse Kneser theorem (Theorem W) as proved in Lean.
(The note used `1.5 · 10⁻⁶`; the Lean proof of Theorem W checks the gain piecewise in `μ`.) -/
noncomputable def cPrime : ℝ := 2.5e-4

/-- `L₁ = 10¹⁶`: the primes `≤ L₁` go into `W`, the primes `> L₁` are "large". (The note used
`1.86 · 10²³`, forced by its fill step, which the Lean proof does not use.) -/
def L1 : ℕ := 10000000000000000

/-- `γ_R = (9/20) Π(L₁) c'`, the gain proved in Lean (about `6.9 · 10⁻⁸`, see `docs/GAIN.md`). -/
noncomputable def gammaR : ℝ := PiL L1 * cPrime * 9 / 20

end RamseyGoldbach
