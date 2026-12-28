module

public import Mathlib

@[expose] public section

/-!
# Definitions for the Ramsey–Goldbach statement

The declarations appear in the same order as in `RamseyGoldbach/Basic.lean`, so that the auxiliary proofs Lean
generates for numerals get the same names, which Comparator compares.
-/

namespace RamseyGoldbach

open Finset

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

end RamseyGoldbach
