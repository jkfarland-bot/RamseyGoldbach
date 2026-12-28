/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.TRMaj2

@[expose] public section

/-!
# Lemma TR: the constants

`TRPar` collects the numbers of the iteration (levels `i = 0, 1, …`) and the inequalities between
them that the proof uses. Nothing here depends on `X`, `W` or the colouring. The stability and
goodness thresholds are fixed absolute numbers: `εS = 1/1000`, `εG = 10⁻⁶`.
-/

namespace RamseyGoldbach.TR

open Finset Real Kernel

/-- Stability threshold of Step 4. -/
noncomputable def εS : ℝ := 1 / 1000

/-- Goodness threshold of Step 5. -/
noncomputable def εG : ℝ := 1 / 10 ^ 6

/-- The constants of Lemma TR. -/
structure TRPar where
  δ : ℝ
  ε₀ : ℝ
  C : ℝ
  ζ : ℝ
  τf : ℕ → ℝ
  I : ℕ
  d : ℕ → ℕ
  nB : ℕ → ℕ
  nD : ℕ → ℕ
  A : ℕ → ℝ
  τ : ℕ → ℝ
  ρ : ℕ → ℝ
  h : ℕ → ℝ
  κ : ℕ → ℝ
  hδ0 : 0 < δ
  hδ1 : δ ≤ 1 / 100
  hε₀ : 0 < ε₀
  hC : 0 ≤ C
  hτf : ∀ K, 0 < τf K
  hI : 0 < I
  hζ : 0 ≤ ζ
  hd0 : d 0 = 0
  hd : ∀ i, d (i + 1) = d i + ⌊192 * π * C / κ i ^ 4⌋₊
  hnB : ∀ i, 0 < nB i
  hnD : ∀ i, 0 < nD i
  hA : ∀ i, 0 ≤ A i
  hτ0 : ∀ i, 0 < τ i
  hτ1 : ∀ i, τ i ≤ 1
  hτ2 : ∀ i, 2 * τ (i + 1) ≤ τ i
  hρ : ∀ i, 0 ≤ ρ i
  hh : ∀ i, 0 < h i
  hκ0 : ∀ i, 0 < κ i
  hκ1 : ∀ i, κ i ≤ 1
  htail : ∀ i ≤ I, 96 * τ i / (δ * muL (d i) (A i) (nB i)) ≤ δ
  hZ : ∀ i < I,
    exp (π * A i * d i * ρ (i + 1)) * (480 * τ (i + 1) / (τ i * muL (d (i + 1)) (A (i + 1)) (nB (i + 1)) ^ 2)) +
      (exp (π * A i * d i * ρ (i + 1)) - 1) +
      exp (π * A i * d i / 2) * (72 * exp (-A (i + 1) * ρ (i + 1) ^ 2) /
        muL (d (i + 1)) (A (i + 1)) (nB (i + 1)) ^ 2) ≤ ζ
  hpig : 4 / I + 8 * ζ ≤ δ * εG * ε₀ / 3
  hU : ∀ i ≤ I, 2 * (4 * π * ρ (i + 1) +
      4 * (72 * exp (-A (i + 1) * ρ (i + 1) ^ 2) / muL (d (i + 1)) (A (i + 1)) (nB (i + 1)) ^ 2) +
      24 * κ i * τ (i + 1) / muL (d (i + 1)) (A (i + 1)) (nB (i + 1))) ≤ κ i
  hst1 : ∀ i ≤ I, 4 * ((nD i ^ d i : ℕ) : ℝ) * h i / τ i ≤ εS
  hst2 : ∀ i ≤ I, 4 * π * A i * d i / nD i ≤ εS
  hTR2 : ∀ i ≤ I, 24 * κ i * C ≤ δ * (τf (nD i ^ d i) * h i / (96 * (nD i ^ d i : ℕ))) ^ 2

namespace TRPar

variable (p : TRPar)

/-- `μ_i`. -/
noncomputable def μ (i : ℕ) : ℝ := muL (p.d i) (p.A i) (p.nB i)

/-- `Q_{0,i} = n_D^{d_i}`, the bound for the cofactor `k₀`. -/
def Q0 (i : ℕ) : ℕ := p.nD i ^ p.d i

/-- `c_{*,i} = τ(Q_{0,i}) h_i / (96 Q_{0,i})`. -/
noncomputable def cstar (i : ℕ) : ℝ := p.τf (p.Q0 i) * p.h i / (96 * p.Q0 i)

theorem μ_pos (i : ℕ) : 0 < p.μ i := muL_pos _ _ (p.hnB i)

theorem Q0_pos (i : ℕ) : 0 < p.Q0 i := pow_pos (p.hnD i) _

theorem cstar_pos (i : ℕ) : 0 < p.cstar i := by
  unfold cstar
  have := p.hτf (p.Q0 i); have := p.hh i
  have : (0 : ℝ) < p.Q0 i := by exact_mod_cast p.Q0_pos i
  positivity

theorem τ_anti {i j : ℕ} (hij : i ≤ j) : p.τ j ≤ p.τ i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => have := p.hτ2 j; have := p.hτ0 (j + 1); linarith

end TRPar

end RamseyGoldbach.TR
