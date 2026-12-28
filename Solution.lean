module

public import RamseyGoldbach

@[expose] public section

/-!
# Proof of the advertised statements

`targetR_unconditional` is proved in `RamseyGoldbach/SiegelWalfisz.lean`; this file derives the union form and the
lower bound for `γ_R`, under the names `Challenge.lean` advertises, so Comparator can check that the statements
agree.
-/

namespace RamseyGoldbach

attribute [local irreducible] PiL L1

/-- **The 3-colour Ramsey–Goldbach theorem**, union form. -/
theorem unionForm_gammaR : UnionForm gammaR :=
  unionForm_of_mainTheorem targetR_unconditional

/-- The gain is positive: `Π(10¹⁶) ≥ 1/(2·10⁸)` (`PiL_L1_ge`), so `γ_R ≥ 5.6 · 10⁻¹³`. -/
theorem gammaR_lower : 1 / 10 ^ 13 ≤ gammaR := by
  have h := PiL_L1_ge
  unfold gammaR cPrime
  nlinarith

end RamseyGoldbach
