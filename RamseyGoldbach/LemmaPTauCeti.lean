/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.LemmaPProof
public import TauCeti.NumberTheory.CircleMethod.MinorArc
public import TauCeti.NumberTheory.Chebyshev.SiegelWalfisz

@[expose] public section

/-!
# Vinogradov's estimate from Tau Ceti

`VinoBound` is Tau Ceti's `TauCeti.norm_primeExpSum_le` (constant `896`), and `SWBound` is literally Tau Ceti's
`TauCeti.SiegelWalfiszBound`. So Lemma P, and the main theorem, rest on Siegel–Walfisz alone.
-/

namespace RamseyGoldbach

/-- **Vinogradov's estimate**, from Tau Ceti. -/
theorem vinoBound : VinoBound := by
  obtain ⟨C, hC⟩ := TauCeti.norm_primeExpSum_le
  refine ⟨C, fun N α c q hq hc hα => ?_⟩
  have h := hC N α c q hq hc hα
  simpa [TauCeti.primeExpSum_def, TauCeti.expTwoPiI_def, eAdd] using h

/-- Our Siegel–Walfisz statement is Tau Ceti's, symbol for symbol. -/
theorem swBound_iff : SWBound ↔ TauCeti.SiegelWalfiszBound := by
  rw [TauCeti.siegelWalfiszBound_def]
  simp only [SWBound, psiRes, Chebyshev.psiAP_def]

/-- **Lemma P from Siegel–Walfisz.** -/
theorem lemmaP_of_SW (hSW : SWBound) : LemmaP := lemmaP_of_SW_vino hSW vinoBound

/-- **The main theorem from Siegel–Walfisz**: every 3-colouring of the primes has `θ ≥ 1/3 + γ_R`. -/
theorem targetR_of_SW (hSW : SWBound) : MainTheorem gammaR := targetR_of_SW_vino hSW vinoBound

end RamseyGoldbach
