/-
The results that took (R) as a hypothesis, restated with (R) discharged by `restrictionR`.
-/
module

public import RamseyGoldbach.SmallQ
public import RamseyGoldbach.SingleClassPos

@[expose] public section

namespace RamseyGoldbach

open Finset

/-- The note's gain from Lemma P alone. -/
theorem target_of_lemmaP (hLP : LemmaP) : MainTheorem gammaNote := TR.target restrictionR hLP

/-- The explicit threshold (item 4) without (R): only Lemma P's threshold `XP` at one level `L` is open. -/
theorem targetR_uniform' (δ' : ℝ) (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ 3 / 100) :
    ∃ L : ℕ, 3 ≤ L ∧ ∃ c : ℝ, 0 < c ∧ ∃ B : ℕ, ∀ XP : ℕ, TR.LemmaPAt L XP →
      ∀ col : PrimeColouring 3, ∀ Z : ℕ, 2 * (B + XP) + 2 + ⌈3 / δ'⌉₊ ≤ Z →
        (1 / 3 + gammaR - δ') * ((Z : ℝ) / 2) ≤
          (#((range (Z + 1)).filter (fun N : ℕ => Even N ∧
            c * (N : ℝ) / Real.log (N : ℝ) ^ 2 ≤ (rMono col N : ℝ))) : ℝ) :=
  TR.targetR_uniform restrictionR δ' hδ'0 hδ'1

/-- Item 5's positive single-class statement from Lemma P alone. -/
theorem exists_class_upper_of_lemmaP (hLP : LemmaP) (col : PrimeColouring 3) :
    ∃ i : Fin 3, UpperEvenDensityGe (classSums col i) ((1 / 3 + gammaR) / 3) :=
  exists_class_upper_of_target restrictionR hLP col

end RamseyGoldbach
