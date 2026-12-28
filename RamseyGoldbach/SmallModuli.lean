module

public import RamseyGoldbach.Residue

@[expose] public section

/-!
# Small moduli: `m₃(12) = 1/2`

Exhaustive kernel checks (`decide +kernel`) over all 3-colourings of the units. For `M = 12` there are `3⁴ = 81`
colourings and `6` even classes; for `M = 24` there are `3⁸ = 6561` colourings and `12` even classes. Every colouring
covers at least half of the even classes, and the colouring by `u mod 4` covers exactly half.
These are the finite core values `m₃(12) = m₃(24) = 1/2` of `NOTE_THETA3_v1_1` §3.6 (owed as Lean in the v17 verdict).
-/

namespace RamseyGoldbach

/-- The colouring of the units by `u mod 4` (a 2-colouring, used as a 3-colouring). -/
def resColMod4 (M : ℕ) : ResColouring 3 M := fun u => if (u : ZMod M).val % 4 = 1 then 0 else 1

theorem card_evenClasses_12 : (evenClasses 12).card = 6 := by decide

theorem card_evenClasses_24 : (evenClasses 24).card = 12 := by decide

set_option maxRecDepth 100000 in
theorem coverCount_ge_12 : ∀ g : ResColouring 3 12, 3 ≤ coverCount g := by decide +kernel

theorem coverCount_resColMod4_12 : coverCount (resColMod4 12) = 3 := by decide +kernel

theorem coverCount_resColMod4_24 : coverCount (resColMod4 24) = 6 := by decide +kernel

/-- `m₃(12) = 1/2`: every 3-colouring of `(ZMod 12)ˣ` covers at least half of the even classes, with equality. -/
theorem m3_12 : (∀ g : ResColouring 3 12, 2 * coverCount g ≥ (evenClasses 12).card) ∧
    ∃ g : ResColouring 3 12, 2 * coverCount g = (evenClasses 12).card := by
  rw [card_evenClasses_12]
  exact ⟨fun g => by have := coverCount_ge_12 g; omega, resColMod4 12, by rw [coverCount_resColMod4_12]⟩

end RamseyGoldbach
