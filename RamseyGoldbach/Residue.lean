module

public import RamseyGoldbach.Basic

@[expose] public section

/-!
# The residue model

For `4 ∣ M` let `U_M = (ZMod M)ˣ` and let `E_M` be the even classes mod `M` (`|E_M| = M/2`). A `k`-colouring
`g : U_M → Fin k` colours each prime `p ∤ M` by `g (p mod M)`. A class `c ∈ E_M` is *covered* by `g` if
`c = x + y` with `x, y ∈ U_M` of the same colour (`x = y` allowed); `D(g)` is the set of uncovered even classes
and `m_k(M) = min_g (1 - |D(g)|/|E_M|)` (`NOTE_THETA3_v1_1` §2).

This file gives the definitions and the elementary direction of the transfer: a monochromatic sum of two primes
coprime to `M` lies in a covered class.
-/

namespace RamseyGoldbach

open Finset

variable {k M : ℕ}

/-- A `k`-colouring of the units mod `M`. -/
abbrev ResColouring (k M : ℕ) := (ZMod M)ˣ → Fin k

/-- `c` is covered by `g`: `c = x + y` with units `x, y` of the same colour. -/
def IsCovered (g : ResColouring k M) (c : ZMod M) : Prop :=
  ∃ x y : (ZMod M)ˣ, (x : ZMod M) + y = c ∧ g x = g y

instance [NeZero M] (g : ResColouring k M) (c : ZMod M) : Decidable (IsCovered g c) := by
  unfold IsCovered; infer_instance

/-- The even classes mod `M`. -/
def evenClasses (M : ℕ) [NeZero M] : Finset (ZMod M) := {c | Even c.val}

/-- `D(g)`: the even classes that are not covered. -/
def missedSet [NeZero M] (g : ResColouring k M) : Finset (ZMod M) :=
  {c ∈ evenClasses M | ¬ IsCovered g c}

/-- The number of covered even classes, `|E_M| - |D(g)|`. -/
def coverCount [NeZero M] (g : ResColouring k M) : ℕ :=
  #{c ∈ evenClasses M | IsCovered g c}

theorem coverCount_add_missed [NeZero M] (g : ResColouring k M) :
    coverCount g + #(missedSet g) = #(evenClasses M) := by
  unfold coverCount missedSet
  exact card_filter_add_card_filter_not _

/-- The colouring of the primes induced by a colouring of the units mod `M`
(primes dividing `M` get colour `0`; they play no role in the statements below). -/
noncomputable def primeColouringOf (g : ResColouring k M) [NeZero k] : PrimeColouring k := fun p =>
  open Classical in if h : IsUnit (p : ZMod M) then g h.unit else 0

/-- **Transfer, elementary direction.** If `p, q` are primes coprime to `M`, of the same colour under the induced
colouring, then the class of `p + q` mod `M` is covered. So every monochromatic sum avoiding the primes of `M`
lies outside `D(g)`; in particular the union `⋃ (Cᵢ + Cᵢ)` is, up to the sums involving a prime divisor of `M`,
contained in the covered classes, and `θ_k ≤ m_k(M)`. -/
theorem isCovered_of_monoSum [NeZero k] (g : ResColouring k M) {p q : ℕ}
    (hp : Nat.Coprime p M) (hq : Nat.Coprime q M)
    (hc : primeColouringOf g p = primeColouringOf g q) : IsCovered g ((p + q : ℕ) : ZMod M) := by
  have hpu : IsUnit (p : ZMod M) := (ZMod.unitOfCoprime p hp).isUnit
  have hqu : IsUnit (q : ZMod M) := (ZMod.unitOfCoprime q hq).isUnit
  refine ⟨hpu.unit, hqu.unit, by simp, ?_⟩
  simpa [primeColouringOf, hpu, hqu] using hc

/-- Membership form: a monochromatic sum of two primes coprime to `M` is in a covered class. -/
theorem monoSum_class_covered [NeZero k] (g : ResColouring k M) {N p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpM : ¬ p ∣ M) (hqM : ¬ q ∣ M) (hN : p + q = N)
    (hc : primeColouringOf g p = primeColouringOf g q) : IsCovered g (N : ZMod M) := by
  subst hN
  exact isCovered_of_monoSum g ((hp.coprime_iff_not_dvd).mpr hpM)
    ((hq.coprime_iff_not_dvd).mpr hqM) hc

end RamseyGoldbach
