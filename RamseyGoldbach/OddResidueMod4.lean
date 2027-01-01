module

public import RamseyGoldbach.LemmaSProof

@[expose] public section

/-!
# The mod-`4` reduction: `q · g(q,k) ≤ |H|` for every `k`-colouring mod `4q`, and `2j` colours
mod `4q` do as well as `j` colours mod `q`

AI disclosure: written by Claude (Anthropic).

`lb/LC/RESULT.md` Claim 1 (refereed in `lb/VL/REPORT.md` §5): for odd `q` and `M = 4q`,
(a) `m_k(4q) ≥ g(q,k)/2` and (b) `m_k(4q) ≤ g(q, ⌊k/2⌋)/2`, where `m_k(M)` is the least share
`coverCount g / |E_M|` (`Residue.lean`, `|E_{4q}| = 2q`). In counting form:

* `exists_hitCount_le_coverCount` (a): every `k`-colouring `g` of `U_{4q}` has a `k`-colouring `F` of
  `U_q` (its restriction to the units `≡ 1 mod 4`) with `|H(F)| ≤ coverCount g`; hence
  `q · g(q,k) ≤ coverCount g` (`oddHit_mul_le_coverCount`).
* `exists_coverCount_le_hitCount` (b): every `j`-colouring `F` of `U_q` gives a `2j`-colouring `g` of
  `U_{4q}` (`u ↦ (u mod 4, F(u mod q))`) with `coverCount g ≤ |H(F)|`.

With Theorem A: `two_colours_mod4q` (odd `q` with at most two distinct prime factors, from
`OddResidue.lean`) and `two_colours_mod4q_all` (every odd `q > 1`, from `LemmaSProof.lean`) — every
`2`-colouring of `U_{4q}` covers at least `q(1 - 1/p_min(q))` even classes, and some `4`-colouring
covers at most `q - q/p_min(q)`.
-/

namespace RamseyGoldbach

open Finset

variable {q : ℕ}

/-- Reduction mod `4` and mod `q` from `ZMod (4 * q)`. -/
abbrev red4 (q : ℕ) : ZMod (4 * q) →+* ZMod 4 := ZMod.castHom (dvd_mul_right 4 q) (ZMod 4)
abbrev redq (q : ℕ) : ZMod (4 * q) →+* ZMod q := ZMod.castHom (dvd_mul_left q 4) (ZMod q)

theorem oddMod4_crt_fst (h : Nat.Coprime 4 q) (x : ZMod (4 * q)) : (ZMod.chineseRemainder h x).1 = red4 q x := by
  have : (RingHom.fst (ZMod 4) (ZMod q)).comp (ZMod.chineseRemainder h : ZMod (4 * q) →+* _) = red4 q :=
    Subsingleton.elim _ _
  exact congrArg (fun φ : ZMod (4 * q) →+* ZMod 4 => φ x) this

theorem crt_snd (h : Nat.Coprime 4 q) (x : ZMod (4 * q)) : (ZMod.chineseRemainder h x).2 = redq q x := by
  have : (RingHom.snd (ZMod 4) (ZMod q)).comp (ZMod.chineseRemainder h : ZMod (4 * q) →+* _) = redq q :=
    Subsingleton.elim _ _
  exact congrArg (fun φ : ZMod (4 * q) →+* ZMod q => φ x) this

/-- The lift `(a, b) ↦ x` with `x ≡ a mod 4`, `x ≡ b mod q`. -/
noncomputable def crtLift (h : Nat.Coprime 4 q) (a : ZMod 4) (b : ZMod q) : ZMod (4 * q) :=
  (ZMod.chineseRemainder h).symm (a, b)

theorem red4_crtLift (h : Nat.Coprime 4 q) (a : ZMod 4) (b : ZMod q) : red4 q (crtLift h a b) = a := by
  rw [← oddMod4_crt_fst h, crtLift, RingEquiv.apply_symm_apply]

theorem redq_crtLift (h : Nat.Coprime 4 q) (a : ZMod 4) (b : ZMod q) : redq q (crtLift h a b) = b := by
  rw [← crt_snd h, crtLift, RingEquiv.apply_symm_apply]

theorem crt_ext (h : Nat.Coprime 4 q) {x y : ZMod (4 * q)} (h4 : red4 q x = red4 q y)
    (hq : redq q x = redq q y) : x = y := by
  apply (ZMod.chineseRemainder h).injective
  exact Prod.ext (by rw [oddMod4_crt_fst, oddMod4_crt_fst, h4]) (by rw [crt_snd, crt_snd, hq])

theorem even_of_red4_eq_two [NeZero q] {c : ZMod (4 * q)} (hc : red4 q c = 2) : Even c.val := by
  have hq0 : (4 * q) ≠ 0 := NeZero.ne _
  have : NeZero (4 * q) := ⟨hq0⟩
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at hc
  have h2 := congrArg ZMod.val hc
  rw [ZMod.val_natCast] at h2
  have : (2 : ZMod 4).val = 2 := rfl
  rw [this] at h2
  exact Nat.even_iff.mpr (by omega)

/-- The unit `x ≡ 1 mod 4`, `x ≡ u mod q`. -/
noncomputable def liftUnit (h : Nat.Coprime 4 q) (u : (ZMod q)ˣ) : (ZMod (4 * q))ˣ :=
  (show IsUnit (crtLift h 1 (u : ZMod q)) from by
    unfold crtLift
    exact (Prod.isUnit_iff.mpr ⟨isUnit_one, u.isUnit⟩).map (ZMod.chineseRemainder h).symm).unit

theorem coe_liftUnit (h : Nat.Coprime 4 q) (u : (ZMod q)ˣ) :
    (liftUnit h u : ZMod (4 * q)) = crtLift h 1 (u : ZMod q) := by
  simp [liftUnit]

/-- **Reduction (a).** Every `k`-colouring `g` of the units mod `4q` restricts (on the units `≡ 1 mod 4`)
to a `k`-colouring `F` of the units mod `q` with `|H(F)| ≤ coverCount g`. -/
theorem exists_hitCount_le_coverCount {k : ℕ} [NeZero q] (hq : Odd q) (g : ResColouring k (4 * q)) :
    ∃ F : ResColouring k q, hitCount F ≤ coverCount g := by
  have h : Nat.Coprime 4 q := Nat.Coprime.pow_left 2 ((Nat.coprime_two_left).mpr hq)
  have : NeZero (4 * q) := ⟨by have := NeZero.ne q; omega⟩
  refine ⟨fun u => g (liftUnit h u), ?_⟩
  unfold hitCount coverCount
  refine Finset.card_le_card_of_injOn (fun c => crtLift h 2 c) ?_ ?_
  · intro c hc
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc ⊢
    obtain ⟨x, y, hxy, hc⟩ := hc
    refine ⟨?_, liftUnit h x, liftUnit h y, ?_, hc⟩
    · simp only [evenClasses, mem_filter, mem_univ, true_and]
      exact even_of_red4_eq_two (red4_crtLift h 2 c)
    · rw [coe_liftUnit, coe_liftUnit]
      apply crt_ext h
      · rw [map_add, red4_crtLift, red4_crtLift, red4_crtLift]; rfl
      · rw [map_add, redq_crtLift, redq_crtLift, redq_crtLift, hxy]
  · intro a _ b _ hab
    have := congrArg (redq q) hab
    simpa only [redq_crtLift] using this

/-- `q · g(q,k) ≤ coverCount g` for every `k`-colouring `g` of the units mod `4q` (`k ≥ 1`), i.e.
`m_k(4q) ≥ g(q,k)/2`. -/
theorem oddHit_mul_le_coverCount {k : ℕ} [NeZero q] (hq : Odd q) (g : ResColouring k (4 * q)) :
    (q : ℚ) * oddHit q k ≤ coverCount g := by
  obtain ⟨F, hF⟩ := exists_hitCount_le_coverCount hq g
  have hq0 : (0 : ℚ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  calc (q : ℚ) * oddHit q k ≤ q * (hitCount F / q) := by gcongr; exact oddHit_le_of F
    _ = hitCount F := by field_simp
    _ ≤ coverCount g := by exact_mod_cast hF

theorem units_zmod4 (a : (ZMod 4)ˣ) : (a : ZMod 4) = 1 ∨ (a : ZMod 4) = 3 := by
  revert a; decide

/-- The colouring `u ↦ (u mod 4, F(u mod q))` of the units mod `4q`: `2j` colours. -/
noncomputable def mod4Col {j : ℕ} (F : ResColouring j q) : ResColouring (2 * j) (4 * q) := fun w =>
  ⟨(if red4 q w = 1 then 0 else j) + (F (Units.map (redq q : ZMod (4 * q) →* ZMod q) w) : ℕ), by
    have := (F (Units.map (redq q : ZMod (4 * q) →* ZMod q) w)).isLt
    split_ifs <;> omega⟩

/-- **Reduction (b).** For every `j`-colouring `F` of the units mod `q`, the `2j`-colouring
`u ↦ (u mod 4, F(u mod q))` of the units mod `4q` covers at most `|H(F)|` even classes. -/
theorem coverCount_mod4Col_le {j : ℕ} [NeZero q] (hq : Odd q) (F : ResColouring j q) :
    coverCount (mod4Col F) ≤ hitCount F := by
  have h : Nat.Coprime 4 q := Nat.Coprime.pow_left 2 ((Nat.coprime_two_left).mpr hq)
  have : NeZero (4 * q) := ⟨by have := NeZero.ne q; omega⟩
  -- a covered class is `≡ 2 mod 4`, and its class mod `q` is hit by `F`
  have key : ∀ c : ZMod (4 * q), IsCovered (mod4Col F) c → red4 q c = 2 ∧ IsCovered F (redq q c) := by
    rintro c ⟨x, y, rfl, hxy⟩
    have hv := congrArg Fin.val hxy
    simp only [mod4Col] at hv
    have hFx := (F (Units.map (redq q : ZMod (4 * q) →* ZMod q) x)).isLt
    have hFy := (F (Units.map (redq q : ZMod (4 * q) →* ZMod q) y)).isLt
    have hx4 := units_zmod4 (Units.map (red4 q : ZMod (4 * q) →* ZMod 4) x)
    have hy4 := units_zmod4 (Units.map (red4 q : ZMod (4 * q) →* ZMod 4) y)
    simp only [Units.coe_map, MonoidHom.coe_ofClass] at hx4 hy4
    have hsame : red4 q x = red4 q y ∧
        F (Units.map (redq q : ZMod (4 * q) →* ZMod q) x) =
          F (Units.map (redq q : ZMod (4 * q) →* ZMod q) y) := by
      rcases hx4 with e1 | e1 <;> rcases hy4 with e2 | e2 <;> rw [e1, e2] at hv ⊢ <;>
        simp only [ite_true, show (3 : ZMod 4) ≠ 1 by decide, ite_false] at hv <;>
        first
          | exact ⟨rfl, Fin.ext (by omega)⟩
          | omega
    refine ⟨?_, ?_⟩
    · rw [map_add, hsame.1]
      rcases hy4 with e | e <;> rw [e] <;> decide
    · refine ⟨Units.map (redq q : ZMod (4 * q) →* ZMod q) x,
        Units.map (redq q : ZMod (4 * q) →* ZMod q) y, ?_, hsame.2⟩
      simp [map_add]
  unfold coverCount hitCount
  refine Finset.card_le_card_of_injOn (fun c => redq q c) ?_ ?_
  · intro c hc
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc ⊢
    exact (key c hc.2).2
  · intro a ha b hb hab
    simp only [coe_filter, Set.mem_ofPred_eq] at ha hb
    exact crt_ext h (by rw [(key a ha.2).1, (key b hb.2).1]) hab

theorem exists_coverCount_le_hitCount {j : ℕ} [NeZero q] (hq : Odd q) (F : ResColouring j q) :
    ∃ g : ResColouring (2 * j) (4 * q), coverCount g ≤ hitCount F :=
  ⟨mod4Col F, coverCount_mod4Col_le hq F⟩

/-- **Two colours mod `4q`** (Theorem A + the reduction), for odd `q > 1` with at most two distinct prime
factors: every `2`-colouring of the units mod `4q` covers at least `q (1 - 1/p_min(q))` of the `2q` even
classes (share `≥ (1 - 1/p_min)/2`), and some `4`-colouring covers at most `q - q/p_min(q)`. -/
theorem two_colours_mod4q [NeZero q] (hq : Odd q) (hq1 : 1 < q) (h2 : q.primeFactors.card ≤ 2) :
    (∀ g : ResColouring 2 (4 * q), (q : ℚ) * (1 - 1 / (q.minFac : ℚ)) ≤ coverCount g) ∧
    ∃ g : ResColouring 4 (4 * q), coverCount g ≤ q - q / q.minFac := by
  refine ⟨fun g => ?_, ?_⟩
  · rw [← oddHit_two_of_card_primeFactors_le_two hq hq1 h2]
    exact oddHit_mul_le_coverCount hq g
  · have hp : q.minFac.Prime := Nat.minFac_prime hq1.ne'
    have hp2 : q.minFac ≠ 2 := by
      intro h
      have := Nat.minFac_dvd q
      rw [h] at this
      exact (Nat.not_even_iff_odd.mpr hq) (even_iff_two_dvd.mpr this)
    exact ⟨mod4Col (halfCol q q.minFac),
      (coverCount_mod4Col_le hq _).trans (hitCount_halfCol_le hp hp2 (Nat.minFac_dvd q))⟩

/-- **Two colours mod `4q`, every odd `q > 1`** (Theorem A `oddHit_two` + the reduction). -/
theorem two_colours_mod4q_all [NeZero q] (hq : Odd q) (hq1 : 1 < q) :
    (∀ g : ResColouring 2 (4 * q), (q : ℚ) * (1 - 1 / (q.minFac : ℚ)) ≤ coverCount g) ∧
    ∃ g : ResColouring 4 (4 * q), coverCount g ≤ q - q / q.minFac := by
  refine ⟨fun g => ?_, ?_⟩
  · rw [← oddHit_two hq hq1]
    exact oddHit_mul_le_coverCount hq g
  · have hp : q.minFac.Prime := Nat.minFac_prime hq1.ne'
    have hp2 : q.minFac ≠ 2 := by
      intro h
      have := Nat.minFac_dvd q
      rw [h] at this
      exact (Nat.not_even_iff_odd.mpr hq) (even_iff_two_dvd.mpr this)
    exact ⟨mod4Col (halfCol q q.minFac),
      (coverCount_mod4Col_le hq _).trans (hitCount_halfCol_le hp hp2 (Nat.minFac_dvd q))⟩

end RamseyGoldbach
