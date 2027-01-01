module

public import RamseyGoldbach.Residue

@[expose] public section

/-!
# The odd-modulus hit form `g(q, j)` and two colours

AI disclosure: written by Claude (Anthropic).

For odd `q > 1` and a `j`-colouring `f : (ZMod q)ˣ → Fin j` of the units mod `q` with classes `C_i`, the
*hit set* is `H(f) = ⋃ᵢ (Cᵢ + Cᵢ)` (`u = v` allowed), i.e. the classes `c` with `c = x + y`, `x, y` units of
the same colour (`IsCovered f c` of `Residue.lean`), and `g(q, j) = min_f |H(f)| / q`
(`att/A2/RESULT.md`, notation of LC/LD). Here `oddHit q j` is this minimum.

Theorem A of `att/A2` says `g(q, 2) = 1 - 1/p_min(q)` for every odd `q > 1`. This file proves:

* `oddHit_two_le` (upper bound, **every** odd `q > 1`): `g(q, 2) ≤ 1 - 1/p_min(q)`, by the half-system
  colouring at `p = p_min(q)`, `u ↦ [u mod p ≤ (p-1)/2]`: no same-colour sum is `≡ 0 mod p`
  (`hitCount_halfCol_le`).
* `totient_le_hitCount` (every odd `q`, every `j`): every unit is hit (`c = c/2 + c/2`), so
  `|H(f)| ≥ φ(q)`, and `oddHit_ge_totient`: `g(q, j) ≥ φ(q)/q` for `j ≥ 1`.
* `oddHit_two_primePow` (**Theorem A for prime powers**): `g(p^e, 2) = 1 - 1/p` for odd primes `p`, `e ≥ 1`,
  stated as `oddHit q 2 = 1 - 1/q.minFac` for odd `q` with `IsPrimePow q`.

The lower bound of Theorem A for `q` with two or more distinct prime factors (the induction at `p_min`
with the Katona-type Lemma S of `att/A2`) is **not** formalised here.
-/

namespace RamseyGoldbach

open Finset

/-- `|H(f)|`: the number of classes mod `q` that are a sum of two units of the same colour
(`x = y` allowed). -/
def hitCount {j q : ℕ} [NeZero q] (f : ResColouring j q) : ℕ := #{c : ZMod q | IsCovered f c}

/-- The odd-modulus hit form `g(q, j) = min_f |H(f)| / q` over all `j`-colourings `f` of the units
mod `q` (`att/A2/RESULT.md`). (For `j = 0` and `q > 1` there is no colouring and the value is `0`;
only `j ≥ 1` is meaningful.) -/
noncomputable def oddHit (q j : ℕ) [NeZero q] : ℚ :=
  ((sInf (Set.range (fun f : ResColouring j q => hitCount f)) : ℕ) : ℚ) / q

theorem oddHit_le_of {q j : ℕ} [NeZero q] (f : ResColouring j q) :
    oddHit q j ≤ hitCount f / q := by
  unfold oddHit
  gcongr
  exact_mod_cast Nat.sInf_le (Set.mem_range_self f)

theorem le_oddHit_of {q j : ℕ} [NeZero q] (hj : 0 < j) {n : ℕ} (h : ∀ f : ResColouring j q, n ≤ hitCount f) :
    (n : ℚ) / q ≤ oddHit q j := by
  unfold oddHit
  gcongr
  have : Nonempty (ResColouring j q) := ⟨fun _ => ⟨0, hj⟩⟩
  have hne : (Set.range (fun f : ResColouring j q => hitCount f)).Nonempty := Set.range_nonempty _
  exact_mod_cast le_csInf hne (by rintro _ ⟨f, rfl⟩; exact h f)

/-! ## Every unit is hit -/

/-- For odd `q`, every unit `c` is hit: `c = c/2 + c/2`. -/
theorem isCovered_unit {j q : ℕ} [NeZero q] (hq : Odd q) (f : ResColouring j q) (c : (ZMod q)ˣ) :
    IsCovered f (c : ZMod q) := by
  have h2 : Nat.Coprime 2 q := (Nat.coprime_two_left).mpr hq
  obtain ⟨t, ht⟩ : ∃ t : (ZMod q)ˣ, t * ZMod.unitOfCoprime 2 h2 = c :=
    ⟨c * (ZMod.unitOfCoprime 2 h2)⁻¹, by simp⟩
  refine ⟨t, t, ?_, rfl⟩
  have : ((ZMod.unitOfCoprime 2 h2 : (ZMod q)ˣ) : ZMod q) = 2 := by simp
  calc (t : ZMod q) + t = (t : ZMod q) * 2 := by ring
    _ = ((t * ZMod.unitOfCoprime 2 h2 : (ZMod q)ˣ) : ZMod q) := by rw [Units.val_mul, this]
    _ = c := by rw [ht]

/-- `|H(f)| ≥ φ(q)` for every colouring of the units mod an odd `q`. -/
theorem totient_le_hitCount {j q : ℕ} [NeZero q] (hq : Odd q) (f : ResColouring j q) :
    q.totient ≤ hitCount f := by
  rw [← ZMod.card_units_eq_totient, ← Finset.card_univ]
  unfold hitCount
  refine Finset.card_le_card_of_injOn (fun u => (u : ZMod q)) ?_ ?_
  · intro u _
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    exact isCovered_unit hq f u
  · intro u _ v _ h
    exact Units.ext h

/-- `g(q, j) ≥ φ(q)/q` for odd `q` and `j ≥ 1`. -/
theorem oddHit_ge_totient {q j : ℕ} [NeZero q] (hq : Odd q) (hj : 0 < j) :
    (q.totient : ℚ) / q ≤ oddHit q j :=
  le_oddHit_of hj (totient_le_hitCount hq)

/-! ## The half-system colouring at `p_min(q)` -/

/-- The half-system colouring at a prime `p ∣ q`: `u ↦ [u mod p > (p-1)/2]`. -/
def halfCol (q p : ℕ) : ResColouring 2 q := fun u =>
  if (u : ZMod q).val % p ≤ (p - 1) / 2 then 0 else 1

theorem unit_val_mod_ne_zero {q p : ℕ} [NeZero q] (hp : p.Prime) (hpq : p ∣ q) (u : (ZMod q)ˣ) :
    (u : ZMod q).val % p ≠ 0 := by
  intro h
  have hcop := ZMod.val_coe_unit_coprime u
  have h1 : p ∣ Nat.gcd (u : ZMod q).val q := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) hpq
  rw [hcop] at h1
  exact hp.one_lt.ne' (Nat.dvd_one.mp h1)

/-- Under the half-system colouring at an odd prime `p ∣ q`, no hit class is `≡ 0 mod p`. -/
theorem halfCol_covered_mod {q p : ℕ} [NeZero q] (hp : p.Prime) (hp2 : p ≠ 2) (hpq : p ∣ q)
    {c : ZMod q} (hc : IsCovered (halfCol q p) c) : c.val % p ≠ 0 := by
  obtain ⟨x, y, rfl, hxy⟩ := hc
  have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hx := unit_val_mod_ne_zero hp hpq x
  have hy := unit_val_mod_ne_zero hp hpq y
  have hxl := Nat.mod_lt (x : ZMod q).val hp.pos
  have hyl := Nat.mod_lt (y : ZMod q).val hp.pos
  rw [ZMod.val_add, Nat.mod_mod_of_dvd _ hpq, Nat.add_mod]
  unfold halfCol at hxy
  set a := (x : ZMod q).val % p
  set b := (y : ZMod q).val % p
  have hcol : (a ≤ (p - 1) / 2) ↔ (b ≤ (p - 1) / 2) := by
    split_ifs at hxy <;> first | (exact absurd hxy (by decide)) | (constructor <;> intro <;> omega)
  intro h
  by_cases hab : a + b < p
  · rw [Nat.mod_eq_of_lt hab] at h; omega
  · have : (a + b) % p = a + b - p := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- The classes mod `q` that are `≡ 0 mod p` (`p ∣ q`) number `q / p`. -/
theorem card_val_mod_eq_zero {q p : ℕ} [NeZero q] (hp : 0 < p) (hpq : p ∣ q) :
    #{c : ZMod q | c.val % p = 0} = q / p := by
  have h1 : #{c : ZMod q | c.val % p = 0} = #{n ∈ range q | n % p = 0} := by
    refine Finset.card_bij (fun c _ => c.val) ?_ ?_ ?_
    · intro c hc
      simp only [mem_filter, mem_univ, true_and] at hc
      simp [ZMod.val_lt, hc]
    · intro a _ b _ h; exact ZMod.val_injective q h
    · intro n hn
      simp only [mem_filter, mem_range] at hn
      refine ⟨(n : ZMod q), ?_, ?_⟩
      · simp [ZMod.val_natCast, Nat.mod_eq_of_lt hn.1, hn.2]
      · simp [ZMod.val_natCast, Nat.mod_eq_of_lt hn.1]
  rw [h1]
  obtain ⟨m, rfl⟩ := hpq
  -- `{n < p m | p ∣ n}` is the image of `range m` under `· * p`.
  have h2 : {n ∈ range (p * m) | n % p = 0} = (range m).map ⟨(p * ·), mul_right_injective₀ hp.ne'⟩ := by
    ext n
    simp only [mem_filter, mem_range, mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero h2
      exact ⟨t, by nlinarith [Nat.lt_of_mul_lt_mul_left h1], rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨Nat.mul_lt_mul_of_pos_left ht hp, by simp⟩
  rw [h2, card_map, card_range, Nat.mul_div_cancel_left _ hp]

/-- The half-system colouring at an odd prime `p ∣ q` hits at most `q - q/p` classes. -/
theorem hitCount_halfCol_le {q p : ℕ} [NeZero q] (hp : p.Prime) (hp2 : p ≠ 2) (hpq : p ∣ q) :
    hitCount (halfCol q p) ≤ q - q / p := by
  unfold hitCount
  have hsub : ({c : ZMod q | IsCovered (halfCol q p) c} : Finset (ZMod q)) ⊆
      ({c : ZMod q | ¬ c.val % p = 0} : Finset (ZMod q)) := by
    intro c hc
    simp only [mem_filter, mem_univ, true_and] at hc ⊢
    exact halfCol_covered_mod hp hp2 hpq hc
  have hcard : #{c : ZMod q | ¬ c.val % p = 0} = q - q / p := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (ZMod q)))
      (fun c : ZMod q => c.val % p = 0)
    rw [card_univ, ZMod.card, card_val_mod_eq_zero hp.pos hpq] at this
    omega
  exact (card_le_card hsub).trans hcard.le

/-- **Theorem A, upper bound, every odd `q > 1`**: `g(q, 2) ≤ 1 - 1/p_min(q)`. -/
theorem oddHit_two_le {q : ℕ} [NeZero q] (hq : Odd q) (hq1 : 1 < q) :
    oddHit q 2 ≤ 1 - 1 / (q.minFac : ℚ) := by
  have hp : q.minFac.Prime := Nat.minFac_prime hq1.ne'
  have hp2 : q.minFac ≠ 2 := by
    intro h
    have := Nat.minFac_dvd q
    rw [h] at this
    exact (Nat.not_even_iff_odd.mpr hq) (even_iff_two_dvd.mpr this)
  have hpq := Nat.minFac_dvd q
  refine (oddHit_le_of (halfCol q q.minFac)).trans ?_
  have hle := hitCount_halfCol_le hp hp2 hpq
  have hqpos : (0 : ℚ) < q := by exact_mod_cast hq1.trans' zero_lt_one
  have hppos : (0 : ℚ) < q.minFac := by exact_mod_cast hp.pos
  obtain ⟨m, hm⟩ := hpq
  have hdiv : q / q.minFac = m := Nat.div_eq_of_eq_mul_left hp.pos (hm.trans (mul_comm _ _))
  rw [hdiv] at hle
  have hmq : m ≤ q := by rw [hm]; exact Nat.le_mul_of_pos_left m hp.pos
  have hcast : ((q - m : ℕ) : ℚ) = q - m := by rw [Nat.cast_sub hmq]
  rw [div_le_iff₀ hqpos]
  calc (hitCount (halfCol q q.minFac) : ℚ) ≤ ((q - m : ℕ) : ℚ) := by exact_mod_cast hle
    _ = q - m := hcast
    _ = (1 - 1 / (q.minFac : ℚ)) * q := by
        have : (q : ℚ) = q.minFac * m := by exact_mod_cast hm
        rw [this]; field_simp

/-- **Theorem A for prime powers**: for odd `q` a prime power (`q = p^e`, `e ≥ 1`),
`g(q, 2) = 1 - 1/p_min(q)` `(= 1 - 1/p)`. -/
theorem oddHit_two_primePow {q : ℕ} [NeZero q] (hq : Odd q) (hpp : IsPrimePow q) :
    oddHit q 2 = 1 - 1 / (q.minFac : ℚ) := by
  have hq1 : 1 < q := hpp.one_lt
  refine le_antisymm (oddHit_two_le hq hq1) ?_
  obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
  have hmin : (p ^ e).minFac = p := by
    rw [Nat.Prime.pow_minFac hp he.ne']
  rw [hmin]
  refine le_trans ?_ (oddHit_ge_totient hq (by norm_num))
  rw [Nat.totient_prime_pow hp he]
  have hppos : (0 : ℚ) < p := by exact_mod_cast hp.pos
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le, Nat.cast_one]
  rw [pow_succ]
  field_simp
  ring_nf
  exact le_refl _

end RamseyGoldbach
