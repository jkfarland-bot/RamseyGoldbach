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
* `hitCount_two_twoPrimes`, `oddHit_two_twoPrimes` (**Theorem A for two distinct primes**):
  `g(p^e r^f, 2) = 1 - 1/p` for odd primes `p < r`, `e, f ≥ 1`, via the triangle lemma
  `missed_triangle` (the case of `att/A2`'s proof where Lemma S is trivial).
* `oddHit_two_of_card_primeFactors_le_two`: **Theorem A for every odd `q > 1` with at most two distinct
  prime factors**.

The lower bound of Theorem A for `q` with three or more distinct prime factors (the induction at
`p_min` with the Katona-type Lemma S of `att/A2`) is in `OddResidueGeneral.lean` (induction, assuming
Lemma S) and `LemmaSProof.lean` (Lemma S; `oddHit_two`: Theorem A for every odd `q > 1`).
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

/-! ## Two distinct prime factors: `q = p^e r^f`

The argument of `att/A2` Theorem A, in the case where the Katona-type Lemma S is trivial. A missed class
(`¬ IsCovered`) is never a unit, and three missed classes `A, B, C` never have `A + B - C`, `A - B + C`,
`-A + B + C` all units (the three units `(A+B-C)/2, (A-B+C)/2, (-A+B+C)/2` have pairwise sums `A, B, C`,
and two of them share a colour). For `q = p^e r^f`, `p < r`: if some missed `C` is prime to `p`, then
`r ∣ C`, and every two missed `A, B ≡ 0 mod p` satisfy `A ≡ ±B mod r`; so the missed classes lie in at most
`2` of the `r` classes mod `r` inside `{c ≡ 0 mod p}`, plus `{c ≢ 0 mod p, c ≡ 0 mod r}`:
`|M| ≤ 2q/(pr) + q/r - q/(pr) ≤ q/p`. Otherwise `M ⊆ {c ≡ 0 mod p}`. -/

/-- A missed class is not a unit. -/
theorem not_isUnit_of_missed {j q : ℕ} [NeZero q] (hq : Odd q) (f : ResColouring j q) {c : ZMod q}
    (hc : ¬ IsCovered f c) : ¬ IsUnit c := fun h => hc (by simpa using isCovered_unit hq f h.unit)

/-- **Triangle lemma.** For a `2`-colouring, three missed classes `A, B, C` never have `A + B - C`,
`A - B + C`, `-A + B + C` all units. -/
theorem missed_triangle {q : ℕ} [NeZero q] (hq : Odd q) (f : ResColouring 2 q) {A B C : ZMod q}
    (hA : ¬ IsCovered f A) (hB : ¬ IsCovered f B) (hC : ¬ IsCovered f C)
    (h1 : IsUnit (A + B - C)) (h2 : IsUnit (A - B + C)) (h3 : IsUnit (-A + B + C)) : False := by
  have hc2 : Nat.Coprime 2 q := (Nat.coprime_two_left).mpr hq
  set w : (ZMod q)ˣ := (ZMod.unitOfCoprime 2 hc2)⁻¹
  have hw : (2 : ZMod q) * (w : ZMod q) = 1 := by
    have : ((ZMod.unitOfCoprime 2 hc2 : (ZMod q)ˣ) : ZMod q) = 2 := by simp
    rw [← this, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  set U1 := h1.unit * w
  set U2 := h2.unit * w
  set U3 := h3.unit * w
  have e12 : (U1 : ZMod q) + U2 = A := by
    simp only [U1, U2, Units.val_mul, IsUnit.unit_spec]; linear_combination A * hw
  have e13 : (U1 : ZMod q) + U3 = B := by
    simp only [U1, U3, Units.val_mul, IsUnit.unit_spec]; linear_combination B * hw
  have e23 : (U2 : ZMod q) + U3 = C := by
    simp only [U2, U3, Units.val_mul, IsUnit.unit_spec]; linear_combination C * hw
  have pig : ∀ a b c : Fin 2, a = b ∨ a = c ∨ b = c := by decide
  rcases pig (f U1) (f U2) (f U3) with h | h | h
  · exact hA ⟨U1, U2, e12, h⟩
  · exact hB ⟨U1, U3, e13, h⟩
  · exact hC ⟨U2, U3, e23, h⟩

/-- Reduction mod a divisor `d ∣ q`. -/
abbrev redMod {q : ℕ} (d : ℕ) (hd : d ∣ q) : ZMod q →+* ZMod d := ZMod.castHom hd (ZMod d)

theorem redMod_eq_zero_iff {q d : ℕ} [NeZero q] (hd : d ∣ q) (c : ZMod q) :
    redMod d hd c = 0 ↔ c.val % d = 0 := by
  rw [redMod, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

theorem card_redMod_eq_zero {q d : ℕ} [NeZero q] (hd : d ∣ q) (hd0 : 0 < d) :
    #{c : ZMod q | redMod d hd c = 0} = q / d := by
  rw [← card_val_mod_eq_zero hd0 hd]
  congr 1
  exact Finset.filter_congr (fun c _ => redMod_eq_zero_iff hd c)

theorem card_redMod_fibre_le {q d : ℕ} [NeZero q] (hd : d ∣ q) (hd0 : 0 < d) (t : ZMod d) :
    #{c : ZMod q | redMod d hd c = t} ≤ q / d := by
  by_cases hne : ∃ c0 : ZMod q, redMod d hd c0 = t
  · obtain ⟨c0, hc0⟩ := hne
    rw [← card_redMod_eq_zero hd hd0]
    refine Finset.card_le_card_of_injOn (fun c => c - c0) ?_ ?_
    · intro c hc
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc ⊢
      rw [map_sub, hc, hc0, sub_self]
    · intro a _ b _ h
      simpa using h
  · have : univ.filter (fun c : ZMod q => redMod d hd c = t) = ∅ := by
      ext c; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun h => hne ⟨c, h⟩
    rw [this]; exact Nat.zero_le _

/-- **Theorem A, lower bound, two distinct primes**: for odd primes `p < r` and `e, f ≥ 1`, every
`2`-colouring of the units mod `q = p^e r^f` hits at least `q - q/p` classes. -/
theorem hitCount_two_twoPrimes {p r e f : ℕ} (hp : p.Prime) (hr : r.Prime) (hp2 : p ≠ 2) (hpr : p < r)
    (he : 0 < e) (hf : 0 < f) {q : ℕ} [NeZero q] (hqe : q = p ^ e * r ^ f) (g : ResColouring 2 q) :
    q - q / p ≤ hitCount g := by
  have hr2 : r ≠ 2 := by have := hp.two_le; omega
  have hq : Odd q := hqe ▸ (Odd.pow (hp.odd_of_ne_two hp2)).mul (Odd.pow (hr.odd_of_ne_two hr2))
  have hpq : p ∣ q := hqe ▸ (dvd_pow_self p he.ne').mul_right _
  have hrq : r ∣ q := hqe ▸ (dvd_pow_self r hf.ne').mul_left _
  have hcop : Nat.Coprime p r := (Nat.coprime_primes hp hr).mpr hpr.ne
  have hprq : p * r ∣ q := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hpq hrq
  -- the sizes
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  set K := p ^ e' * r ^ f' with hK
  have hqK : q = p * r * K := by rw [hqe, hK]; ring
  have hqp : q / p = r * K := by rw [hqK, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
  have hqr : q / r = p * K := by
    rw [hqK, mul_comm p r, mul_assoc, Nat.mul_div_cancel_left _ hr.pos]
  have hqpr : q / (p * r) = K := by rw [hqK, Nat.mul_div_cancel_left _ (Nat.mul_pos hp.pos hr.pos)]
  -- units
  have hunit : ∀ c : ZMod q, redMod p hpq c ≠ 0 → redMod r hrq c ≠ 0 → IsUnit c := by
    intro c h1 h2
    rw [ne_eq, redMod_eq_zero_iff, ← Nat.dvd_iff_mod_eq_zero] at h1 h2
    rw [← ZMod.natCast_zmod_val c, ZMod.isUnit_iff_coprime]
    have c1 : Nat.Coprime c.val p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr h1).symm
    have c2 : Nat.Coprime c.val r := ((Nat.Prime.coprime_iff_not_dvd hr).mpr h2).symm
    have := Nat.Coprime.mul_right (c1.pow_right (e' + 1)) (c2.pow_right (f' + 1))
    rwa [← hqe] at this
  set ψp := redMod p hpq
  set ψr := redMod r hrq
  set M : Finset (ZMod q) := {c | ¬ IsCovered g c} with hM
  have hsplit : hitCount g + #M = q := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (ZMod q)))
      (fun c : ZMod q => IsCovered g c)
    rwa [card_univ, ZMod.card] at this
  -- `M ∩ {ψp ≠ 0} ⊆ {ψp ≠ 0, ψr = 0}`
  have hM1 : M.filter (fun c => ψp c ≠ 0) ⊆ univ.filter (fun c : ZMod q => ψp c ≠ 0 ∧ ψr c = 0) := by
    intro c hc
    simp only [hM, mem_filter, mem_univ, true_and] at hc ⊢
    refine ⟨hc.2, ?_⟩
    by_contra h
    exact not_isUnit_of_missed hq g hc.1 (hunit c hc.2 h)
  -- sizes of the zero sets
  have hz0 : #{c : ZMod q | ψp c = 0} = r * K := by rw [card_redMod_eq_zero hpq hp.pos, hqp]
  have hzr : #{c : ZMod q | ψr c = 0} = p * K := by rw [card_redMod_eq_zero hrq hr.pos, hqr]
  have hz00 : #{c : ZMod q | ψp c = 0 ∧ ψr c = 0} = K := by
    rw [← hqpr, ← card_redMod_eq_zero hprq (Nat.mul_pos hp.pos hr.pos)]
    congr 1
    refine Finset.filter_congr (fun c _ => ?_)
    rw [redMod_eq_zero_iff, redMod_eq_zero_iff, redMod_eq_zero_iff, ← Nat.dvd_iff_mod_eq_zero,
      ← Nat.dvd_iff_mod_eq_zero, ← Nat.dvd_iff_mod_eq_zero]
    exact ⟨fun h => Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h.1 h.2,
      fun h => ⟨(Nat.dvd_mul_right p r).trans h, (Nat.dvd_mul_left r p).trans h⟩⟩
  have hz10 : #{c : ZMod q | ψp c ≠ 0 ∧ ψr c = 0} = p * K - K := by
    have := Finset.card_filter_add_card_filter_not (s := ({c : ZMod q | ψr c = 0} : Finset (ZMod q)))
      (fun c : ZMod q => ψp c = 0)
    rw [Finset.filter_filter, Finset.filter_filter, hzr] at this
    have e1 : univ.filter (fun c : ZMod q => ψr c = 0 ∧ ψp c = 0) =
        univ.filter (fun c : ZMod q => ψp c = 0 ∧ ψr c = 0) :=
      Finset.filter_congr (fun c _ => and_comm)
    have e2 : univ.filter (fun c : ZMod q => ψr c = 0 ∧ ¬ ψp c = 0) =
        univ.filter (fun c : ZMod q => ψp c ≠ 0 ∧ ψr c = 0) :=
      Finset.filter_congr (fun c _ => and_comm)
    rw [e1, e2, hz00] at this
    omega
  have hfib : ∀ t : ZMod r, #{c : ZMod q | ψp c = 0 ∧ ψr c = t} ≤ K := by
    intro t
    by_cases hne : ∃ c0 : ZMod q, ψp c0 = 0 ∧ ψr c0 = t
    · obtain ⟨c0, hc0p, hc0r⟩ := hne
      rw [← hz00]
      refine Finset.card_le_card_of_injOn (fun c => c - c0) ?_ ?_
      · intro c hc
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc ⊢
        rw [map_sub, map_sub, hc.1, hc.2, hc0p, hc0r, sub_self, sub_self]
        exact ⟨rfl, rfl⟩
      · intro a _ b _ h
        simpa using h
    · have : univ.filter (fun c : ZMod q => ψp c = 0 ∧ ψr c = t) = ∅ := by
        ext c; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact fun h => hne ⟨c, h⟩
      rw [this]; exact Nat.zero_le _
  have hMsplit : #M = #{c ∈ M | ψp c = 0} + #{c ∈ M | ψp c ≠ 0} :=
    (Finset.card_filter_add_card_filter_not (s := M) (fun c => ψp c = 0)).symm
  have hKr : p * K + K ≤ r * K := by
    have : p + 1 ≤ r := hpr
    nlinarith
  have hfinal : #M ≤ r * K := by
    by_cases hC : ∃ C ∈ M, ψp C ≠ 0
    · obtain ⟨C, hCM, hCp⟩ := hC
      have hCM' : ¬ IsCovered g C := by simpa [hM] using hCM
      have hCr : ψr C = 0 := by
        by_contra h; exact not_isUnit_of_missed hq g hCM' (hunit C hCp h)
      have h1 : #{c ∈ M | ψp c ≠ 0} ≤ p * K - K := hz10 ▸ card_le_card hM1
      by_cases hA : ∃ A ∈ M, ψp A = 0
      · obtain ⟨A, hAM, hAp⟩ := hA
        have hAM' : ¬ IsCovered g A := by simpa [hM] using hAM
        have hsub : M.filter (fun c => ψp c = 0) ⊆
            univ.filter (fun c : ZMod q => ψp c = 0 ∧ ψr c = ψr A) ∪
              univ.filter (fun c : ZMod q => ψp c = 0 ∧ ψr c = -ψr A) := by
          intro B hB
          simp only [hM, mem_filter, mem_univ, true_and, mem_union] at hB ⊢
          by_contra hne
          push Not at hne
          have hBt : ψr B ≠ ψr A := hne.1 hB.2
          have hBt' : ψr B ≠ -ψr A := hne.2 hB.2
          refine missed_triangle hq g hAM' hB.1 hCM' (hunit _ ?_ ?_) (hunit _ ?_ ?_) (hunit _ ?_ ?_)
          · simp only [map_sub, map_add, hAp, hB.2, zero_add, zero_sub, neg_ne_zero]; exact hCp
          · simp only [map_sub, map_add, hCr, sub_zero]
            intro h; exact hBt' (by linear_combination h)
          · simp only [map_sub, map_add, hAp, hB.2, sub_zero, zero_add]; exact hCp
          · simp only [map_sub, map_add, hCr, add_zero]
            intro h; exact hBt (by linear_combination -h)
          · simp only [map_add, map_neg, hAp, hB.2, neg_zero, zero_add]; exact hCp
          · simp only [map_add, map_neg, hCr, add_zero]
            intro h; exact hBt (by linear_combination h)
        have h0 : #{c ∈ M | ψp c = 0} ≤ K + K :=
          (card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add (hfib _) (hfib _)))
        have : K ≤ p * K := Nat.le_mul_of_pos_left K hp.pos
        omega
      · push Not at hA
        have h0 : #{c ∈ M | ψp c = 0} = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          exact fun c hc => hA c hc
        omega
    · push Not at hC
      have hsub : M ⊆ univ.filter (fun c : ZMod q => ψp c = 0) := by
        intro c hc; simpa using hC c hc
      exact (card_le_card hsub).trans hz0.le
  rw [hqp]
  omega

theorem minFac_primePow_mul {p r e f : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p < r) (he : 0 < e) :
    (p ^ e * r ^ f).minFac = p := by
  have hpq : p ∣ p ^ e * r ^ f := (dvd_pow_self p he.ne').mul_right _
  have hne1 : p ^ e * r ^ f ≠ 1 := by
    intro h
    have := Nat.eq_one_of_dvd_one (h ▸ hpq)
    exact hp.one_lt.ne' this
  have hm := Nat.minFac_prime hne1
  have hle : (p ^ e * r ^ f).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpq
  have hdvd := Nat.minFac_dvd (p ^ e * r ^ f)
  rcases (Nat.Prime.dvd_mul hm).mp hdvd with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hm hp).mp (hm.dvd_of_dvd_pow h)
  · have := (Nat.prime_dvd_prime_iff_eq hm hr).mp (hm.dvd_of_dvd_pow h)
    omega

/-- **Theorem A for two distinct prime factors**: for odd primes `p < r` and `e, f ≥ 1`,
`g(p^e r^f, 2) = 1 - 1/p = 1 - 1/p_min`. -/
theorem oddHit_two_twoPrimes {p r e f : ℕ} (hp : p.Prime) (hr : r.Prime) (hp2 : p ≠ 2) (hpr : p < r)
    (he : 0 < e) (hf : 0 < f) [NeZero (p ^ e * r ^ f)] :
    oddHit (p ^ e * r ^ f) 2 = 1 - 1 / ((p ^ e * r ^ f).minFac : ℚ) := by
  have hr2 : r ≠ 2 := by have := hp.two_le; omega
  have hq : Odd (p ^ e * r ^ f) :=
    (Odd.pow (hp.odd_of_ne_two hp2)).mul (Odd.pow (hr.odd_of_ne_two hr2))
  have hq1 : 1 < p ^ e * r ^ f := by
    have h1 : p ≤ p ^ e := Nat.le_self_pow he.ne' p
    have h2 : 1 ≤ r ^ f := Nat.one_le_pow _ _ hr.pos
    have := hp.two_le
    nlinarith
  refine le_antisymm (oddHit_two_le hq hq1) ?_
  rw [minFac_primePow_mul hp hr hpr he]
  have hb := le_oddHit_of (q := p ^ e * r ^ f) (j := 2) (by norm_num)
    (hitCount_two_twoPrimes hp hr hp2 hpr he hf rfl)
  refine le_trans (le_of_eq ?_) hb
  have hpq : p ∣ p ^ e * r ^ f := (dvd_pow_self p he.ne').mul_right _
  obtain ⟨m, hm⟩ := hpq
  have hdiv : (p ^ e * r ^ f) / p = m := Nat.div_eq_of_eq_mul_left hp.pos (hm.trans (mul_comm _ _))
  have hmq : m ≤ p ^ e * r ^ f := by rw [hm]; exact Nat.le_mul_of_pos_left m hp.pos
  rw [hdiv, Nat.cast_sub hmq]
  have hppos : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hq' : ((p ^ e * r ^ f : ℕ) : ℚ) = p * m := by exact_mod_cast hm
  rw [hq']
  have hm0 : (0 : ℚ) < m := by
    have : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h, mul_zero] at hm; omega
      · exact h
    exact_mod_cast this
  field_simp

theorem oddHit_congr {q q' j : ℕ} [NeZero q] [NeZero q'] (h : q = q') : oddHit q j = oddHit q' j := by
  subst h; rfl

/-- **Theorem A for every odd `q > 1` with at most two distinct prime factors**:
`g(q, 2) = 1 - 1/p_min(q)`. -/
theorem oddHit_two_of_card_primeFactors_le_two {q : ℕ} [NeZero q] (hq : Odd q) (hq1 : 1 < q)
    (h2 : q.primeFactors.card ≤ 2) : oddHit q 2 = 1 - 1 / (q.minFac : ℚ) := by
  have hq0 : q ≠ 0 := NeZero.ne q
  have hpos : 0 < q.primeFactors.card :=
    Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hq1)
  rcases (show q.primeFactors.card = 1 ∨ q.primeFactors.card = 2 by omega) with h | h
  · exact oddHit_two_primePow hq (isPrimePow_iff_card_primeFactors_eq_one.mpr h)
  · obtain ⟨x, y, hxy, hxy'⟩ := Finset.card_eq_two.mp h
    have hx : x ∈ q.primeFactors := by rw [hxy']; simp
    have hy : y ∈ q.primeFactors := by rw [hxy']; simp
    have hxp := Nat.prime_of_mem_primeFactors hx
    have hyp := Nat.prime_of_mem_primeFactors hy
    have hex : 0 < q.factorization x :=
      hxp.factorization_pos_of_dvd hq0 (Nat.dvd_of_mem_primeFactors hx)
    have hey : 0 < q.factorization y :=
      hyp.factorization_pos_of_dvd hq0 (Nat.dvd_of_mem_primeFactors hy)
    have hqxy : q = x ^ q.factorization x * y ^ q.factorization y := by
      conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hq0, hxy']
      rw [Finset.prod_pair hxy]
    have hodd : ∀ t, t.Prime → t ∣ q → t ≠ 2 := by
      rintro t ht htq rfl
      exact (Nat.not_even_iff_odd.mpr hq) (even_iff_two_dvd.mpr htq)
    have hx2 := hodd x hxp (Nat.dvd_of_mem_primeFactors hx)
    have hy2 := hodd y hyp (Nat.dvd_of_mem_primeFactors hy)
    generalize q.factorization x = a at hex hqxy
    generalize q.factorization y = b at hey hqxy
    subst hqxy
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · exact oddHit_two_twoPrimes hxp hyp hx2 hlt hex hey
    · have e : x ^ a * y ^ b = y ^ b * x ^ a := mul_comm _ _
      have : NeZero (y ^ b * x ^ a) := e ▸ inferInstance
      have key := oddHit_two_twoPrimes hyp hxp hy2 hlt hey hex
      rw [oddHit_congr e, e]
      exact key

end RamseyGoldbach
