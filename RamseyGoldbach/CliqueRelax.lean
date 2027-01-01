/-
Copyright (c) 2027. Released under Apache 2.0 license.
AI disclosure: written by Claude (Anthropic), Lean seat L2, round lean1 (1 Jan 2027).
-/
module

public import RamseyGoldbach.Residue

@[expose] public section

/-!
# The clique relaxation of the residue problem, and Theorem B for `M = 2^a p^e`

Source: `p1/P3/RESULT.md` §1 (Lemma 1) and §2.1 (Theorem B, one odd prime), refereed in `p1/VP/REPORT.md` §1.

* `missed_no_clique` (Lemma 1, any `k`): for a `k`-colouring `g` of `U_M` and any `k + 1` units
  `w₀, …, w_k` (not necessarily distinct), some sum `wᵢ + wⱼ` with `i ≠ j` is covered, i.e. not in `missedSet g`.
  So the missed set contains no `K_{k+1}` of the Cayley sum graph on `U_M`.
* `two_unit_not_missed`: the missed set avoids `2 U_M` (`u + u` is always covered).
* `theoremB_one_prime` (Theorem B for `M = 2^a p^e`, any number of colours): `#D(g) · 4p ≤ M (p + 1)`,
  i.e. `|D(g)| ≤ (M/4)(1 + 1/p)`.
* `coverCount_theoremB_one_prime`: the covered share is at least `(1 - 1/p)/2`:
  `M (p - 1) ≤ coverCount g · 4p`; in particular (`p ≥ 3`) at least `1/3` of the `M/2` even classes.

This is the *residue form* only (a statement about colourings of `U_M`); nothing here is a statement about `θ_4`.
-/

namespace RamseyGoldbach

open Finset

variable {k M : ℕ}

/-- **Lemma 1 (clique relaxation).** For any `k + 1` units (repetitions allowed), two of them with distinct indices
have a covered sum. Hence the missed set of a `k`-colouring contains no `k + 1` units whose pairwise sums all lie in
it (`K_{k+1}`-freeness of the missed set in the Cayley sum graph on `U_M`). -/
theorem missed_no_clique [NeZero M] (g : ResColouring k M) (w : Fin (k + 1) → (ZMod M)ˣ) :
    ∃ i j, i ≠ j ∧ (w i : ZMod M) + w j ∉ missedSet g := by
  obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt (g ∘ w) (by simp)
  refine ⟨i, j, hij, fun hm => ?_⟩
  exact (mem_filter.mp hm).2 ⟨w i, w j, rfl, h⟩

/-- Lemma 1, negated form: there is no family of `k + 1` units all of whose pairwise sums (distinct indices) are
missed. -/
theorem missed_no_clique' [NeZero M] (g : ResColouring k M) (w : Fin (k + 1) → (ZMod M)ˣ) :
    ¬ ∀ i j, i ≠ j → (w i : ZMod M) + w j ∈ missedSet g := by
  obtain ⟨i, j, hij, h⟩ := missed_no_clique g w
  exact fun hall => h (hall i j hij)

/-- The missed set avoids `2 U_M`: `u + u` is covered. -/
theorem two_unit_not_missed [NeZero M] (g : ResColouring k M) (u : (ZMod M)ˣ) :
    (u : ZMod M) + u ∉ missedSet g := fun hm => (mem_filter.mp hm).2 ⟨u, u, rfl, rfl⟩

/-- Counting classes mod `M` through `ZMod.val`. -/
theorem card_filter_val [NeZero M] (P : ℕ → Prop) [DecidablePred P] :
    #{c : ZMod M | P c.val} = #{n ∈ range M | P n} := by
  refine card_bij (fun c _ => c.val) (fun c hc => ?_) (fun c _ c' _ h => ZMod.val_injective M h)
    (fun n hn => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hc
    exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt c), hc⟩
  · obtain ⟨hn, hP⟩ := mem_filter.mp hn
    refine ⟨(n : ZMod M), by simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hn)] using hP, ?_⟩
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hn)]

theorem card_range_modEq (M r v : ℕ) (hr : 0 < r) (hM : r ∣ M) :
    #{n ∈ range M | n ≡ v [MOD r]} = M / r := by
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hr, Nat.mod_eq_zero_of_dvd hM]
  simp

/-- The number of even classes mod an even `M` is `M / 2`. -/
theorem card_evenClasses_eq [NeZero M] (h2 : 2 ∣ M) : #(evenClasses M) = M / 2 := by
  unfold evenClasses
  rw [card_filter_val (fun n => Even n), ← card_range_modEq M 2 0 (by norm_num) h2]
  congr 1

/-- A class whose representative is `2m` with `m` coprime to `M` is covered (it is `u + u`). -/
theorem not_missed_of_two_mul_coprime [NeZero M] (g : ResColouring k M) (c : ZMod M) (m : ℕ)
    (hc : c.val = 2 * m) (hm : Nat.Coprime m M) : c ∉ missedSet g := by
  have h := two_unit_not_missed g (ZMod.unitOfCoprime m hm)
  have : ((ZMod.unitOfCoprime m hm : (ZMod M)ˣ) : ZMod M) + (ZMod.unitOfCoprime m hm : (ZMod M)ˣ) = c := by
    rw [ZMod.coe_unitOfCoprime, ← ZMod.natCast_zmod_val c, hc]; push_cast; ring
  rwa [this] at h

variable {a e p : ℕ}

/-- For `M = 2^a p^e` (`p` a prime): an even class `c` with `c.val ≡ 2 mod 4` and `p ∤ c.val`
is covered by every colouring. -/
theorem not_missed_forced [NeZero M] (hM : M = 2 ^ a * p ^ e) (hp : p.Prime)
    (g : ResColouring k M) (c : ZMod M) (h4 : c.val % 4 = 2) (hpc : ¬ p ∣ c.val) : c ∉ missedSet g := by
  obtain ⟨m, hm⟩ : ∃ m, c.val = 2 * m := ⟨c.val / 2, by omega⟩
  refine not_missed_of_two_mul_coprime g c m hm ?_
  rw [hM]
  refine Nat.Coprime.mul_right (Nat.Coprime.pow_right _ ?_) (Nat.Coprime.pow_right _ ?_)
  · rw [Nat.coprime_two_right]; rw [Nat.odd_iff]; omega
  · rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hd; apply hpc; rw [hm]; exact Dvd.dvd.mul_left hd 2

/-- An `n ≡ 2 mod 4` divisible by the odd number `p` is `≡ 2p mod 4p`. -/
theorem modEq_two_p_of (hp : p % 2 = 1) (n : ℕ) (h4 : n % 4 = 2) (hpn : p ∣ n) :
    n ≡ 2 * p [MOD 4 * p] := by
  obtain ⟨m, rfl⟩ := hpn
  have hm : m % 4 = 2 := by
    have h := Nat.mul_mod p m 4
    have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    have : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
    rcases hp4 with h1 | h1 <;> rw [h1] at h <;> interval_cases hmm : m % 4 <;> omega
  obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 2 := ⟨m / 4, by omega⟩
  have : p * (4 * j + 2) = 2 * p + (4 * p) * j := by ring
  rw [this]
  exact Nat.add_mul_mod_self_left _ _ _

/-- **Theorem B for `M = 2^a p^e`** (`p` an odd prime, `a ≥ 2`, `e ≥ 1`), for any number `k` of colours:
every `k`-colouring misses at most `(M/4)(1 + 1/p)` even classes, `#D(g) · 4p ≤ M (p + 1)`.
(Only the forced classes `2 U_M` are used.) -/
theorem theoremB_one_prime [NeZero M] (hM : M = 2 ^ a * p ^ e) (hp : p.Prime) (hp2 : p ≠ 2) (ha : 2 ≤ a)
    (he : 1 ≤ e) (g : ResColouring k M) : #(missedSet g) * (4 * p) ≤ M * (p + 1) := by
  have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have h4p : 4 * p ∣ M := by
    rw [hM]
    refine Nat.mul_dvd_mul ?_ (dvd_pow_self p (by omega))
    have h := pow_dvd_pow 2 ha; norm_num at h; exact h
  have h4 : 4 ∣ M := (Dvd.intro p rfl).trans h4p
  have hsub : missedSet g ⊆ ({c : ZMod M | c.val ≡ 0 [MOD 4] ∨ c.val ≡ 2 * p [MOD 4 * p]} : Finset (ZMod M)) := by
    intro c hc
    have hev : Even c.val := by
      have := (mem_filter.mp hc).1; simpa [evenClasses] using this
    simp only [mem_filter, mem_univ, true_and]
    by_cases h0 : c.val % 4 = 0
    · left; exact h0
    · right
      have h2 : c.val % 4 = 2 := by rw [Nat.even_iff] at hev; omega
      by_cases hpc : p ∣ c.val
      · exact modEq_two_p_of hpodd _ h2 hpc
      · exact absurd hc (not_missed_forced hM hp g c h2 hpc)
  have hcard := card_le_card hsub
  rw [card_filter_val (fun n => n ≡ 0 [MOD 4] ∨ n ≡ 2 * p [MOD 4 * p]), filter_or] at hcard
  have h1 := card_union_le {n ∈ range M | n ≡ 0 [MOD 4]} {n ∈ range M | n ≡ 2 * p [MOD 4 * p]}
  rw [card_range_modEq M 4 0 (by norm_num) h4, card_range_modEq M (4 * p) _ (by omega) h4p] at h1
  have hA : M / 4 * (4 * p) = M * p := by
    rw [← Nat.mul_assoc, Nat.div_mul_cancel h4]
  have hB : M / (4 * p) * (4 * p) = M := Nat.div_mul_cancel h4p
  calc #(missedSet g) * (4 * p) ≤ (M / 4 + M / (4 * p)) * (4 * p) :=
        Nat.mul_le_mul_right _ (hcard.trans h1)
    _ = M * (p + 1) := by rw [Nat.add_mul, hA, hB]; ring

/-- **Covered share for `M = 2^a p^e`**: every colouring covers at least `(1 - 1/p)/2` of the even classes
(`M/2` of them): `M (p - 1) ≤ coverCount g · 4p`. -/
theorem coverCount_theoremB_one_prime [NeZero M] (hM : M = 2 ^ a * p ^ e) (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : 2 ≤ a) (he : 1 ≤ e) (g : ResColouring k M) : M * (p - 1) ≤ coverCount g * (4 * p) := by
  have hB := theoremB_one_prime hM hp hp2 ha he g
  have hsum := coverCount_add_missed g
  have h2 : 2 ∣ M := by
    rw [hM]; exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _
  rw [card_evenClasses_eq h2] at hsum
  have hp1 : 1 ≤ p := hp.one_lt.le
  obtain ⟨q, rfl⟩ := h2
  have : (2 * q) / 2 = q := by omega
  rw [this] at hsum
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  nlinarith

/-- The `1/3` form (`p ≥ 3`): `M ≤ 6 · coverCount g`, i.e. at least a third of the `M/2` even classes
are covered, for `M = 2^a p^e`. -/
theorem coverCount_third_one_prime [NeZero M] (hM : M = 2 ^ a * p ^ e) (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : 2 ≤ a) (he : 1 ≤ e) (g : ResColouring k M) : M ≤ 6 * coverCount g := by
  have h := coverCount_theoremB_one_prime hM hp hp2 ha he g
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 3 := ⟨p - 3, by omega⟩
  simp only [show p' + 3 - 1 = p' + 2 by omega] at h
  nlinarith

end RamseyGoldbach
