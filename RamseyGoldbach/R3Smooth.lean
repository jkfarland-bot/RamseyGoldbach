module

public import RamseyGoldbach.R3LemmaP

@[expose] public section

/-!
# The fibre argument of Theorem 2 of `p1/P2/RESULT.md` §2

AI disclosure: written by Claude (Anthropic).

Product form. `A = ZMod 2^a` (`a ≥ 2`), `B = ZMod N` with `N` odd, and a colouring `G : A → B → Fin 3`
(the colour of the pair `(x, v)`; only pairs of units matter). For `t ∈ B` the *hit fibre* is
`Hit G t = ⋃_{v + w = t, v, w units} X(G(·, v), G(·, w)) ⊆ A`.

**`fibre_bound`.** If `2N ≤ 3 φ(N)` then `∑_t |Hit G t| ≥ 2^(a-2) · N`.

Proof (`P2` §2). Put `e(v) = |H(χ_v)| - 2^(a-2) ≥ 0`. A unit fibre `t = v + v` contains `H(χ_v)`. A non-unit fibre
`t` contains `X(χ_v, χ_{t-v})` for every `v ∈ R(t) = {v unit : t - v unit}`, of size at least
`2^(a-2) - e(v) - e(t-v)` by Lemma P; average over `R(t)` (non-empty for odd `N`). Exchanging the sums, the
weight of `e(v)` coming from the non-unit fibres is `L(v) = ∑_{t non-unit, t - v unit} 2/|R(t)|`.
Instead of the multiplicative weight lemma of `B1`/`P2` we use that `L` is invariant under multiplication by
units (so constant on the units) and that `∑_v L(v) = 2 · #(non-units)`; hence `L ≡ 2(N - φ(N))/φ(N) ≤ 1`.
-/

namespace RamseyGoldbach.R3

open Finset

/-! ## Every class mod an odd `n` is a sum of two units -/

theorem exists_unit_add_unit (n : ℕ) (hn : Odd n) (t : ZMod n) :
    ∃ v : ZMod n, IsUnit v ∧ IsUnit (t - v) := by
  revert hn t
  refine Nat.recOnPrimeCoprime ?_ ?_ ?_ n
  · intro h; exact absurd h (by decide)
  · intro p k hp hn t
    rcases k with _ | k
    · have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.mpr (pow_zero p)
      exact ⟨0, isUnit_of_subsingleton _, isUnit_of_subsingleton _⟩
    have : Fact p.Prime := ⟨hp⟩
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact Nat.not_even_iff_odd.mpr hn (Nat.even_pow.mpr ⟨even_two, k.succ_ne_zero⟩)
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
      have := Nat.le_of_dvd two_pos this
      have := hp.two_le
      omega
    simp only [Box.isUnit_iff_castP p (k + 1) k.succ_ne_zero]
    by_cases h : Box.castP p (k + 1) k.succ_ne_zero (t - 1) = 0
    · refine ⟨2, ?_, ?_⟩
      · rw [map_ofNat]; exact h2
      · rw [map_sub, map_one, sub_eq_zero] at h
        rw [map_sub, map_ofNat, h]
        norm_num
    · exact ⟨1, by simp, h⟩
  · intro b c _ _ hbc ihb ihc hn t
    have hb : Odd b := (Nat.odd_mul.mp hn).1
    have hc : Odd c := (Nat.odd_mul.mp hn).2
    set e := ZMod.chineseRemainder hbc
    obtain ⟨v1, hv1, hv1'⟩ := ihb hb (e t).1
    obtain ⟨v2, hv2, hv2'⟩ := ihc hc (e t).2
    refine ⟨e.symm (v1, v2), ?_, ?_⟩
    · rw [← isUnit_map_iff e, RingEquiv.apply_symm_apply, Prod.isUnit_iff]
      exact ⟨hv1, hv2⟩
    · rw [← isUnit_map_iff e, map_sub, RingEquiv.apply_symm_apply, Prod.isUnit_iff]
      exact ⟨hv1', hv2'⟩

/-! ## The fibre bound -/

variable {a : ℕ} (ha : 2 ≤ a) {N : ℕ} [NeZero N]

/-- `R(t)`: the units `v` with `t - v` a unit. -/
noncomputable def Rset (t : ZMod N) : Finset (ZMod N) := by
  classical
  exact (Box.unitsF (ZMod N)).filter (fun v => IsUnit (t - v))

theorem mem_Rset {t v : ZMod N} : v ∈ Rset t ↔ IsUnit v ∧ IsUnit (t - v) := by
  classical
  simp [Rset, Box.mem_unitsF]

theorem card_Rset_mul (u : (ZMod N)ˣ) (t : ZMod N) : #(Rset ((u : ZMod N) * t)) = #(Rset t) := by
  refine card_nbij' (fun v => ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * v) (fun v => (u : ZMod N) * v) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [mem_coe, mem_Rset] at hv ⊢
    refine ⟨(Units.isUnit_units_mul _ _).mpr hv.1, ?_⟩
    have : t - ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * v = ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * (u * t - v) := by
      rw [mul_sub, ← mul_assoc, Units.inv_mul, one_mul]
    rw [this]; exact (Units.isUnit_units_mul _ _).mpr hv.2
  · intro v hv
    simp only [mem_coe, mem_Rset] at hv ⊢
    refine ⟨(Units.isUnit_units_mul _ _).mpr hv.1, ?_⟩
    rw [← mul_sub]; exact (Units.isUnit_units_mul _ _).mpr hv.2
  · intro v _; simp [← mul_assoc]
  · intro v _; simp [← mul_assoc]

/-- The hit fibre over `t`. -/
noncomputable def Hit (G : ZMod (2 ^ a) → ZMod N → Fin 3) (t : ZMod N) : Finset (ZMod (2 ^ a)) := by
  classical
  exact univ.filter (fun s => ∃ v w : ZMod N, IsUnit v ∧ IsUnit w ∧ v + w = t ∧
    s ∈ Xs (fun x => G x v) (fun x => G x w))

theorem Xs_subset_Hit (G : ZMod (2 ^ a) → ZMod N → Fin 3) {v w : ZMod N} (hv : IsUnit v) (hw : IsUnit w) :
    Xs (fun x => G x v) (fun x => G x w) ⊆ Hit G (v + w) := by
  classical
  intro s hs
  simp only [Hit, mem_filter, mem_univ, true_and]
  exact ⟨v, w, hv, hw, rfl, hs⟩

include ha in
/-- **Fibre bound** (Theorem 2 of `P2`, product form): if `N` is odd and `2N ≤ 3 φ(N)`, then for every
`G : ZMod 2^a → ZMod N → Fin 3` the hit fibres have total size at least `2^(a-2) · N`. -/
theorem fibre_bound (hN : Odd N) (hφ : 2 * N ≤ 3 * Nat.totient N) (G : ZMod (2 ^ a) → ZMod N → Fin 3) :
    2 ^ (a - 2) * N ≤ ∑ t : ZMod N, #(Hit G t) := by
  classical
  set m : ℕ := 2 ^ (a - 2) with hm
  set U := Box.unitsF (ZMod N) with hUdef
  set NU := (univ : Finset (ZMod N)) \ U with hNUdef
  have hmU : ∀ {x}, x ∈ U ↔ IsUnit x := fun {x} => Box.mem_unitsF _
  have hmNU : ∀ {x}, x ∈ NU ↔ ¬ IsUnit x := fun {x} => by simp [hNUdef, hmU]
  set χ : ZMod N → ZMod (2 ^ a) → Fin 3 := fun v x => G x v with hχ
  set E : ZMod N → ℚ := fun v => (#(Xs (χ v) (χ v)) : ℚ) - m with hEdef
  have hE0 : ∀ v, 0 ≤ E v := fun v => by
    have := card_H_ge ha (χ v)
    simp only [hEdef, sub_nonneg]; exact_mod_cast this
  have hP : ∀ v w, (m : ℚ) - E v - E w ≤ #(Xs (χ v) (χ w)) := fun v w => by
    have h := lemmaP ha (χ v) (χ w)
    have h' : (3 * m : ℚ) ≤ #(Xs (χ v) (χ v)) + #(Xs (χ w) (χ w)) + #(Xs (χ v) (χ w)) := by
      exact_mod_cast h
    simp only [hEdef]; linarith
  have hr : ∀ t, (0 : ℚ) < #(Rset t) := fun t => by
    obtain ⟨v, hv, hv'⟩ := exists_unit_add_unit N hN t
    exact_mod_cast card_pos.mpr ⟨v, mem_Rset.mpr ⟨hv, hv'⟩⟩
  -- unit fibres
  have h2 : IsUnit (2 : ZMod N) := by
    have := (ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr hN)).isUnit
    simpa using this
  obtain ⟨u2, hu2⟩ := h2
  have hU : ∑ v ∈ U, ((m : ℚ) + E v) ≤ ∑ t ∈ U, (#(Hit G t) : ℚ) := by
    have hre : ∑ t ∈ U, (#(Hit G t) : ℚ) = ∑ v ∈ U, (#(Hit G (v + v)) : ℚ) := by
      symm
      refine sum_nbij' (fun v => v + v) (fun t => ((u2⁻¹ : (ZMod N)ˣ) : ZMod N) * t) ?_ ?_ ?_ ?_ ?_
      · intro v hv
        rw [hmU] at hv ⊢
        rw [← two_mul, ← hu2]; exact (Units.isUnit_units_mul _ _).mpr hv
      · intro t ht
        rw [hmU] at ht ⊢
        exact (Units.isUnit_units_mul _ _).mpr ht
      · intro v _
        rw [← two_mul, ← hu2, ← mul_assoc, Units.inv_mul, one_mul]
      · intro t _
        rw [← two_mul, ← hu2, ← mul_assoc, Units.mul_inv, one_mul]
      · intro v _; rfl
    rw [hre]
    refine sum_le_sum fun v hv => ?_
    have hvu := hmU.mp hv
    have := card_le_card (Xs_subset_Hit G hvu hvu)
    simp only [hEdef]
    have : (#(Xs (χ v) (χ v)) : ℚ) ≤ #(Hit G (v + v)) := by exact_mod_cast this
    linarith
  -- non-unit fibres
  have hNUt : ∀ t, (m : ℚ) - 2 / #(Rset t) * ∑ v ∈ Rset t, E v ≤ #(Hit G t) := by
    intro t
    have hsum : ∑ v ∈ Rset t, ((m : ℚ) - E v - E (t - v)) ≤ ∑ v ∈ Rset t, (#(Hit G t) : ℚ) := by
      refine sum_le_sum fun v hv => ?_
      obtain ⟨hv1, hv2⟩ := mem_Rset.mp hv
      have h1 := hP v (t - v)
      have h2 := card_le_card (Xs_subset_Hit G hv1 hv2)
      rw [add_sub_cancel] at h2
      have : (#(Xs (χ v) (χ (t - v))) : ℚ) ≤ #(Hit G t) := by exact_mod_cast h2
      linarith
    have hsym : ∑ v ∈ Rset t, E (t - v) = ∑ v ∈ Rset t, E v := by
      refine sum_nbij' (fun v => t - v) (fun v => t - v) ?_ ?_ ?_ ?_ ?_
      · intro v hv
        simp only [mem_Rset] at hv ⊢
        exact ⟨hv.2, by simpa using hv.1⟩
      · intro v hv
        simp only [mem_Rset] at hv ⊢
        exact ⟨hv.2, by simpa using hv.1⟩
      · intro v _; simp
      · intro v _; simp
      · intro v _; rfl
    rw [sum_sub_distrib, sum_sub_distrib, hsym, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsum
    have hrt := hr t
    set r : ℚ := (#(Rset t) : ℚ)
    set S := ∑ v ∈ Rset t, E v
    have : (m : ℚ) - 2 / r * S = (r * m - S - S) / r := by field_simp; ring
    rw [this, div_le_iff₀ hrt]
    linarith
  -- exchange of the sums
  set L : ZMod N → ℚ := fun v => ∑ t ∈ NU.filter (fun t => IsUnit (t - v)), 2 / (#(Rset t) : ℚ) with hLdef
  have hex : ∀ f : ZMod N → ZMod N → ℚ,
      ∑ t ∈ NU, ∑ v ∈ Rset t, f t v = ∑ v ∈ U, ∑ t ∈ NU.filter (fun t => IsUnit (t - v)), f t v := by
    intro f
    refine sum_comm' fun t v => ?_
    simp only [mem_Rset, mem_filter, hmU, hmNU]
    tauto
  have hexE : ∑ t ∈ NU, 2 / (#(Rset t) : ℚ) * ∑ v ∈ Rset t, E v = ∑ v ∈ U, E v * L v := by
    simp only [mul_sum]
    rw [hex (fun t v => 2 / (#(Rset t) : ℚ) * E v)]
    refine sum_congr rfl fun v _ => ?_
    simp only [hLdef, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    ring
  -- `L` is constant on the units
  have hLc : ∀ v ∈ U, L v = L 1 := by
    intro v hv
    obtain ⟨V, rfl⟩ := hmU.mp hv
    simp only [hLdef]
    refine sum_nbij' (fun t => ((V⁻¹ : (ZMod N)ˣ) : ZMod N) * t) (fun t => (V : ZMod N) * t)
      ?_ ?_ ?_ ?_ ?_
    · intro t ht
      simp only [mem_filter, hmNU] at ht ⊢
      refine ⟨fun h => ht.1 ((Units.isUnit_units_mul _ _).mp h), ?_⟩
      have : ((V⁻¹ : (ZMod N)ˣ) : ZMod N) * t - 1 = ((V⁻¹ : (ZMod N)ˣ) : ZMod N) * (t - V) := by
        rw [mul_sub, Units.inv_mul]
      rw [this]; exact (Units.isUnit_units_mul _ _).mpr ht.2
    · intro t ht
      simp only [mem_filter, hmNU] at ht ⊢
      refine ⟨fun h => ht.1 ((Units.isUnit_units_mul _ _).mp h), ?_⟩
      have : (V : ZMod N) * t - V = V * (t - 1) := by rw [mul_sub, mul_one]
      rw [this]; exact (Units.isUnit_units_mul _ _).mpr ht.2
    · intro t _; simp [← mul_assoc]
    · intro t _; simp [← mul_assoc]
    · intro t _
      have := card_Rset_mul V⁻¹ t
      rw [this]
  have hLsum : ∑ v ∈ U, L v = 2 * #NU := by
    simp only [hLdef]
    rw [← hex (fun t _ => 2 / (#(Rset t) : ℚ))]
    have h2 : ∀ t ∈ NU, ∑ _v ∈ Rset t, 2 / (#(Rset t) : ℚ) = 2 := fun t _ => by
      rw [sum_const, nsmul_eq_mul]; field_simp [(hr t).ne']
    rw [sum_congr rfl h2, sum_const, nsmul_eq_mul]; ring
  have hUcard : #U = Nat.totient N := by
    rw [hUdef, Box.card_unitsF_eq, ZMod.card_units_eq_totient]
  have hNUcard : #NU + #U = N := by
    rw [hNUdef, card_sdiff_add_card_eq_card (subset_univ _), card_univ, ZMod.card]
  have hUpos : (0 : ℚ) < #U := by
    rw [hUcard]; exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hL1 : L 1 ≤ 1 := by
    have h1 : ∑ v ∈ U, L v = #U * L 1 := by
      rw [sum_congr rfl hLc, sum_const, nsmul_eq_mul]
    rw [hLsum] at h1
    have h3 : (2 * #NU : ℚ) ≤ #U := by
      have : 2 * #NU ≤ #U := by rw [hUcard] at hNUcard ⊢; omega
      exact_mod_cast this
    nlinarith
  -- assembly
  have hsplit : ∑ t : ZMod N, (#(Hit G t) : ℚ) = ∑ t ∈ NU, (#(Hit G t) : ℚ) + ∑ t ∈ U, (#(Hit G t) : ℚ) :=
    (sum_sdiff (subset_univ U)).symm
  have hNU : ∑ t ∈ NU, ((m : ℚ) - 2 / #(Rset t) * ∑ v ∈ Rset t, E v) ≤ ∑ t ∈ NU, (#(Hit G t) : ℚ) :=
    sum_le_sum fun t _ => hNUt t
  rw [sum_sub_distrib, hexE, sum_const, nsmul_eq_mul] at hNU
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hU
  have hEL : ∑ v ∈ U, E v * L v ≤ ∑ v ∈ U, E v := by
    rw [sum_congr rfl (fun v hv => by rw [hLc v hv])]
    refine sum_le_sum fun v _ => ?_
    have := hE0 v
    nlinarith
  have hfin : ((m * N : ℕ) : ℚ) ≤ ∑ t : ZMod N, (#(Hit G t) : ℚ) := by
    rw [hsplit]
    have hN' : ((m * N : ℕ) : ℚ) = (#NU : ℚ) * m + #U * m := by
      have : (N : ℚ) = #NU + #U := by exact_mod_cast hNUcard.symm
      push_cast; rw [this]; ring
    rw [hN']
    linarith
  exact_mod_cast hfin

end RamseyGoldbach.R3
