module

public import RamseyGoldbach.LocalGen

@[expose] public section

/-!
# Lemma M (box mixture for the smooth part)

`NOTE_THETA3_v1_1` §3.3. For every `W` with `4 ∣ W` there is a box system on `ZMod W` with
the properties (M1)–(M4), two-point boxes on an event of probability
`Π' = ∏_{odd l ∣ W} (1 - 2/l)`.

* `oddSys`: at an odd prime power `l^e`, point boxes `{t}` with probability `1 - 2/l` and pair
  boxes `{t, c - t}`, `c ≡ 0 mod l`, with probability `2/l`.
* `twoSys`: at `2^a`, `a ≥ 2`, pair boxes `{t, c - t}` with `c ≡ 0 mod 4`.
* `lemmaM`: the product over the prime powers of `W`, through the Chinese remainder theorem.
-/

namespace RamseyGoldbach.Box

open Finset

set_option linter.unusedSectionVars false

section ppow

variable (p e : ℕ) [hp : Fact p.Prime] (he : e ≠ 0)

instance neZero_ppow : NeZero (p ^ e) := ⟨pow_ne_zero e hp.out.ne_zero⟩

/-- Reduction mod `p`. -/
noncomputable def castP : ZMod (p ^ e) →+* ZMod p := ZMod.castHom (dvd_pow_self p he) (ZMod p)

theorem isUnit_iff_castP (x : ZMod (p ^ e)) : IsUnit x ↔ castP p e he x ≠ 0 := by
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime,
    Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero he), castP, map_natCast, Ne,
    ZMod.natCast_eq_zero_iff, Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp.out]

/-- The residues `≡ 0 mod p`. -/
noncomputable def Ip : Finset (ZMod (p ^ e)) := univ.filter (fun c => castP p e he c = 0)

theorem mem_Ip {c : ZMod (p ^ e)} : c ∈ Ip p e he ↔ ¬ IsUnit c := by
  rw [Ip, mem_filter, isUnit_iff_castP p e he]; simp

include he in
theorem card_unitsF_ppow : (unitsF (ZMod (p ^ e))).card = p ^ (e - 1) * (p - 1) := by
  rw [card_unitsF_eq, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp.out
    (Nat.pos_of_ne_zero he)]

theorem card_Ip : (Ip p e he).card = p ^ (e - 1) := by
  have hdisj : Disjoint (unitsF (ZMod (p ^ e))) (Ip p e he) := by
    rw [disjoint_left]; intro x hx hx'
    exact (mem_Ip p e he).mp hx' ((mem_unitsF _).mp hx)
  have hun : unitsF (ZMod (p ^ e)) ∪ Ip p e he = univ := by
    ext x; simp only [mem_union, mem_unitsF, mem_Ip, mem_univ, iff_true]; tauto
  have h := card_union_of_disjoint hdisj
  rw [hun, card_univ, ZMod.card, card_unitsF_ppow p e he] at h
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  have h1 : p ^ e = p ^ (e - 1) * p := by
    rw [← pow_succ]; congr 1; omega
  generalize (Ip p e he).card = n at h ⊢
  rw [h1] at h
  generalize p ^ (e - 1) = A at h ⊢
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.mul_succ] at h
  omega

theorem hI1_ppow : ∀ t : ZMod (p ^ e), IsUnit t → ∀ c ∈ Ip p e he, IsUnit (c - t) := by
  intro t ht c hc
  rw [isUnit_iff_castP p e he] at ht ⊢
  rw [Ip, mem_filter] at hc
  rw [map_sub, hc.2, zero_sub, neg_ne_zero]; exact ht

theorem Ip_nonempty : (Ip p e he).Nonempty := ⟨0, by rw [Ip, mem_filter]; simp⟩

theorem unitsF_nonempty' : (unitsF (ZMod (p ^ e))).Nonempty := ⟨1, (mem_unitsF _).mpr isUnit_one⟩

end ppow

section odd

variable (p e : ℕ) [hp : Fact p.Prime] (he : e ≠ 0) (hp2 : p ≠ 2)

include hp2 in
theorem two_ne_zero_zmod : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  have := hp.out.two_le
  omega

include he hp2 in
theorem isUnit_two_ppow : IsUnit (2 : ZMod (p ^ e)) := by
  rw [isUnit_iff_castP p e he, map_ofNat]; exact two_ne_zero_zmod p hp2

include hp2 in
theorem hI2_odd : ∀ t : ZMod (p ^ e), IsUnit t → ∀ c ∈ Ip p e he, c - t ≠ t := by
  intro t ht c hc h
  rw [isUnit_iff_castP p e he] at ht
  rw [Ip, mem_filter] at hc
  have : c = 2 * t := by rw [two_mul]; exact eq_add_of_sub_eq h
  rw [this, map_mul, map_ofNat] at hc
  exact mul_ne_zero (two_ne_zero_zmod p hp2) ht hc.2

include hp2 in
theorem two_mul_not_mem_Ip {b : ZMod (p ^ e)} (hb : IsUnit b) : 2 * b ∉ Ip p e he := by
  rw [mem_Ip, not_not]; exact (isUnit_two_ppow p e he hp2).mul hb

include he hp2 in
theorem evensF_odd : evensF (ZMod (p ^ e)) = univ := by
  ext c
  simp only [mem_evensF, mem_univ, iff_true]
  obtain ⟨u, hu⟩ := isUnit_two_ppow p e he hp2
  exact ⟨↑u⁻¹ * c, by rw [← mul_assoc, ← hu, Units.mul_inv, one_mul]⟩

end odd

section oddsys

variable (p e : ℕ) [hp : Fact p.Prime] (he : e ≠ 0) (hp2 : p ≠ 2)

/-- The index type of the odd local system: point boxes, then pair boxes. -/
abbrev OddΩ := ↥(unitsF (ZMod (p ^ e))) ⊕ (↥(unitsF (ZMod (p ^ e))) × ↥(Ip p e he))

noncomputable def oddW : OddΩ p e he → ℝ :=
  Sum.elim (fun _ => (1 - 2 / (p : ℝ)) * (1 / ((unitsF (ZMod (p ^ e))).card : ℝ)))
    (fun _ => 2 / (p : ℝ) * (1 / (((unitsF (ZMod (p ^ e))).card : ℝ) * (Ip p e he).card)))

noncomputable def oddB : OddΩ p e he → Finset (ZMod (p ^ e)) :=
  Sum.elim (fun t => {t.1}) (fun ω => {ω.1.1, ω.2.1 - ω.1.1})

include hp2 in
theorem rho_odd (x y : ZMod (p ^ e)) :
    rho (oddW p e he) (oddB p e he) x y =
      (1 - 2 / (p : ℝ)) * (if x = y ∧ IsUnit x then (1 : ℝ) / (unitsF (ZMod (p ^ e))).card
        else 0) +
      2 / (p : ℝ) * (((if x = y ∧ IsUnit x then 2 * ((Ip p e he).card : ℝ) else 0) +
          (if IsUnit x ∧ x + y ∈ Ip p e he then 1 else 0) +
          (if IsUnit y ∧ x + y ∈ Ip p e he then 1 else 0)) /
        (4 * (unitsF (ZMod (p ^ e))).card * (Ip p e he).card)) := by
  have := rho_mix (2 / (p : ℝ)) (fun _ : unitsF (ZMod (p ^ e)) =>
    (1 : ℝ) / (unitsF (ZMod (p ^ e))).card) (fun t => {t.1})
    (fun _ : unitsF (ZMod (p ^ e)) × Ip p e he =>
      (1 : ℝ) / ((unitsF (ZMod (p ^ e))).card * (Ip p e he).card))
    (fun ω => {ω.1.1, ω.2.1 - ω.1.1}) x y
  rw [rho_point, rho_pair _ (hI1_ppow p e he) (hI2_odd p e he hp2)] at this
  exact this

include hp2 in
theorem margin_odd (x : ZMod (p ^ e)) :
    margin (oddW p e he) (oddB p e he) x =
      if IsUnit x then (1 : ℝ) / (unitsF (ZMod (p ^ e))).card else 0 := by
  have := margin_mix (2 / (p : ℝ)) (fun _ : unitsF (ZMod (p ^ e)) =>
    (1 : ℝ) / (unitsF (ZMod (p ^ e))).card) (fun t => {t.1})
    (fun _ : unitsF (ZMod (p ^ e)) × Ip p e he =>
      (1 : ℝ) / ((unitsF (ZMod (p ^ e))).card * (Ip p e he).card))
    (fun ω => {ω.1.1, ω.2.1 - ω.1.1}) x
  rw [margin_point, margin_pair _ (hI1_ppow p e he) (hI2_odd p e he hp2) (Ip_nonempty p e he)]
    at this
  refine this.trans ?_
  split_ifs <;> ring

/-- Lemma M at an odd prime power. -/
noncomputable def oddSys : BoxSys (ZMod (p ^ e)) where
  Ω := OddΩ p e he
  w := oddW p e he
  B := oddB p e he
  Ω₀ := univ.filter (fun ω => ω.isLeft)
  k₀ := 1
  pp := 1 - 2 / (p : ℝ)
  w_nonneg ω := by
    have hp3 : (3 : ℝ) ≤ p := by
      have := hp.out.two_le; exact_mod_cast (show 3 ≤ p by omega)
    have : 0 ≤ 1 - 2 / (p : ℝ) := by
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    cases ω <;> simp only [oddW, Sum.elim_inl, Sum.elim_inr] <;> positivity
  w_sum := by
    have hU : (0 : ℝ) < (unitsF (ZMod (p ^ e))).card := by
      exact_mod_cast (unitsF_nonempty' p e).card_pos
    have hI : (0 : ℝ) < (Ip p e he).card := by exact_mod_cast (Ip_nonempty p e he).card_pos
    simp only [oddW, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ,
      Fintype.card_prod, Fintype.card_coe, nsmul_eq_mul, Nat.cast_mul]
    field_simp
    ring
  B_ne ω := by cases ω <;> simp [oddB]
  B_unit ω x hx := by
    cases ω with
    | inl t =>
      simp only [oddB, Sum.elim_inl, mem_singleton] at hx
      rw [hx]; exact (mem_unitsF _).mp t.2
    | inr ω =>
      simp only [oddB, Sum.elim_inr, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (mem_unitsF _).mp ω.1.2
      · exact hI1_ppow p e he _ ((mem_unitsF _).mp ω.1.2) _ ω.2.2
  marg x hx := by rw [margin_odd p e he hp2, ite_eq_left hx]
  sumE c _ := by
    set A : ℝ := ((unitsF (ZMod (p ^ e))).card : ℝ) with hA
    set Ic : ℝ := ((Ip p e he).card : ℝ) with hIc
    set i1 : ZMod (p ^ e) → ℝ := fun x => if c = x + x ∧ IsUnit x then 1 else 0
    set i2 : ZMod (p ^ e) → ℝ := fun x => if IsUnit x then 1 else 0
    set i3 : ZMod (p ^ e) → ℝ := fun x => if IsUnit (c - x) then 1 else 0
    set jc : ℝ := if c ∈ Ip p e he then 1 else 0
    have pw : ∀ x, rho (oddW p e he) (oddB p e he) x (c - x) =
        ((1 - 2 / (p : ℝ)) * (1 / A) + 2 / (p : ℝ) * (2 * Ic) / (4 * A * Ic)) * i1 x +
          2 / (p : ℝ) / (4 * A * Ic) * jc * (i2 x + i3 x) := fun x => by
      have hcon : c = x + x → IsUnit x → c ∉ Ip p e he := fun h hx => by
        rw [h, ← two_mul]; exact two_mul_not_mem_Ip p e he hp2 hx
      have e0 : (x = c - x) ↔ (c = x + x) := by
        constructor <;> intro h
        · nth_rw 1 [h]; ring
        · rw [h]; ring
      rw [rho_odd p e he hp2, add_sub_cancel]
      simp only [i1, i2, i3, jc, e0]
      clear e0
      rw [hA, hIc]
      split_ifs <;> simp_all <;> ring
    simp_rw [pw]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib]
    obtain ⟨u, hu⟩ := isUnit_two_ppow p e he hp2
    have S1 : ∑ x, i1 x = if IsUnit c then 1 else 0 := by
      have key : ∀ x, (c = x + x ∧ IsUnit x) ↔ (x = ↑u⁻¹ * c ∧ IsUnit c) := fun x => by
        have e1 : c = x + x ↔ x = ↑u⁻¹ * c := by
          constructor
          · intro h
            rw [h, ← two_mul, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
          · intro h
            rw [h, ← two_mul, ← hu, ← mul_assoc, Units.mul_inv, one_mul]
        rw [e1]
        constructor
        · rintro ⟨h, hx⟩; refine ⟨h, ?_⟩
          rw [h] at hx; exact (Units.isUnit_units_mul _ _).mp hx
        · rintro ⟨h, hc⟩; exact ⟨h, by rw [h]; exact (Units.isUnit_units_mul _ _).mpr hc⟩
      simp only [i1, key, ite_and]
      rw [sum_ite_eq']; simp
    have S2 : ∑ x, i2 x = A := by
      simp only [i2, hA, unitsF]; rw [sum_boole]; congr
    have S3 : ∑ x, i3 x = A := by
      rw [← S2]
      exact Fintype.sum_equiv (Equiv.subLeft c) _ _ (fun x => rfl)
    rw [S1, S2, S3, evensF_odd p e he hp2, card_univ, ZMod.card]
    have hU' : A = (p : ℝ) ^ (e - 1) * (p - 1) := by
      rw [hA, card_unitsF_ppow p e he]; push_cast [Nat.cast_sub hp.out.one_lt.le]; ring
    have hI' : Ic = (p : ℝ) ^ (e - 1) := by rw [hIc, card_Ip p e he]; push_cast; ring
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    have hpe : ((p ^ e : ℕ) : ℝ) = (p : ℝ) ^ (e - 1) * p := by
      push_cast; rw [← pow_succ]; congr 1; omega
    have hq : (0 : ℝ) < (p : ℝ) ^ (e - 1) := by positivity
    have hp0 : (p : ℝ) - 1 ≠ 0 := by linarith
    rw [hpe, hU', hI']
    by_cases hc : IsUnit c
    · have : c ∉ Ip p e he := fun h => (mem_Ip p e he).mp h hc
      simp only [hc, this, jc, ite_true, ite_false]
      field_simp; ring
    · have : c ∈ Ip p e he := (mem_Ip p e he).mpr hc
      simp only [hc, this, jc, ite_true, ite_false]
      field_simp; ring
  offdiag x y b hb hxy hne := by
    rw [rho_odd p e he hp2]
    have hI : x + y ∉ Ip p e he := by rw [hxy]; exact two_mul_not_mem_Ip p e he hp2 hb
    simp [hne, hI]
  diag b hb := by
    rw [rho_odd p e he hp2]
    have hI : b + b ∉ Ip p e he := by rw [← two_mul]; exact two_mul_not_mem_Ip p e he hp2 hb
    simp only [hb, hI, and_self, and_false, ite_true, ite_false, add_zero, ZMod.card]
    rw [card_unitsF_ppow p e he, card_Ip p e he]
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    have hpe : ((p ^ e : ℕ) : ℝ) = (p : ℝ) ^ (e - 1) * p := by
      push_cast; rw [← pow_succ]; congr 1; omega
    rw [hpe]
    push_cast [Nat.cast_sub hp.out.one_lt.le]
    have : (0 : ℝ) < (p : ℝ) ^ (e - 1) := by positivity
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  card₀ ω hω := by
    simp only [mem_filter, mem_univ, true_and] at hω
    cases ω with
    | inl t => simp [oddB]
    | inr _ => simp at hω
  ev x hx := by
    rw [sum_filter, Fintype.sum_sum_type]
    simp only [Sum.isLeft_inl, Sum.isLeft_inr, ite_true, Bool.false_eq_true, ite_false,
      sum_const_zero, add_zero, oddW, oddB, Sum.elim_inl, mem_singleton, Nat.cast_one, div_one]
    rw [Finset.sum_coe_sort (unitsF (ZMod (p ^ e))) (fun t => (1 - 2 / (p : ℝ)) *
      (1 / ((unitsF (ZMod (p ^ e))).card : ℝ)) * (if x = t then 1 else 0))]
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, (mem_unitsF _).mpr hx, ite_true]
    ring

end oddsys

section two

variable (a : ℕ) (ha : 2 ≤ a)

include ha

instance fact_prime_two' : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem four_dvd_two_pow : 4 ∣ 2 ^ a := by
  have : (4 : ℕ) = 2 ^ 2 := by norm_num
  rw [this]; exact pow_dvd_pow 2 ha

/-- Reduction mod 4. -/
noncomputable def cast4 : ZMod (2 ^ a) →+* ZMod 4 := ZMod.castHom (four_dvd_two_pow a ha) (ZMod 4)

/-- Reduction mod 2 on `ZMod 4`. -/
noncomputable def g42 : ZMod 4 →+* ZMod 2 := ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)

theorem castP_eq_g42 (x : ZMod (2 ^ a)) :
    castP 2 a (by omega) x = g42 (cast4 a ha x) := by
  rw [castP, cast4, g42, ← RingHom.comp_apply, ZMod.castHom_comp]

theorem isUnit_iff_cast4 (x : ZMod (2 ^ a)) : IsUnit x ↔ g42 (cast4 a ha x) ≠ 0 := by
  rw [isUnit_iff_castP 2 a (by omega), castP_eq_g42 a ha]

/-- The residues `≡ 0 mod 4`. -/
noncomputable def I4 : Finset (ZMod (2 ^ a)) := univ.filter (fun c => cast4 a ha c = 0)

omit ha in
theorem g42_neg : ∀ u : ZMod 4, g42 u ≠ 0 → g42 (0 - u) ≠ 0 := by unfold g42; decide
omit ha in
theorem g42_two_mul : ∀ u : ZMod 4, g42 u ≠ 0 → 2 * u ≠ 0 := by decide
omit ha in
theorem g42_of_two_mul : ∀ u : ZMod 4, 2 * u ≠ 0 → g42 u ≠ 0 := by unfold g42; decide

theorem hI1_two : ∀ t : ZMod (2 ^ a), IsUnit t → ∀ c ∈ I4 a ha, IsUnit (c - t) := by
  intro t ht c hc
  rw [isUnit_iff_cast4 a ha] at ht ⊢
  rw [I4, mem_filter] at hc
  rw [map_sub, hc.2]; exact g42_neg _ ht

theorem two_mul_not_mem_I4 {b : ZMod (2 ^ a)} (hb : IsUnit b) : 2 * b ∉ I4 a ha := by
  rw [isUnit_iff_cast4 a ha] at hb
  rw [I4, mem_filter, map_mul, map_ofNat]
  exact fun h => g42_two_mul _ hb h.2

theorem hI2_two : ∀ t : ZMod (2 ^ a), IsUnit t → ∀ c ∈ I4 a ha, c - t ≠ t := by
  intro t ht c hc h
  have : c = 2 * t := by rw [two_mul]; exact eq_add_of_sub_eq h
  rw [this] at hc
  exact two_mul_not_mem_I4 a ha ht hc

theorem card_I4 : (I4 a ha).card = 2 ^ (a - 2) := by
  have surj := ZMod.castHom_surjective (four_dvd_two_pow a ha)
  have hall : ∀ u : ZMod 4, (univ.filter (fun x => cast4 a ha x = u)).card = (I4 a ha).card :=
    fun u => AddMonoidHom.card_fiber_eq_of_mem_range (cast4 a ha) (surj u) (surj 0)
  have h := card_eq_sum_card_fiberwise (f := cast4 a ha) (s := univ) (t := univ)
    (fun _ _ => mem_coe.mpr (mem_univ _))
  rw [sum_congr rfl fun u _ => hall u, sum_const, card_univ, ZMod.card, card_univ, ZMod.card,
    smul_eq_mul] at h
  have : 2 ^ a = 4 * 2 ^ (a - 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  omega

theorem I4_nonempty : (I4 a ha).Nonempty := ⟨0, by rw [I4, mem_filter]; simp⟩

theorem mem_evensF_two (x : ZMod (2 ^ a)) : x ∈ evensF (ZMod (2 ^ a)) ↔ ¬ IsUnit x := by
  rw [mem_evensF, isUnit_iff_castP 2 a (by omega), not_not]
  constructor
  · rintro ⟨r, rfl⟩
    rw [map_mul, map_ofNat]
    have : (2 : ZMod 2) = 0 := by decide
    rw [this, zero_mul]
  · intro h
    rw [castP, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at h
    obtain ⟨k, hk⟩ := h
    refine ⟨(k : ZMod (2 ^ a)), ?_⟩
    rw [← ZMod.natCast_zmod_val x, hk]; push_cast; ring

theorem card_evensF_two : (evensF (ZMod (2 ^ a))).card = 2 ^ (a - 1) := by
  have : evensF (ZMod (2 ^ a)) = Ip 2 a (by omega) := by
    ext x; rw [mem_evensF_two a ha, mem_Ip]
  rw [this, card_Ip]

/-- `2y = 0` in `ZMod 2^a` iff `y ∈ {0, 2^{a-1}}`. -/
theorem two_mul_eq_zero_iff (y : ZMod (2 ^ a)) :
    2 * y = 0 ↔ y = 0 ∨ y = ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)) := by
  have hH : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
  have hHlt : 2 ^ (a - 1) < 2 ^ a := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hv := ZMod.val_lt y
  rw [← ZMod.natCast_zmod_val y]
  have e2 : (2 : ZMod (2 ^ a)) * (y.val : ZMod (2 ^ a)) = ((2 * y.val : ℕ) : ZMod (2 ^ a)) := by
    push_cast; ring
  have hd : ∀ v : ℕ, 2 ^ a ∣ 2 * v ↔ 2 ^ (a - 1) ∣ v := fun v => by
    rw [hH]; exact Nat.mul_dvd_mul_iff_left (by norm_num)
  rw [e2, ZMod.natCast_eq_zero_iff, hd]
  have hv' : y.val < 2 * 2 ^ (a - 1) := hH ▸ hv
  constructor
  · rintro ⟨k, hk⟩
    have hk2 : k < 2 := by
      by_contra hk2; push Not at hk2
      have : 2 ^ (a - 1) * 2 ≤ 2 ^ (a - 1) * k := Nat.mul_le_mul_left _ hk2
      omega
    interval_cases k
    · left; rw [hk, mul_zero, Nat.cast_zero]
    · right; rw [hk, mul_one]
  · rintro (h | h)
    · have : y.val = 0 := by
        have := congrArg ZMod.val h
        rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hv, ZMod.val_zero] at this
      exact ⟨0, by rw [this, mul_zero]⟩
    · have := congrArg ZMod.val h
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hv, ZMod.val_natCast,
        Nat.mod_eq_of_lt hHlt] at this
      exact ⟨1, by rw [this, mul_one]⟩

theorem sum_diag_two {c : ZMod (2 ^ a)} (hc : ¬ IsUnit c) (hc4 : c ∉ I4 a ha) :
    ∑ x : ZMod (2 ^ a), (if c = x + x ∧ IsUnit x then (1 : ℝ) else 0) = 2 := by
  obtain ⟨r, rfl⟩ := (mem_evensF (ZMod (2 ^ a))).mp ((mem_evensF_two a ha c).mpr hc)
  have hr : IsUnit r := by
    rw [isUnit_iff_cast4 a ha]
    apply g42_of_two_mul
    rw [I4, mem_filter, map_mul, map_ofNat] at hc4
    exact fun h => hc4 ⟨mem_univ _, h⟩
  set h : ZMod (2 ^ a) := ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)) with hh
  have hHlt : 2 ^ (a - 1) < 2 ^ a := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hne : r ≠ r + h := by
    intro e
    have : h = 0 := by linear_combination -e
    have := congrArg ZMod.val this
    rw [hh, ZMod.val_natCast, Nat.mod_eq_of_lt hHlt, ZMod.val_zero] at this
    exact absurd this (by positivity)
  have hunit : IsUnit (r + h) := by
    rw [isUnit_iff_castP 2 a (by omega)] at hr ⊢
    rw [map_add, hh, map_natCast]
    have : ((2 ^ (a - 1) : ℕ) : ZMod 2) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]; exact dvd_pow_self 2 (by omega)
    rw [this, add_zero]; exact hr
  have key : ∀ x, (2 * r = x + x ∧ IsUnit x) ↔ (x = r ∨ x = r + h) := fun x => by
    have e : 2 * r = x + x ↔ (x - r = 0 ∨ x - r = h) := by
      rw [← two_mul_eq_zero_iff a ha]
      constructor
      · intro e; linear_combination -e
      · intro e; linear_combination -e
    rw [e, sub_eq_zero, sub_eq_iff_eq_add']
    constructor
    · rintro ⟨h1, _⟩; exact h1
    · rintro (h1 | h1)
      · exact ⟨Or.inl h1, h1 ▸ hr⟩
      · exact ⟨Or.inr h1, h1 ▸ hunit⟩
  simp only [key]
  rw [sum_boole]
  have : univ.filter (fun x : ZMod (2 ^ a) => x = r ∨ x = r + h) = {r, r + h} := by
    ext x; simp
  rw [this, Finset.card_pair hne]; norm_num

/-- Lemma M at `2^a`, `a ≥ 2`: pair boxes `{t, c - t}` with `c ≡ 0 mod 4`. -/
noncomputable def twoSys : BoxSys (ZMod (2 ^ a)) where
  Ω := ↥(unitsF (ZMod (2 ^ a))) × ↥(I4 a ha)
  w _ := 1 / (((unitsF (ZMod (2 ^ a))).card : ℝ) * (I4 a ha).card)
  B ω := {ω.1.1, ω.2.1 - ω.1.1}
  Ω₀ := univ
  k₀ := 2
  pp := 1
  w_nonneg _ := by positivity
  w_sum := by
    have hU : (0 : ℝ) < (unitsF (ZMod (2 ^ a))).card := by
      exact_mod_cast (unitsF_nonempty' 2 a).card_pos
    have hI : (0 : ℝ) < (I4 a ha).card := by exact_mod_cast (I4_nonempty a ha).card_pos
    simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_coe, nsmul_eq_mul,
      Nat.cast_mul]
    field_simp
  B_ne ω := by simp
  B_unit ω x hx := by
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (mem_unitsF _).mp ω.1.2
    · exact hI1_two a ha _ ((mem_unitsF _).mp ω.1.2) _ ω.2.2
  marg x hx := by
    rw [margin_pair _ (hI1_two a ha) (hI2_two a ha) (I4_nonempty a ha), ite_eq_left hx]
  sumE c hc := by
    have hcu : ¬ IsUnit c := (mem_evensF_two a ha c).mp hc
    set A : ℝ := ((unitsF (ZMod (2 ^ a))).card : ℝ) with hA
    set Ic : ℝ := ((I4 a ha).card : ℝ) with hIc
    set i1 : ZMod (2 ^ a) → ℝ := fun x => if c = x + x ∧ IsUnit x then 1 else 0
    set i2 : ZMod (2 ^ a) → ℝ := fun x => if IsUnit x then 1 else 0
    set i3 : ZMod (2 ^ a) → ℝ := fun x => if IsUnit (c - x) then 1 else 0
    set jc : ℝ := if c ∈ I4 a ha then 1 else 0
    have pw : ∀ x, rho (fun _ : ↥(unitsF (ZMod (2 ^ a))) × ↥(I4 a ha) =>
        1 / (((unitsF (ZMod (2 ^ a))).card : ℝ) * (I4 a ha).card))
        (fun ω => {ω.1.1, ω.2.1 - ω.1.1}) x (c - x) =
        (2 * Ic * i1 x + jc * (i2 x + i3 x)) / (4 * A * Ic) := fun x => by
      have e0 : (x = c - x) ↔ (c = x + x) := by
        constructor <;> intro h
        · nth_rw 1 [h]; ring
        · rw [h]; ring
      rw [rho_pair _ (hI1_two a ha) (hI2_two a ha), add_sub_cancel]
      simp only [i1, i2, i3, jc, e0]
      clear e0
      rw [hA, hIc]
      split_ifs <;> simp_all <;> ring
    refine (sum_congr rfl fun x _ => pw x).trans ?_
    rw [← sum_div, sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib]
    have S2 : ∑ x, i2 x = A := by
      simp only [i2, hA, unitsF]; rw [sum_boole]; congr
    have S3 : ∑ x, i3 x = A := by
      rw [← S2]
      exact Fintype.sum_equiv (Equiv.subLeft c) _ _ (fun x => rfl)
    rw [S2, S3, card_evensF_two a ha]
    have hA' : A = (2 : ℝ) ^ (a - 1) := by
      rw [hA, card_unitsF_ppow 2 a (by omega)]; norm_num
    have hI' : Ic = (2 : ℝ) ^ (a - 2) := by rw [hIc, card_I4 a ha]; push_cast; ring
    have h21 : (2 : ℝ) ^ (a - 1) = 2 * 2 ^ (a - 2) := by
      rw [← pow_succ']; congr 1; omega
    have hq : (0 : ℝ) < (2 : ℝ) ^ (a - 2) := by positivity
    by_cases hc4 : c ∈ I4 a ha
    · have S1 : ∑ x, i1 x = 0 := by
        refine sum_eq_zero fun x _ => ?_
        simp only [i1]
        rw [ite_eq_right]
        rintro ⟨h1, h2⟩
        exact two_mul_not_mem_I4 a ha h2 (by rw [two_mul, ← h1]; exact hc4)
      simp only [S1, jc, hc4, ite_true]
      push_cast
      rw [hA', hI', h21]
      field_simp; ring
    · have S1 : ∑ x, i1 x = 2 := sum_diag_two a ha hcu hc4
      simp only [S1, jc, hc4, ite_false]
      push_cast
      rw [hA', hI', h21]
      field_simp; ring
  offdiag x y b hb hxy hne := by
    rw [rho_pair _ (hI1_two a ha) (hI2_two a ha)]
    have hI : x + y ∉ I4 a ha := by rw [hxy]; exact two_mul_not_mem_I4 a ha hb
    simp [hne, hI]
  diag b hb := by
    rw [rho_pair _ (hI1_two a ha) (hI2_two a ha)]
    have hI : b + b ∉ I4 a ha := by rw [← two_mul]; exact two_mul_not_mem_I4 a ha hb
    simp only [hb, hI, and_self, and_false, ite_true, ite_false, add_zero, ZMod.card]
    rw [card_unitsF_ppow 2 a (by omega)]
    have hI0 : (0 : ℝ) < (I4 a ha).card := by exact_mod_cast (I4_nonempty a ha).card_pos
    have h2a : ((2 ^ a : ℕ) : ℝ) = 2 * (2 : ℝ) ^ (a - 1) := by
      push_cast; rw [← pow_succ']; congr 1; omega
    rw [h2a]
    norm_num
    field_simp
    ring
  card₀ ω _ := Finset.card_pair (hI2_two a ha _ ((mem_unitsF _).mp ω.1.2) _ ω.2.2).symm
  ev x hx := by
    have hm := margin_pair _ (hI1_two a ha) (hI2_two a ha) (I4_nonempty a ha) x
    rw [ite_eq_left hx] at hm
    rw [← hm]
    unfold margin
    refine sum_congr rfl fun ω _ => ?_
    rw [Finset.card_pair (hI2_two a ha _ ((mem_unitsF _).mp ω.1.2) _ ω.2.2).symm]

end two

/-! ## Assembly over the prime powers -/

theorem unitsF_zmod_one : unitsF (ZMod 1) = univ := by
  ext x; simp only [mem_unitsF, mem_univ, iff_true]; exact isUnit_of_subsingleton x

theorem evensF_zmod_one : evensF (ZMod 1) = univ := by
  ext x; simp only [mem_evensF, mem_univ, iff_true]; exact ⟨0, Subsingleton.elim _ _⟩

/-- The trivial box system on `ZMod 1`. -/
noncomputable def oneSys : BoxSys (ZMod 1) where
  Ω := Unit
  w _ := 1
  B _ := {0}
  Ω₀ := univ
  k₀ := 1
  pp := 1
  w_nonneg _ := zero_le_one
  w_sum := by simp
  B_ne _ := singleton_nonempty _
  B_unit _ x _ := isUnit_of_subsingleton x
  marg x _ := by
    rw [unitsF_zmod_one]; unfold margin
    simp [Subsingleton.elim x 0]
  sumE c _ := by
    rw [evensF_zmod_one]; unfold rho
    simp [Subsingleton.elim _ (0 : ZMod 1)]
  offdiag x y _ _ _ hne := absurd (Subsingleton.elim x y) hne
  diag b _ := by unfold rho; simp [Subsingleton.elim b 0]
  card₀ _ _ := card_singleton _
  ev x _ := by rw [unitsF_zmod_one]; simp [Subsingleton.elim x 0]

/-- Lemma M for odd moduli: the event (all coordinates on the point branch) has one-point
boxes and probability `∏_{l ∣ m} (1 - 2/l)`. -/
theorem lemmaM_odd : ∀ m : ℕ, Odd m → ∀ [NeZero m],
    ∃ S : BoxSys (ZMod m), S.k₀ = 1 ∧ S.pp = ∏ l ∈ m.primeFactors, (1 - 2 / (l : ℝ)) := by
  intro m
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    intro hm _
    have : Fact p.Prime := ⟨hp⟩
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact Nat.not_even_iff_odd.mpr hm (Nat.even_pow.mpr ⟨even_two, hn.ne'⟩)
    refine ⟨oddSys p n hn.ne' hp2, rfl, ?_⟩
    rw [Nat.primeFactors_prime_pow hn.ne' hp, prod_singleton]
    rfl
  | zero => intro hm; exact absurd hm (by decide)
  | one => intro _ _; exact ⟨oneSys, rfl, by simp [oneSys]⟩
  | coprime a b ha1 hb1 hab iha ihb =>
    intro hm _
    have : NeZero a := ⟨by omega⟩
    have : NeZero b := ⟨by omega⟩
    obtain ⟨ha', hb'⟩ := Nat.odd_mul.mp hm
    obtain ⟨Sa, ka, pa⟩ := iha ha'
    obtain ⟨Sb, kb, pb⟩ := ihb hb'
    refine ⟨(Sa.prod Sb).transport (ZMod.chineseRemainder hab), ?_, ?_⟩
    · show Sa.k₀ * Sb.k₀ = 1
      rw [ka, kb]
    · show Sa.pp * Sb.pp = _
      rw [pa, pb, Nat.Coprime.primeFactors_mul hab, prod_union hab.disjoint_primeFactors]

/-- **Lemma M.** For `4 ∣ W` there is a box system on `ZMod W` with (M1)–(M4), whose event
consists of two-point boxes and has probability `Π' = ∏_{odd l ∣ W} (1 - 2/l)`. -/
theorem lemmaM (W : ℕ) [NeZero W] (hW : 4 ∣ W) :
    ∃ S : BoxSys (ZMod W), S.k₀ = 2 ∧
      S.pp = ∏ l ∈ W.primeFactors.erase 2, (1 - 2 / (l : ℝ)) := by
  obtain ⟨k, m, hm, hWkm⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne W)
  have hk : 2 ≤ k := by
    by_contra hk
    push Not at hk
    interval_cases k
    · rw [hWkm, pow_zero, one_mul] at hW
      exact Nat.not_even_iff_odd.mpr hm (even_iff_two_dvd.mpr (dvd_trans (by norm_num) hW))
    · rw [hWkm, pow_one] at hW
      obtain ⟨j, hj⟩ := hW
      obtain ⟨i, rfl⟩ := hm
      omega
  have hcop : Nat.Coprime (2 ^ k) m := (Nat.coprime_two_left.mpr hm).pow_left k
  have : NeZero m := ⟨by rintro rfl; exact absurd hm (by decide)⟩
  obtain ⟨Sm, km, pm⟩ := lemmaM_odd m hm
  subst hWkm
  refine ⟨((twoSys k hk).prod Sm).transport (ZMod.chineseRemainder hcop), ?_, ?_⟩
  · show 2 * Sm.k₀ = 2
    rw [km]
  · show 1 * Sm.pp = _
    rw [one_mul, pm, Nat.Coprime.primeFactors_mul hcop,
      Nat.primeFactors_prime_pow (by omega) Nat.prime_two]
    congr 1
    ext l
    simp only [mem_erase, mem_union, mem_singleton]
    constructor
    · intro hl
      refine ⟨?_, Or.inr hl⟩
      rintro rfl
      exact Nat.not_even_iff_odd.mpr hm (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hl))
    · rintro ⟨h2, h | h⟩
      · exact absurd h h2
      · exact h

end RamseyGoldbach.Box
