module

public import Mathlib

@[expose] public section

/-!
# The energy of the units: `‖ν ⋆ ν‖² = ∏_{l ∣ N} (1 + (l-1)⁻³)`

For a finite commutative ring `R` let `J(z) = #{x ∈ R : x and z - x are units}` and `E(R) = ∑_z J(z)²`.
`E` is multiplicative over products of rings and invariant under ring isomorphisms, and for `R = ZMod (p^b)`
we compute it exactly. With `ν = 1_U · N/φ(N)` on `ZMod N` and the normalised convolution
`(ν ⋆ ν)(z) = N⁻¹ ∑ₓ ν(x)ν(z-x) = N/φ(N)² · J(z)`, one has `𝔼_z (ν ⋆ ν)(z)² = N · E/φ(N)⁴`, and the prime-power
value below gives `1 + (p-1)⁻³` per prime: this is `1 + η` in `NOTE_THETA3_v1_1` §2 (fact (F1)).
-/

namespace RamseyGoldbach

open Finset

section Ring

variable (R : Type*) [CommRing R] [Fintype R] [DecidableEq R]

/-- `J(z)`: the number of ways to write `z` as a sum of two units. -/
noncomputable def unitPairs (z : R) : ℕ := open Classical in #{x | IsUnit x ∧ IsUnit (z - x)}

/-- `E(R) = ∑_z J(z)²`. -/
noncomputable def unitEnergy : ℕ := ∑ z, unitPairs R z ^ 2

variable {R}
variable {S : Type*} [CommRing S] [Fintype S] [DecidableEq S]

theorem unitPairs_prod (z : R × S) : unitPairs (R × S) z = unitPairs R z.1 * unitPairs S z.2 := by
  classical
  unfold unitPairs
  rw [← card_product]
  congr 1
  ext ⟨x, y⟩
  simp [Prod.isUnit_iff, and_assoc, and_left_comm]

theorem unitEnergy_prod : unitEnergy (R × S) = unitEnergy R * unitEnergy S := by
  unfold unitEnergy
  rw [Fintype.sum_prod_type, sum_mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [unitPairs_prod, mul_pow]

theorem unitPairs_congr (e : R ≃+* S) (z : R) : unitPairs S (e z) = unitPairs R z := by
  classical
  unfold unitPairs
  rw [← card_map e.toEquiv.toEmbedding]
  congr 1
  ext y
  simp only [mem_map_equiv, mem_filter, mem_univ, true_and, RingEquiv.toEquiv_eq_coe,
    Equiv.symm_symm]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · simpa using h1.map e.symm.toRingHom
    · have := h2.map e.symm.toRingHom; simpa using this
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · simpa using h1.map e.toRingHom
    · have := h2.map e.toRingHom; simpa [map_sub] using this

theorem unitEnergy_congr (e : R ≃+* S) : unitEnergy R = unitEnergy S := by
  unfold unitEnergy
  rw [← e.toEquiv.sum_comp]
  refine sum_congr rfl fun z _ => ?_
  simp [unitPairs_congr]

end Ring

/-- **Multiplicativity.** For coprime `m, n ≥ 1`, `E(ZMod (m n)) = E(ZMod m) · E(ZMod n)`. -/
theorem unitEnergy_mul {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) :
    unitEnergy (ZMod (m * n)) = unitEnergy (ZMod m) * unitEnergy (ZMod n) := by
  rw [unitEnergy_congr (ZMod.chineseRemainder h), unitEnergy_prod]

/-! ## Counting through a surjective additive homomorphism -/

theorem card_filter_comp_surj {G H : Type*} [AddGroup G] [Fintype G] [AddGroup H] [Fintype H] [DecidableEq H]
    (f : G →+ H) (hf : Function.Surjective f) (P : H → Prop) [DecidablePred P] :
    #{x | P (f x)} * Fintype.card H = Fintype.card G * #{a | P a} := by
  classical
  have hc : ∀ a : H, #{x | f x = a} = #{x | f x = 0} := fun a =>
    AddMonoidHom.card_fiber_eq_of_mem_range f (hf a) (hf 0)
  have hsplit : ∀ Q : H → Prop, [DecidablePred Q] → #{x | Q (f x)} = #{a | Q a} * #{x | f x = 0} := by
    intro Q _
    rw [card_eq_sum_card_fiberwise (f := f) (t := univ.filter Q) (by intro x hx; simpa using hx)]
    rw [sum_congr rfl fun a ha => ?_, sum_const, smul_eq_mul]
    simp only [mem_filter, mem_univ, true_and] at ha
    rw [← hc a]
    congr 1; ext x; simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h; exact ⟨h ▸ ha, h⟩
  have hG : Fintype.card G = Fintype.card H * #{x | f x = 0} := by
    have := hsplit (fun _ => True)
    simpa using this
  rw [hsplit P, hG]; ring

theorem sum_comp_surj {G H : Type*} [AddGroup G] [Fintype G] [AddGroup H] [Fintype H] [DecidableEq H]
    (f : G →+ H) (hf : Function.Surjective f) (h : H → ℕ) :
    (∑ x, h (f x)) * Fintype.card H = Fintype.card G * ∑ a, h a := by
  classical
  have hc : ∀ a : H, #{x | f x = a} = #{x | f x = 0} := fun a =>
    AddMonoidHom.card_fiber_eq_of_mem_range f (hf a) (hf 0)
  have himg : (univ : Finset G).image f = univ := by
    ext a; simp only [mem_image, mem_univ, true_and, iff_true]; exact hf a
  have h1 : ∑ x, h (f x) = #{x | f x = 0} * ∑ a, h a := by
    rw [sum_comp, himg, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [smul_eq_mul, ← hc a]
  have h2 : Fintype.card G = Fintype.card H * #{x | f x = 0} := by
    rw [← card_univ, card_eq_sum_card_image f univ, himg]
    rw [sum_congr rfl fun a _ => hc a, sum_const, card_univ, smul_eq_mul]
  rw [h1, h2]; ring

/-! ## Prime powers -/

section PrimePower

variable {p : ℕ} [hp : Fact p.Prime] {b : ℕ}

/-- In `ZMod (p^b)` (`b ≥ 1`), `x` is a unit iff its reduction mod `p` is nonzero. -/
theorem isUnit_iff_castHom_ne_zero (hb : 0 < b) (x : ZMod (p ^ b)) :
    IsUnit x ↔ ZMod.castHom (dvd_pow_self p hb.ne') (ZMod p) x ≠ 0 := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, Ne, ZMod.natCast_eq_zero_iff]
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff hb, Nat.coprime_comm,
    hp.out.coprime_iff_not_dvd]

theorem card_ne_zero_sub_ne_zero (c : ZMod p) :
    #{a : ZMod p | a ≠ 0 ∧ c - a ≠ 0} = if c = 0 then p - 1 else p - 2 := by
  classical
  have hp2 := hp.out.two_le
  have key : #{a : ZMod p | a ≠ 0 ∧ c - a ≠ 0} = #(univ : Finset (ZMod p)) - #({0, c} : Finset (ZMod p)) := by
    rw [← card_sdiff_of_subset (subset_univ _)]
    congr 1; ext a
    simp [sub_eq_zero, eq_comm, not_or]
  rw [card_univ, ZMod.card] at key
  rw [key]
  split_ifs with h
  · simp [h]
  · rw [card_pair (Ne.symm h)]

/-- `J(z)` in `ZMod (p^b)`: `J(z) · p = p^b · (p - 1)` if `p ∣ z`, else `p^b · (p - 2)`. -/
theorem unitPairs_primePow (hb : 0 < b) (z : ZMod (p ^ b)) :
    unitPairs (ZMod (p ^ b)) z * p =
      p ^ b * (if ZMod.castHom (dvd_pow_self p hb.ne') (ZMod p) z = 0 then p - 1 else p - 2) := by
  classical
  set π := ZMod.castHom (dvd_pow_self p hb.ne') (ZMod p)
  have hsurj : Function.Surjective π.toAddMonoidHom := ZMod.ringHom_surjective π
  have h := card_filter_comp_surj π.toAddMonoidHom hsurj (fun a => a ≠ 0 ∧ π z - a ≠ 0)
  rw [ZMod.card, ZMod.card, card_ne_zero_sub_ne_zero] at h
  rw [← h]
  unfold unitPairs
  congr 2
  ext x
  simp only [mem_filter, mem_univ, true_and, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass]
  rw [isUnit_iff_castHom_ne_zero hb, isUnit_iff_castHom_ne_zero hb, map_sub]

/-- **Energy of the units of `ZMod (p^b)`.** `E · p = p^b · p^{2(b-1)} · ((p-1)² + (p-1)(p-2)²)`. -/
theorem unitEnergy_primePow (hb : 0 < b) :
    unitEnergy (ZMod (p ^ b)) * p = p ^ b * (p ^ (b - 1)) ^ 2 * ((p - 1) ^ 2 + (p - 1) * (p - 2) ^ 2) := by
  classical
  have hp0 : 0 < p := hp.out.pos
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set π := ZMod.castHom (dvd_pow_self p hb.ne') (ZMod p)
  have hsurj : Function.Surjective π.toAddMonoidHom := ZMod.ringHom_surjective π
  set g : ZMod p → ℕ := fun c => p ^ b' * (if c = 0 then p - 1 else p - 2) with hg
  have hJ : ∀ z, unitPairs (ZMod (p ^ (b' + 1))) z = g (π z) := by
    intro z
    have h := unitPairs_primePow hb z
    simp only [hg]
    have key : ∀ X : ℕ, unitPairs (ZMod (p ^ (b' + 1))) z * p = p ^ (b' + 1) * X →
        unitPairs (ZMod (p ^ (b' + 1))) z = p ^ b' * X :=
      fun X hX => Nat.eq_of_mul_eq_mul_right hp0 (hX.trans (by ring))
    exact key _ h
  have h := sum_comp_surj π.toAddMonoidHom hsurj (fun c => g c ^ 2)
  rw [ZMod.card, ZMod.card] at h
  unfold unitEnergy
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass] at h
  simp_rw [hJ]
  rw [h]
  have hsum : ∑ c : ZMod p, g c ^ 2 = (p ^ b') ^ 2 * ((p - 1) ^ 2 + (p - 1) * (p - 2) ^ 2) := by
    simp only [hg, mul_pow]
    rw [← mul_sum]
    congr 1
    simp only [apply_ite (fun t : ℕ => t ^ 2)]
    rw [sum_ite, filter_eq', filter_ne', sum_const, sum_const, card_erase_of_mem (mem_univ _), card_univ,
      ZMod.card]
    simp [smul_eq_mul]
  rw [hsum]; ring

end PrimePower

end RamseyGoldbach
