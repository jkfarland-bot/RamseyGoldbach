module

public import RamseyGoldbach.LemmaM

@[expose] public section

/-!
# The 2-adic pair lemma (Lemma P of `p1/P2/RESULT.md` §1)

AI disclosure: written by Claude (Anthropic).

Let `a ≥ 2` and `A = ZMod 2^a`. For colourings `α β : A → Fin 3` (only their values on units matter) put
`X(α, β) = {x + y : x, y units of A, α x = β y}` and `H(α) = X(α, α)`.

**Lemma P.** `|H(α)| + |H(β)| + |X(α, β)| ≥ 3 · 2^(a-2)` (`lemmaP`).

In the 2-adic coordinates `u = 1 + 2y` (`y ∈ Z/2^(a-1)`) used in `P2` this is the statement
`|H(α)| + |H(β)| + |X(α,β)| ≥ 3n/2` with `n = 2^(a-1)`; here it is stated directly on `ZMod 2^a`.
The proof is the one of `P2`: split the units by their class mod `4` (`y` even ↔ `u ≡ 1`, `y` odd ↔ `u ≡ 3`),
use that every class `≡ 2 mod 4` is `u + u`, and a pigeonhole plus translation on the classes `≡ 0 mod 4`.
-/

namespace RamseyGoldbach.R3

open Finset

variable {a : ℕ} (ha : 2 ≤ a)

theorem four_dvd_two_pow (ha : 2 ≤ a) : 4 ∣ 2 ^ a := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
  exact ⟨2 ^ b, by ring⟩

/-- Reduction mod `4`. -/
noncomputable def q4 : ZMod (2 ^ a) →+* ZMod 4 := ZMod.castHom (four_dvd_two_pow ha) (ZMod 4)

theorem z4_unit : ∀ z : ZMod 4, ZMod.castHom (show 2 ∣ 4 by norm_num) (ZMod 2) z ≠ 0 ↔ z = 1 ∨ z = 3 := by
  decide

theorem isUnit_iff_q4 (x : ZMod (2 ^ a)) : IsUnit x ↔ q4 ha x = 1 ∨ q4 ha x = 3 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Box.isUnit_iff_castP 2 a (by omega)]
  have h := congrArg (fun f => f x) (ZMod.castHom_comp (show 2 ∣ 4 by norm_num) (four_dvd_two_pow ha))
  simp only [RingHom.comp_apply] at h
  have hc : Box.castP 2 a (by omega) x = ZMod.castHom (show 2 ∣ 4 by norm_num) (ZMod 2) (q4 ha x) := by
    rw [q4, h]; rfl
  rw [hc]
  exact z4_unit _

/-- The elements of `ZMod 2^a` in a given class mod `4`. -/
noncomputable def cls (k : ZMod 4) : Finset (ZMod (2 ^ a)) := univ.filter (fun x => q4 ha x = k)

theorem mem_cls {k : ZMod 4} {x : ZMod (2 ^ a)} : x ∈ cls ha k ↔ q4 ha x = k := by
  simp [cls]

theorem card_cls (k : ZMod 4) : #(cls ha k) = 2 ^ (a - 2) := by
  have step : ∀ k : ZMod 4, #(cls ha (k + 1)) = #(cls ha k) := fun k => by
    symm
    refine card_nbij (· + 1) ?_ ?_ ?_
    · intro x hx
      simp only [mem_coe, mem_cls] at hx ⊢
      rw [map_add, map_one, hx]
    · intro x _ y _ h; simpa using h
    · intro y hy
      refine ⟨y - 1, ?_, by simp⟩
      simp only [mem_coe, mem_cls] at hy ⊢
      rw [map_sub, map_one, hy]; ring
  have hall : ∀ n : ℕ, #(cls ha (n : ZMod 4)) = #(cls ha 0) := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, step, ih]
  have hk : ∀ k : ZMod 4, #(cls ha k) = #(cls ha 0) := fun k => by
    rw [← ZMod.natCast_zmod_val k]; exact hall _
  have htot : #(univ : Finset (ZMod (2 ^ a))) = ∑ k : ZMod 4, #(cls ha k) := by
    rw [card_eq_sum_card_fiberwise (f := q4 ha) (t := univ) (fun _ _ => mem_univ _)]
    rfl
  rw [card_univ, ZMod.card, sum_congr rfl (fun k _ => hk k), sum_const, card_univ, ZMod.card,
    smul_eq_mul] at htot
  have h4 : 2 ^ a = 4 * 2 ^ (a - 2) := by
    conv_lhs => rw [show a = a - 2 + 2 by omega]
    rw [pow_add]; ring
  rw [hk k]
  omega

/-- `X(α, β)`: the sums `x + y` of two units with `α x = β y`. -/
noncomputable def Xs (α β : ZMod (2 ^ a) → Fin 3) : Finset (ZMod (2 ^ a)) := by
  classical
  exact univ.filter (fun s => ∃ x y : ZMod (2 ^ a), IsUnit x ∧ IsUnit y ∧ x + y = s ∧ α x = β y)

theorem mem_Xs {α β : ZMod (2 ^ a) → Fin 3} {s : ZMod (2 ^ a)} :
    s ∈ Xs α β ↔ ∃ x y : ZMod (2 ^ a), IsUnit x ∧ IsUnit y ∧ x + y = s ∧ α x = β y := by
  classical
  simp [Xs]

theorem q4_of_mem_Xs {α β : ZMod (2 ^ a) → Fin 3} {s : ZMod (2 ^ a)} (hs : s ∈ Xs α β) :
    q4 ha s = 0 ∨ q4 ha s = 2 := by
  obtain ⟨x, y, hx, hy, rfl, -⟩ := mem_Xs.mp hs
  rw [isUnit_iff_q4 ha] at hx hy
  rw [map_add]
  generalize q4 ha x = u at hx; generalize q4 ha y = v at hy
  revert u v; decide

include ha in
/-- A sum of two units of `ZMod 2^a` is not a unit. -/
theorem not_isUnit_of_mem_Xs {α β : ZMod (2 ^ a) → Fin 3} {s : ZMod (2 ^ a)} (hs : s ∈ Xs α β) :
    ¬ IsUnit s := by
  rw [isUnit_iff_q4 ha]
  rcases q4_of_mem_Xs ha hs with h | h <;> rw [h] <;> decide

theorem cls2_subset (γ δ : ZMod (2 ^ a) → Fin 3) (h : ∀ x, IsUnit x → γ x = δ x) :
    cls ha 2 ⊆ Xs γ δ := by
  intro s hs
  rw [mem_cls] at hs
  have hnu : ¬ IsUnit s := by rw [isUnit_iff_q4 ha, hs]; decide
  rw [← Box.mem_evensF_two a ha, Box.mem_evensF] at hnu
  obtain ⟨r, rfl⟩ := hnu
  have hr : IsUnit r := by
    rw [isUnit_iff_q4 ha]
    rw [map_mul, map_ofNat] at hs
    generalize q4 ha r = z at hs; revert z; decide
  exact mem_Xs.mpr ⟨r, r, hr, hr, (two_mul r).symm, h r hr⟩

include ha in
theorem card_H_ge (γ : ZMod (2 ^ a) → Fin 3) : 2 ^ (a - 2) ≤ #(Xs γ γ) := by
  rw [← card_cls ha 2]; exact card_le_card (cls2_subset ha γ γ (fun _ _ => rfl))

theorem fin3_eq (p q r s : Fin 3) (hrs : r ≠ s) (h1 : p ≠ r) (h2 : p ≠ s) (h3 : q ≠ r) (h4 : q ≠ s) :
    p = q := by
  revert p q r s; decide

/-- The case step of Lemma P: a unit `w` in class `j` with `α w ≠ β w`. -/
theorem lemmaP_case (α β : ZMod (2 ^ a) → Fin 3) (i j : ZMod 4) (hi : i = 1 ∨ i = 3) (hj : j = 1 ∨ j = 3)
    (hii : i + i = 2) (hij : i + j = 0) (w : ZMod (2 ^ a)) (hw : q4 ha w = j) (hne : α w ≠ β w) :
    2 ^ (a - 2) ≤ #(Xs α β ∩ cls ha 2) + #((Xs α α ∪ Xs β β ∪ Xs α β) ∩ cls ha 0) := by
  classical
  set G := Xs α α ∪ Xs β β ∪ Xs α β with hG
  have hwu : IsUnit w := (isUnit_iff_q4 ha w).mpr (hw ▸ hj)
  have hiu : ∀ x ∈ cls ha i, IsUnit x := fun x hx => (isUnit_iff_q4 ha x).mpr ((mem_cls ha).mp hx ▸ hi)
  set R := (cls ha i).filter (fun x => x + w ∉ G) with hRdef
  have hR : ∀ x ∈ R, α x ≠ α w ∧ α x ≠ β w ∧ β x ≠ α w ∧ β x ≠ β w := by
    intro x hx
    rw [hRdef, mem_filter] at hx
    obtain ⟨hxc, hxG⟩ := hx
    have hxu := hiu x hxc
    refine ⟨fun h => hxG ?_, fun h => hxG ?_, fun h => hxG ?_, fun h => hxG ?_⟩
    · exact mem_union_left _ (mem_union_left _ (mem_Xs.mpr ⟨x, w, hxu, hwu, rfl, h⟩))
    · exact mem_union_right _ (mem_Xs.mpr ⟨x, w, hxu, hwu, rfl, h⟩)
    · exact mem_union_right _ (mem_Xs.mpr ⟨w, x, hwu, hxu, add_comm _ _, h.symm⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_Xs.mpr ⟨x, w, hxu, hwu, rfl, h⟩))
  have hRR : ∀ x ∈ R, ∀ y ∈ R, α x = β y := fun x hx y hy => by
    obtain ⟨h1, h2, -, -⟩ := hR x hx
    obtain ⟨-, -, h3, h4⟩ := hR y hy
    exact fin3_eq _ _ _ _ hne h1 h2 h3 h4
  have hRsub : R ⊆ cls ha i := filter_subset _ _
  -- part 1: translation by `w`
  have p1 : #(cls ha i \ R) ≤ #(G ∩ cls ha 0) := by
    refine card_le_card_of_injOn (· + w) ?_ ?_
    · intro x hx
      simp only [mem_coe, mem_sdiff, hRdef, mem_filter, not_and, not_not] at hx
      simp only [mem_coe, mem_inter, mem_cls]
      refine ⟨hx.2 hx.1, ?_⟩
      rw [map_add, (mem_cls ha).mp hx.1, hw, hij]
    · intro x _ y _ h; simpa using h
  -- part 2: translation by an element of `R`
  have p2 : #R ≤ #(Xs α β ∩ cls ha 2) := by
    rcases R.eq_empty_or_nonempty with h | ⟨r0, hr0⟩
    · rw [h]; simp
    refine card_le_card_of_injOn (· + r0) ?_ ?_
    · intro x hx
      simp only [mem_coe, mem_inter, mem_cls] at hx ⊢
      refine ⟨mem_Xs.mpr ⟨x, r0, hiu x (hRsub hx), hiu r0 (hRsub hr0), rfl, hRR x hx r0 hr0⟩, ?_⟩
      rw [map_add, (mem_cls ha).mp (hRsub hx), (mem_cls ha).mp (hRsub hr0), hii]
    · intro x _ y _ h; simpa using h
  have hsd := card_sdiff_add_card_eq_card hRsub
  have hci := card_cls ha i
  omega

include ha in
/-- **Lemma P** (`p1/P2/RESULT.md` §1): for all `α β : ZMod 2^a → Fin 3`, `a ≥ 2`,
`|H(α)| + |H(β)| + |X(α,β)| ≥ 3 · 2^(a-2)`, where `X(α,β)` is the set of sums `x + y` of units with
`α x = β y` and `H(α) = X(α,α)`. -/
theorem lemmaP (α β : ZMod (2 ^ a) → Fin 3) :
    3 * 2 ^ (a - 2) ≤ #(Xs α α) + #(Xs β β) + #(Xs α β) := by
  classical
  set G := Xs α α ∪ Xs β β ∪ Xs α β with hG
  have key : 2 ^ (a - 2) ≤ #(Xs α β ∩ cls ha 2) + #(G ∩ cls ha 0) := by
    by_cases h1 : ∃ w, q4 ha w = 3 ∧ α w ≠ β w
    · obtain ⟨w, hw, hne⟩ := h1
      exact lemmaP_case ha α β 1 3 (by decide) (by decide) (by decide) (by decide) w hw hne
    by_cases h2 : ∃ w, q4 ha w = 1 ∧ α w ≠ β w
    · obtain ⟨w, hw, hne⟩ := h2
      exact lemmaP_case ha α β 3 1 (by decide) (by decide) (by decide) (by decide) w hw hne
    push Not at h1 h2
    have hab : ∀ x, IsUnit x → α x = β x := fun x hx => by
      rcases (isUnit_iff_q4 ha x).mp hx with h | h
      · exact h2 x h
      · exact h1 x h
    have hsub : cls ha 2 ⊆ Xs α β ∩ cls ha 2 :=
      subset_inter (cls2_subset ha α β hab) (subset_refl _)
    have := card_le_card hsub
    rw [card_cls] at this
    omega
  -- splitting each set into its classes `2` and `0` mod 4
  have hdisj : ∀ S : Finset (ZMod (2 ^ a)), Disjoint (S ∩ cls ha 2) (S ∩ cls ha 0) := fun S => by
    rw [disjoint_left]
    intro x h1 h2
    have := (mem_cls ha).mp (mem_inter.mp h1).2
    rw [(mem_cls ha).mp (mem_inter.mp h2).2] at this
    exact absurd this (by decide)
  have hsplit : ∀ S : Finset (ZMod (2 ^ a)), #(S ∩ cls ha 2) + #(S ∩ cls ha 0) ≤ #S := fun S => by
    rw [← card_union_of_disjoint (hdisj S)]
    exact card_le_card (union_subset inter_subset_left inter_subset_left)
  have hHa : Xs α α ∩ cls ha 2 = cls ha 2 :=
    inter_eq_right.mpr (cls2_subset ha α α (fun _ _ => rfl))
  have hHb : Xs β β ∩ cls ha 2 = cls ha 2 :=
    inter_eq_right.mpr (cls2_subset ha β β (fun _ _ => rfl))
  have sa := hsplit (Xs α α)
  have sb := hsplit (Xs β β)
  have sx := hsplit (Xs α β)
  rw [hHa, card_cls] at sa
  rw [hHb, card_cls] at sb
  have hG0 : #(G ∩ cls ha 0) ≤ #(Xs α α ∩ cls ha 0) + #(Xs β β ∩ cls ha 0) + #(Xs α β ∩ cls ha 0) := by
    rw [hG, union_inter_distrib_right, union_inter_distrib_right]
    have h1 := card_union_le (Xs α α ∩ cls ha 0 ∪ Xs β β ∩ cls ha 0) (Xs α β ∩ cls ha 0)
    have h2 := card_union_le (Xs α α ∩ cls ha 0) (Xs β β ∩ cls ha 0)
    omega
  omega

end RamseyGoldbach.R3
