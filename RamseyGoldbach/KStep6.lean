/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.TRLocal
public import RamseyGoldbach.Prop36
public import RamseyGoldbach.TRStep6
public import RamseyGoldbach.KSpectrum

@[expose] public section

/-!
# Lemma TR, Step 6 (TR1) at one base point `P₀`

Abstract form on `ZMod Nn`: three functions `s j` (structured) and `e j` (errors), `G j = s j + e j ≥ 0`.
If every unit `u ∈ Γ` carries a colour `g u` with `s_{g u}(p_u) ≥ a`, the structured parts are stable
under the shifts `Q d`, `d ∈ D` (`(‡)`), and the errors are small in mean square along the patterns
(goodness), then for every `N ∈ [2P₀, 2P₀ + Q)`:
`∑_j G_j ⋆ G_j (N) ≥ monoCountK Γ g (N mod Q) · |B| ((e^{-ε} a)² - 4√ε' ϖ² - ε' ϖ²)`.
-/

namespace RamseyGoldbach.TR

variable {nc : ℕ} [NeZero nc]

open Finset Real

open Classical in
/-- Monochromatic ordered pairs in `Γ` summing to `c`, for a colouring with `nc` colours. -/
noncomputable def monoCountK {Q : ℕ} [NeZero Q] (Γ : Finset (ZMod Q)) (g : ZMod Q → Fin nc)
    (c : ZMod Q) : ℕ :=
  #{p ∈ Γ ×ˢ Γ | p.1 + p.2 = c ∧ g p.1 = g p.2}

variable {Q Nn : ℕ} [NeZero Q] [NeZero Nn]

/-- The good-unit condition at `P₀`: small error along the three patterns used in Step 6. -/
def GoodAtK (Nn Q P₀ : ℕ) (e : Fin nc → ZMod Nn → ℝ) (B : Finset ℤ) (ε' ϖ : ℝ) (u : ZMod Q) : Prop :=
  ∀ j, ∑ t ∈ B, e j (ptG Nn Q P₀ u t) ^ 2 ≤ ε' * ϖ ^ 2 * B.card ∧
    ∀ k : ℤ, (k = 0 ∨ k = 1) → ∑ t ∈ B, e j (ptG Nn Q P₀ u (-k - t)) ^ 2 ≤ ε' * ϖ ^ 2 * B.card

theorem ptG_shiftK (P₀ : ℕ) (u : ZMod Q) (t : ℤ) :
    ptG Nn Q P₀ u t = ((pu Q P₀ u : ℕ) : ZMod Nn) + ((Q * t : ℤ) : ZMod Nn) := by
  unfold ptG; push_cast; ring

/-- Two representatives add up to `N` or to `N + Q`. -/
theorem pu_add_puK {P₀ N : ℕ} (hN1 : 2 * P₀ ≤ N) (hN2 : N < 2 * P₀ + Q) {u v : ZMod Q}
    (huv : u + v = (N : ZMod Q)) :
    ∃ k : ℤ, (k = 0 ∨ k = 1) ∧ ((pu Q P₀ u : ℕ) : ℤ) + (pu Q P₀ v : ℕ) = N + Q * k := by
  have h1 := pu_ge P₀ u; have h2 := pu_lt P₀ u; have h3 := pu_ge P₀ v; have h4 := pu_lt P₀ v
  have hc : (((pu Q P₀ u + pu Q P₀ v : ℕ) : ℤ) : ZMod Q) = ((N : ℤ) : ZMod Q) := by
    push_cast; rw [pu_cast, pu_cast, huv]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hc
  obtain ⟨m, hm⟩ := hc
  have hQ : (0 : ℤ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  push_cast at hm
  have hm1 : m ≤ 0 := by
    by_contra h; push Not at h
    have : (Q : ℤ) ≤ Q * m := by nlinarith
    omega
  have hm2 : -1 ≤ m := by
    by_contra h; push Not at h
    have : (Q : ℤ) * m ≤ -(Q * 2) := by nlinarith
    omega
  refine ⟨-m, by omega, by linarith⟩

/-- **Step 6 at one pair.** -/
theorem pair_boundK {s e : ZMod Nn → ℝ} {D : Finset ℤ} {B : Finset ℤ} {a ϖ ε ε' : ℝ} {P₀ N : ℕ}
    (ha : 0 ≤ a) (hε' : 0 ≤ ε')
    (hstab : ∀ d ∈ D, ∀ x, exp (-ε) * s x ≤ s (x + ((Q * d : ℤ) : ZMod Nn)))
    (hD1 : ∀ t ∈ B, t ∈ D) (hD2 : ∀ t ∈ B, ∀ k : ℤ, (k = 0 ∨ k = 1) → -k - t ∈ D)
    (hs2 : ∀ x, s x ≤ 2 * ϖ) (hN1 : 2 * P₀ ≤ N) (hN2 : N < 2 * P₀ + Q) {u v : ZMod Q}
    (huv : u + v = (N : ZMod Q)) (hu : a ≤ s (pu Q P₀ u)) (hv : a ≤ s (pu Q P₀ v))
    (hgu : ∑ t ∈ B, e (ptG Nn Q P₀ u t) ^ 2 ≤ ε' * ϖ ^ 2 * B.card)
    (hgv : ∀ k : ℤ, (k = 0 ∨ k = 1) → ∑ t ∈ B, e (ptG Nn Q P₀ v (-k - t)) ^ 2 ≤ ε' * ϖ ^ 2 * B.card) :
    B.card * ((exp (-ε) * a) ^ 2 - 4 * √ε' * ϖ ^ 2 - ε' * ϖ ^ 2) ≤
      ∑ t ∈ B, (s (ptG Nn Q P₀ u t) + e (ptG Nn Q P₀ u t)) *
        (s ((N : ZMod Nn) - ptG Nn Q P₀ u t) + e ((N : ZMod Nn) - ptG Nn Q P₀ u t)) := by
  obtain ⟨k, hk, hsum⟩ := pu_add_puK hN1 hN2 huv
  have hpt : ∀ t, (N : ZMod Nn) - ptG Nn Q P₀ u t = ptG Nn Q P₀ v (-k - t) := by
    intro t
    have := congrArg (fun z : ℤ => (z : ZMod Nn)) hsum
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_mul] at this
    unfold ptG; push_cast
    linear_combination -this
  simp_rw [hpt]
  have hea : 0 ≤ exp (-ε) * a := mul_nonneg (exp_pos _).le ha
  refine pattern_sum B (fun t => s (ptG Nn Q P₀ u t)) (fun t => e (ptG Nn Q P₀ u t))
    (fun t => s (ptG Nn Q P₀ v (-k - t))) (fun t => e (ptG Nn Q P₀ v (-k - t))) hea hε'
    (fun t ht => ?_) (fun t ht => ?_) (fun t _ => hs2 _) (fun t _ => hs2 _) hgu (hgv k hk)
  · rw [ptG_shiftK]
    exact (mul_le_mul_of_nonneg_left hu (exp_pos _).le).trans (hstab t (hD1 t ht) _)
  · rw [ptG_shiftK]
    exact (mul_le_mul_of_nonneg_left hv (exp_pos _).le).trans (hstab _ (hD2 t ht k hk) _)


open Classical in
/-- `monoCountK` counted by the first coordinate, split by colour. -/
theorem monoCount_eq_sumK (Γ : Finset (ZMod Q)) (g : ZMod Q → Fin nc) (c : ZMod Q) :
    (monoCountK Γ g c : ℝ) = ∑ j : Fin nc,
      (#(Γ.filter fun u => c - u ∈ Γ ∧ g u = j ∧ g (c - u) = j) : ℝ) := by
  have h1 : monoCountK Γ g c = #(Γ.filter fun u => c - u ∈ Γ ∧ g u = g (c - u)) := by
    unfold monoCountK
    refine card_nbij' (fun p => p.1) (fun u => (u, c - u)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hp ⊢
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
      have : p.2 = c - p.1 := by rw [← h3]; ring
      exact ⟨h1, this ▸ h2, this ▸ h4⟩
    · intro u hu
      simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hu ⊢
      exact ⟨⟨hu.1, hu.2.1⟩, by ring, hu.2.2⟩
    · intro p hp
      simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hp
      have : p.2 = c - p.1 := by rw [← hp.2.1]; ring
      exact Prod.ext rfl this.symm
    · intro u _; rfl
  rw [h1]
  have h2 : (Γ.filter fun u => c - u ∈ Γ ∧ g u = g (c - u)) =
      univ.biUnion (fun j : Fin nc => Γ.filter fun u => c - u ∈ Γ ∧ g u = j ∧ g (c - u) = j) := by
    ext u; simp only [mem_filter, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨g u, h1, h2, rfl, h3.symm⟩
    · rintro ⟨j, h1, h2, h3, h4⟩; exact ⟨h1, h2, h3.trans h4.symm⟩
  rw [h2, card_biUnion]
  · push_cast; rfl
  · intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro u hu hu'
    exact hij ((mem_filter.mp hu).2.2.1.symm.trans (mem_filter.mp hu').2.2.1)

/-- **(TR1) at one base point.** -/
theorem tr1_atK {s e : Fin nc → ZMod Nn → ℝ} (hG : ∀ j x, 0 ≤ s j x + e j x)
    {D B : Finset ℤ} {a ϖ ε ε' : ℝ} {P₀ H : ℕ}
    (ha : 0 ≤ a) (hε' : 0 ≤ ε') (hwrap : Q * (2 * H + 1) ≤ Nn) (hB : ∀ t ∈ B, |t| ≤ H)
    (hstab : ∀ j, ∀ d ∈ D, ∀ x, exp (-ε) * s j x ≤ s j (x + ((Q * d : ℤ) : ZMod Nn)))
    (hD1 : ∀ t ∈ B, t ∈ D) (hD2 : ∀ t ∈ B, ∀ k : ℤ, (k = 0 ∨ k = 1) → -k - t ∈ D)
    (hs2 : ∀ j x, s j x ≤ 2 * ϖ) (Γ : Finset (ZMod Q)) (g : ZMod Q → Fin nc)
    (hcol : ∀ u ∈ Γ, a ≤ s (g u) (pu Q P₀ u)) (hgood : ∀ u ∈ Γ, GoodAtK Nn Q P₀ e B ε' ϖ u)
    {N : ℕ} (hN1 : 2 * P₀ ≤ N) (hN2 : N < 2 * P₀ + Q) :
    (monoCountK Γ g (N : ZMod Q) : ℝ) * (B.card * ((exp (-ε) * a) ^ 2 - 4 * √ε' * ϖ ^ 2 - ε' * ϖ ^ 2)) ≤
      ∑ j, rconv (fun x => s j x + e j x) (N : ZMod Nn) := by
  classical
  rw [monoCount_eq_sumK, sum_mul]
  refine sum_le_sum fun j _ => ?_
  set P := Γ.filter fun u => (N : ZMod Q) - u ∈ Γ ∧ g u = j ∧ g ((N : ZMod Q) - u) = j
  refine le_trans ?_ (rconv_ge_pattern (P₀ := P₀) (hG j) hwrap P B hB _)
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun u hu => ?_
  obtain ⟨huΓ, hvΓ, hgu, hgv⟩ := mem_filter.mp hu
  refine pair_boundK ha hε' (hstab j) hD1 hD2 (hs2 j) hN1 hN2 (u := u) (v := (N : ZMod Q) - u)
    (by ring) (hgu ▸ hcol u huΓ) (hgv ▸ hcol _ hvΓ) ((hgood u huΓ j).1) ((hgood _ hvΓ j).2)

end RamseyGoldbach.TR
