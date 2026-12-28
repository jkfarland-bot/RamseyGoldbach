/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.TREnergy

@[expose] public section

/-!
# Lemma TR, Step 4: Dirichlet's box principle on `ZMod M`

* `box_fiber`: among `0, …, H` there are `≥ (H+1)/n^{|S|}` numbers whose multiples `θ t`,
  `θ ∈ S`, lie pairwise within `1/n` of each other.
* `dirichlet`: there is `1 ≤ k₀ ≤ n^{|S|}` with `‖θ k₀/M‖ < 1/n` for all `θ ∈ S`.
* `bohr_card`: the Bohr set `{t ∈ [-H, H] : ‖θ t/M‖ < 1/n ∀ θ ∈ S}` has `≥ (H+1)/n^{|S|}` points.
-/

namespace RamseyGoldbach.Kernel

open Finset Real

variable {M : ℕ} [NeZero M]

theorem nrm_sub_lt_of_box {n : ℕ} (hn : 0 < n) (a b : ZMod M)
    (h : n * a.val / M = n * b.val / M) : nrm (a - b) < 1 / n := by
  have hM0 : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  -- `|a.val - b.val| < M / n`
  have key : ∀ x y : ZMod M, n * x.val / M = n * y.val / M → y.val ≤ x.val →
      n * (x.val - y.val) < M := by
    intro x y hxy hyx
    have h1 := Nat.div_add_mod (n * x.val) M
    have h2 := Nat.div_add_mod (n * y.val) M
    have h3 := Nat.mod_lt (n * x.val) hM0
    have h4 : n * (x.val - y.val) = n * x.val - n * y.val := Nat.mul_sub _ _ _
    rw [hxy] at h1
    have : n * y.val ≤ n * x.val := Nat.mul_le_mul_left _ hyx
    omega
  have habs : ∀ x y : ZMod M, n * x.val / M = n * y.val / M → n * absZ (x - y) < M := by
    intro x y hxy
    rcases le_total y.val x.val with hyx | hxy'
    · have h1 := key x y hxy hyx
      have : absZ (x - y) ≤ x.val - y.val := by
        refine (absZ_le_of_cast _ ((x.val - y.val : ℕ) : ℤ) ?_).trans (by simp)
        rw [Int.cast_natCast, Nat.cast_sub hyx, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ this) h1
    · have h1 := key y x hxy.symm hxy'
      have : absZ (x - y) ≤ y.val - x.val := by
        rw [← absZ_neg, neg_sub]
        refine (absZ_le_of_cast _ ((y.val - x.val : ℕ) : ℤ) ?_).trans (by simp)
        rw [Int.cast_natCast, Nat.cast_sub hxy', ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ this) h1
  have h1 := habs a b h
  unfold nrm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM0
  rw [div_lt_div_iff₀ hM' hn', one_mul]
  have : ((n * absZ (a - b) : ℕ) : ℝ) < M := by exact_mod_cast h1
  push_cast at this; linarith

/-- **Box principle.** -/
theorem box_fiber (S : Finset (ZMod M)) {n : ℕ} (hn : 0 < n) (H : ℕ) :
    ∃ F ⊆ range (H + 1), ((H : ℝ) + 1) / (n : ℝ) ^ S.card ≤ F.card ∧
      ∀ a ∈ F, ∀ b ∈ F, ∀ θ ∈ S, nrm (θ * (a : ZMod M) - θ * (b : ZMod M)) < 1 / n := by
  classical
  have hM0 : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  haveI : NeZero n := ⟨hn.ne'⟩
  let box : ℕ → (S → Fin n) := fun t θ =>
    ⟨n * ((θ : ZMod M) * (t : ZMod M)).val / M, by
      rw [Nat.div_lt_iff_lt_mul hM0]
      exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hn⟩
  have hcard : ((univ : Finset (S → Fin n)).card : ℝ) = (n : ℝ) ^ S.card := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]; push_cast; ring
  have hnd : (0 : ℝ) < (n : ℝ) ^ S.card := by positivity
  obtain ⟨y, -, hy⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to (s := range (H + 1))
    (t := (univ : Finset (S → Fin n))) (f := box) (fun _ _ => mem_univ _) univ_nonempty
    (b := ((H : ℝ) + 1) / (n : ℝ) ^ S.card) (by
      rw [nsmul_eq_mul, hcard, card_range]; push_cast; field_simp; rfl)
  refine ⟨(range (H + 1)).filter (fun x => box x = y), filter_subset _ _, hy, ?_⟩
  intro a ha b hb θ hθ
  have ha' := (mem_filter.mp ha).2; have hb' := (mem_filter.mp hb).2
  have := congrFun (ha'.trans hb'.symm) ⟨θ, hθ⟩
  exact nrm_sub_lt_of_box hn _ _ (congrArg Fin.val this)

/-- **Dirichlet.** -/
theorem dirichlet (S : Finset (ZMod M)) {n : ℕ} (hn : 0 < n) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ k₀ ≤ n ^ S.card ∧ ∀ θ ∈ S, nrm (θ * (k₀ : ZMod M)) < 1 / n := by
  obtain ⟨F, hF, hcard, hbox⟩ := box_fiber S hn (n ^ S.card)
  have h1 : 1 < F.card := by
    have : (1 : ℝ) < F.card := by
      refine lt_of_lt_of_le ?_ hcard
      rw [lt_div_iff₀ (by positivity)]; push_cast; linarith
    exact_mod_cast this
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp h1
  rcases lt_or_gt_of_ne hab with h | h
  · refine ⟨b - a, by omega, ?_, fun θ hθ => ?_⟩
    · have := mem_range.mp (hF hb); omega
    · have := hbox b hb a ha θ hθ
      rwa [← mul_sub, ← Nat.cast_sub h.le] at this
  · refine ⟨a - b, by omega, ?_, fun θ hθ => ?_⟩
    · have := mem_range.mp (hF ha); omega
    · have := hbox a ha b hb θ hθ
      rwa [← mul_sub, ← Nat.cast_sub h.le] at this

/-- **Bohr set.** Integers `t ∈ [-H, H]` with `‖θ t/M‖ < 1/n` for `θ ∈ S`: at least `(H+1)/n^{|S|}`. -/
theorem bohr_card (S : Finset (ZMod M)) {n : ℕ} (hn : 0 < n) (H : ℕ) :
    ∃ B : Finset ℤ, (∀ t ∈ B, |t| ≤ H ∧ ∀ θ ∈ S, nrm (θ * (t : ZMod M)) < 1 / n) ∧
      ((H : ℝ) + 1) / (n : ℝ) ^ S.card ≤ B.card := by
  obtain ⟨F, hF, hcard, hbox⟩ := box_fiber S hn H
  rcases F.eq_empty_or_nonempty with hFe | ⟨a₀, ha₀⟩
  · exfalso; rw [hFe, card_empty, Nat.cast_zero] at hcard
    have : (0 : ℝ) < ((H : ℝ) + 1) / (n : ℝ) ^ S.card := by positivity
    linarith
  refine ⟨F.image (fun a : ℕ => (a : ℤ) - a₀), fun t ht => ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := mem_image.mp ht
    have h1 := mem_range.mp (hF ha); have h2 := mem_range.mp (hF ha₀)
    refine ⟨by rw [abs_le]; constructor <;> omega, fun θ hθ => ?_⟩
    have := hbox a ha a₀ ha₀ θ hθ
    rwa [← mul_sub, show ((a : ZMod M) - a₀) = (((a : ℤ) - a₀ : ℤ) : ZMod M) by push_cast; ring] at this
  · rw [card_image_of_injective _ (fun x y h => by have : (x : ℤ) - a₀ = (y : ℤ) - a₀ := h; omega)]
    exact hcard

end RamseyGoldbach.Kernel
