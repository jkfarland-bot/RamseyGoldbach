/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.TRLevel
public import RamseyGoldbach.TRClaimU
public import RamseyGoldbach.KStep5

@[expose] public section

/-!
# Lemma TR, Step 2: Claim U

If the projections of a `2r`-net of the large spectrum are frequencies of the kernel `β'`, then
`f - sm β' f` is Fourier-uniform:
`‖f̂(ξ)‖ (1 - β̂'(proj ξ)) ≤ κX + Λ (4πρ + 4 m_bad + 8π r m₁ / M')`,
with `Λ ≥ ∑|f|`, `m_bad` the mass of `β'` off the Bohr set of radius `ρ`, `m₁ = ∑ β'(t)|t|`.
-/

namespace RamseyGoldbach.TR

variable {nc : ℕ} [NeZero nc]

open Finset Real Kernel RamseyGoldbach.Fourier

variable {W M' : ℕ} [NeZero W] [NeZero M']

theorem claimUK {X : ℕ} (f : Fin nc → ZMod (W * M') → ℝ) {κ Λ : ℝ} (hΛ : ∀ j, ∑ x, |f j x| ≤ Λ)
    {r : ℕ} {Net : Finset (ZMod (W * M'))}
    (hcov : ∀ α ∈ specSetK (X := X) f κ, ∃ a ∈ Net, absZ (α - a) ≤ 2 * r)
    {S' : Finset (ZMod M')} (hS' : Net.image proj ⊆ S') {A' T' ρ : ℝ} (hρ : 0 ≤ ρ) (hκ : 0 ≤ κ)
    (j : Fin nc) (ξ : ZMod (W * M')) :
    ‖ft (fun x => (f j x : ℂ)) ξ‖ * (1 - hatK S' A' T' (proj ξ)) ≤
      κ * X + Λ * (4 * π * ρ + 4 * ∑ t ∈ badSet S' ρ, betaK S' A' T' t +
        8 * π * r / M' * ∑ t, betaK S' A' T' t * (absZ t : ℝ)) := by
  have h0 := hatK_nonneg S' A' T' (proj ξ)
  have h1 := hatK_le_one S' A' T' (proj ξ)
  have hm1 : 0 ≤ ∑ t, betaK S' A' T' t * (absZ t : ℝ) :=
    sum_nonneg fun t _ => mul_nonneg (betaK_pos S' A' T' t).le (Nat.cast_nonneg _)
  have hbad : 0 ≤ ∑ t ∈ badSet S' ρ, betaK S' A' T' t :=
    sum_nonneg fun t _ => (betaK_pos S' A' T' t).le
  have hnorm := norm_ft_le_sumK (f j) ξ
  have hΛ0 : 0 ≤ Λ := (sum_nonneg fun x _ => abs_nonneg (f j x)).trans (hΛ j)
  have hM : (0 : ℝ) < M' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M')
  have hrest : 0 ≤ Λ * (4 * π * ρ + 4 * ∑ t ∈ badSet S' ρ, betaK S' A' T' t +
      8 * π * r / M' * ∑ t, betaK S' A' T' t * (absZ t : ℝ)) := by positivity
  by_cases hξ : ξ ∈ specSetK (X := X) f κ
  · obtain ⟨a, ha, hda⟩ := hcov ξ hξ
    have hpa : proj a ∈ S' := hS' (mem_image_of_mem _ ha)
    have e1 := one_sub_hatK_proj_le (S := S') (A := A') (T := T') ξ a
    have e2 := one_sub_hatK_le (S := S') (A := A') (T := T') hρ hpa
    have hd : (absZ (ξ - a) : ℝ) / M' ≤ 2 * r / M' := by
      gcongr; exact_mod_cast hda
    have e3 : 1 - hatK S' A' T' (proj ξ) ≤ 4 * π * ρ + 4 * ∑ t ∈ badSet S' ρ, betaK S' A' T' t +
        8 * π * r / M' * ∑ t, betaK S' A' T' t * (absZ t : ℝ) := by
      have : 4 * π * ((absZ (ξ - a) : ℝ) / M') * ∑ t, betaK S' A' T' t * (absZ t : ℝ) ≤
          4 * π * (2 * r / M') * ∑ t, betaK S' A' T' t * (absZ t : ℝ) := by gcongr
      have e4 : 4 * π * (2 * r / M') = 8 * π * r / M' := by ring
      rw [e4] at this
      linarith
    have hκX : 0 ≤ κ * X := by positivity
    calc ‖ft (fun x => (f j x : ℂ)) ξ‖ * (1 - hatK S' A' T' (proj ξ))
        ≤ Λ * (4 * π * ρ + 4 * ∑ t ∈ badSet S' ρ, betaK S' A' T' t +
          8 * π * r / M' * ∑ t, betaK S' A' T' t * (absZ t : ℝ)) :=
          mul_le_mul (hnorm.trans (hΛ j)) e3 (by linarith) hΛ0
      _ ≤ _ := le_add_of_nonneg_left hκX
  · have hlt : ‖ft (fun x => (f j x : ℂ)) ξ‖ < κ * X := by
      by_contra h; push Not at h; exact hξ ((mem_specSetK f).mpr ⟨j, h⟩)
    calc ‖ft (fun x => (f j x : ℂ)) ξ‖ * (1 - hatK S' A' T' (proj ξ))
        ≤ ‖ft (fun x => (f j x : ℂ)) ξ‖ := mul_le_of_le_one_right (norm_nonneg _) (by linarith)
      _ ≤ κ * X := hlt.le
      _ ≤ _ := le_add_of_nonneg_right hrest

end RamseyGoldbach.TR
