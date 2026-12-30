/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.TRFixedA
public import RamseyGoldbach.TRFixedB
public import RamseyGoldbach.KFixedA

@[expose] public section

/-!
# Lemma TR at a fixed scale: (TR2)

With `G_j = s_{i+1,j}` the dense models: Claim U gives `|f̂_j - Ĝ_j| ≤ 2κ_i X`, so
`∑_z |f_j ⋆ f_j - G_j ⋆ G_j|² ≤ 8 κ_i C X³` and at most `δX` points `z` have
`|f_j ⋆ f_j(z) - G_j ⋆ G_j(z)| > c_{*,i} X` for some `j`.
-/

namespace RamseyGoldbach.TR

variable {nc : ℕ} [NeZero nc]

open Finset Real Kernel RamseyGoldbach.Fourier

variable {W M' : ℕ} [NeZero W] [NeZero M'] (p : TRPar) {L X : ℕ} {f : Fin nc → ZMod (W * M') → ℝ}

theorem rad_leK {N X : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (hX : 0 < X) :
    8 * π * (radK N X κ : ℝ) ≤ κ * N / X := by
  unfold radK
  have h := Nat.floor_le (show 0 ≤ κ * N / (8 * π * X) by positivity)
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  calc 8 * π * (⌊κ * N / (8 * π * X)⌋₊ : ℝ) ≤ 8 * π * (κ * N / (8 * π * X)) := by gcongr
    _ = κ * N / X := by field_simp

/-- **Claim U at level `i+1`.** -/
theorem claimU_levelK (hsum : ∀ j, ∑ x, |f j x| ≤ 2 * X)
    (hX : 1 ≤ X) {B : ℝ} {i : ℕ} (hi : i ≤ p.I)
    (hlv : LevelOKK p W M' L X B (i + 1))
    (hcard : (SseqK X f p.κ (i + 1)).card ≤ p.d (i + 1)) (j : Fin nc) (ξ : ZMod (W * M')) :
    ‖ft (fun x => (f j x : ℂ)) ξ‖ * (1 - hatK (SseqK X f p.κ (i + 1)) (p.A (i + 1)) (TlK p W X (i + 1)) (proj ξ)) ≤
      2 * p.κ i * X := by
  obtain ⟨-, -, hcov⟩ := netOf_specK X f (p.κ i) (radK (W * M') X (p.κ i))
  have hU := claimUK (X := X) f hsum hcov (net_subset_SseqK X f p.κ i) (A' := p.A (i + 1))
    (T' := TlK p W X (i + 1)) (p.hρ (i + 1)) (p.hκ0 i).le j ξ
  refine hU.trans ?_
  set S' := SseqK X f p.κ (i + 1)
  set A' := p.A (i + 1)
  set T' := TlK p W X (i + 1)
  have hbad := sum_bad_le_mu hlv.T1 hlv.TM (p.hA (i + 1)) (p.hnB (i + 1)) hcard (subset_refl S')
    (p.hρ (i + 1))
  have hm1 := sum_betaK_absZ_le_mu hlv.T1 hlv.TM (p.hA (i + 1)) (p.hnB (i + 1)) hcard
  have hμ := muL_pos (p.d (i + 1)) A' (p.hnB (i + 1))
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have hWr : (0 : ℝ) < W := by exact_mod_cast (show 0 < W by have := NeZero.ne W; omega)
  have hMr : (0 : ℝ) < M' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M')
  have hr := rad_leK (N := W * M') (p.hκ0 i).le (show 0 < X by omega)
  have hm10 : 0 ≤ ∑ t, betaK S' A' T' t * (absZ t : ℝ) :=
    sum_nonneg fun t _ => mul_nonneg (betaK_pos S' A' T' t).le (Nat.cast_nonneg _)
  have hrm : 8 * π * (radK (W * M') X (p.κ i) : ℝ) / M' * ∑ t, betaK S' A' T' t * (absZ t : ℝ) ≤
      24 * p.κ i * p.τ (i + 1) / muL (p.d (i + 1)) A' (p.nB (i + 1)) := by
    have e1 : 8 * π * (radK (W * M') X (p.κ i) : ℝ) / M' ≤ p.κ i * W / X := by
      rw [div_le_iff₀ hMr]
      calc 8 * π * (radK (W * M') X (p.κ i) : ℝ) ≤ p.κ i * ((W * M' : ℕ) : ℝ) / X := hr
        _ = p.κ i * W / X * M' := by push_cast; ring
    calc 8 * π * (radK (W * M') X (p.κ i) : ℝ) / M' * ∑ t, betaK S' A' T' t * (absZ t : ℝ)
        ≤ p.κ i * W / X * (24 * T' / muL (p.d (i + 1)) A' (p.nB (i + 1))) := by
          have : 0 ≤ p.κ i * W / X := by have := (p.hκ0 i).le; positivity
          exact mul_le_mul e1 hm1 hm10 this
      _ = 24 * p.κ i * p.τ (i + 1) / muL (p.d (i + 1)) A' (p.nB (i + 1)) := by
          simp only [T', TlK]; field_simp
  have key := p.hU i hi
  have hbad0 : 0 ≤ ∑ t ∈ badSet S' (p.ρ (i + 1)), betaK S' A' T' t :=
    sum_nonneg fun t _ => (betaK_pos S' A' T' t).le
  have hinner : 4 * π * p.ρ (i + 1) + 4 * ∑ t ∈ badSet S' (p.ρ (i + 1)), betaK S' A' T' t +
      8 * π * (radK (W * M') X (p.κ i) : ℝ) / M' * ∑ t, betaK S' A' T' t * (absZ t : ℝ) ≤ p.κ i / 2 := by
    linarith
  have h2X : (0 : ℝ) ≤ 2 * X := by positivity
  calc p.κ i * X + 2 * X * (4 * π * p.ρ (i + 1) + 4 * ∑ t ∈ badSet S' (p.ρ (i + 1)), betaK S' A' T' t +
        8 * π * (radK (W * M') X (p.κ i) : ℝ) / M' * ∑ t, betaK S' A' T' t * (absZ t : ℝ))
      ≤ p.κ i * X + 2 * X * (p.κ i / 2) := by gcongr
    _ = 2 * p.κ i * X := by ring

/-- Chebyshev for one colour. -/
theorem card_large_leK {Nn : ℕ} [NeZero Nn] (D : ZMod Nn → ℝ) {c V : ℝ} (hc : 0 < c)
    (hV : ∑ z, D z ^ 2 ≤ V) :
    (#(univ.filter fun z => c < |D z|) : ℝ) ≤ V / c ^ 2 := by
  classical
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ hV
  rw [card_eq_sum_ones, Nat.cast_sum, sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun z => c < |D z|) univ)
    fun z _ _ => sq_nonneg (D z))
  refine sum_le_sum fun z hz => ?_
  have := (mem_filter.mp hz).2
  rw [Nat.cast_one, one_mul, ← sq_abs (D z)]
  exact pow_le_pow_left₀ hc.le this.le 2

end RamseyGoldbach.TR

namespace RamseyGoldbach.TR

variable {nc : ℕ} [NeZero nc]

open Finset Real Kernel RamseyGoldbach.Fourier

variable {W M' : ℕ} [NeZero W] [NeZero M'] (p : TRPar) {L X : ℕ} {f : Fin nc → ZMod (W * M') → ℝ}

/-- **(TR2) at level `i`.** -/
theorem tr2_levelK (hsupp : ∀ j x, f j x ≠ 0 → x.val ≤ X) (hsum : ∀ j, ∑ x, |f j x| ≤ 2 * X)
    (hR : ∀ j, ∑ ξ, ‖ft (fun x => (f j x : ℂ)) ξ‖ ^ 3 ≤ 3 * p.C / nc * (W * M' : ℕ) * X ^ 2)
    (hX : 1 ≤ X) {B : ℝ} {i : ℕ} (hi : i ≤ p.I)
    (hlv : LevelOKK p W M' L X B (i + 1)) :
    (#(univ.filter fun z : ZMod (W * M') => ∃ j, p.cstar i * X <
        |rconv (f j) z - rconv (slK p X f (i + 1) j) z|) : ℝ) ≤ p.δ * X := by
  classical
  have hcard := card_Sl_leK p hsupp hsum hR hX (i + 1)
  have hN : (0 : ℝ) < ((W * M' : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have hc := p.cstar_pos i
  -- one colour
  have hone : ∀ j, (#(univ.filter fun z : ZMod (W * M') => p.cstar i * X <
      |rconv (f j) z - rconv (slK p X f (i + 1) j) z|) : ℝ) ≤ 8 * p.κ i * (3 * p.C / nc) * X / p.cstar i ^ 2 := by
    intro j
    have hconv := sum_norm_conv_sm_sq_le (S := SseqK X f p.κ (i + 1)) (A := p.A (i + 1))
      (T := TlK p W X (i + 1)) (f j) (claimU_levelK p hsum hX hi hlv hcard j)
    simp only [conv_ofReal] at hconv
    have hV : ∑ z, (rconv (f j) z - rconv (slK p X f (i + 1) j) z) ^ 2 ≤ 8 * p.κ i * (3 * p.C / nc) * X ^ 3 := by
      have e : ∀ z, ‖(rconv (f j) z : ℂ) - (rconv (sm (betaK (SseqK X f p.κ (i + 1)) (p.A (i + 1))
          (TlK p W X (i + 1))) (f j)) z : ℂ)‖ ^ 2 =
          (rconv (f j) z - rconv (slK p X f (i + 1) j) z) ^ 2 := by
        intro z
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]; rfl
      simp_rw [e] at hconv
      have h2 := mul_le_mul_of_nonneg_left (hR j) (by have := (p.hκ0 i).le; positivity :
        (0 : ℝ) ≤ 4 * (2 * p.κ i * X))
      have h3 := hconv.trans h2
      rw [← le_div_iff₀' hN] at h3
      refine h3.trans (le_of_eq ?_)
      field_simp; ring
    exact (card_large_leK _ (by positivity) hV).trans (le_of_eq (by field_simp))
  have hsub : (univ.filter fun z : ZMod (W * M') => ∃ j, p.cstar i * X <
      |rconv (f j) z - rconv (slK p X f (i + 1) j) z|) ⊆
      univ.biUnion fun j => univ.filter fun z : ZMod (W * M') => p.cstar i * X <
        |rconv (f j) z - rconv (slK p X f (i + 1) j) z| := by
    intro z hz
    obtain ⟨j, hj⟩ := (mem_filter.mp hz).2
    exact mem_biUnion.mpr ⟨j, mem_univ _, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  calc (#(univ.filter fun z : ZMod (W * M') => ∃ j, p.cstar i * X <
        |rconv (f j) z - rconv (slK p X f (i + 1) j) z|) : ℝ)
      ≤ ∑ j : Fin nc, (#(univ.filter fun z : ZMod (W * M') => p.cstar i * X <
        |rconv (f j) z - rconv (slK p X f (i + 1) j) z|) : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ j : Fin nc, 8 * p.κ i * (3 * p.C / nc) * X / p.cstar i ^ 2 := sum_le_sum fun j _ => hone j
    _ = 24 * p.κ i * p.C * X / p.cstar i ^ 2 := by
        have : (nc : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne nc
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp; ring
    _ ≤ p.δ * X := by
        rw [div_le_iff₀ (by positivity)]
        have := p.hTR2 i hi
        have e : p.cstar i = p.τf (p.nD i ^ p.d i) * p.h i / (96 * (p.nD i ^ p.d i : ℕ)) := rfl
        rw [e]
        nlinarith

end RamseyGoldbach.TR
