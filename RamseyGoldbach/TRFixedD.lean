/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import RamseyGoldbach.TRFixedC

/-!
# Lemma TR at a fixed scale: TR1 (Steps 4–6) for one window `[2P₀, 2P₀ + Q)`
-/

namespace RamseyGoldbach.TR

open Finset Real Kernel Fourier

/-- The numerical margin of Step 6. -/
theorem margin_ge {δ ϖ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 100) (hϖ : 0 ≤ ϖ) :
    ϖ ^ 2 / 12 ≤ (exp (-εS) * ((1 - 2 * δ) * ϖ / 3)) ^ 2 - 4 * √εG * ϖ ^ 2 - εG * ϖ ^ 2 := by
  have hG : √εG = 1 / 1000 := by
    rw [show εG = (1 / 1000) ^ 2 by unfold εG; norm_num]; exact sqrt_sq (by norm_num)
  have he : 1 - 1 / 1000 ≤ exp (-εS) := by
    have := add_one_le_exp (-εS); unfold εS at this ⊢; linarith
  have h1 : (999 / 1000) * (98 / 300) ≤ exp (-εS) * ((1 - 2 * δ) / 3) := by
    have : (98 / 300 : ℝ) ≤ (1 - 2 * δ) / 3 := by linarith
    have h0 : (0 : ℝ) ≤ 98 / 300 := by norm_num
    calc (999 / 1000) * (98 / 300 : ℝ) ≤ exp (-εS) * (98 / 300) := by
          gcongr; linarith
      _ ≤ exp (-εS) * ((1 - 2 * δ) / 3) := by gcongr
  have h2 : ((999 / 1000) * (98 / 300 : ℝ)) ^ 2 ≤ (exp (-εS) * ((1 - 2 * δ) / 3)) ^ 2 := by
    gcongr
  rw [hG]; unfold εG
  have : (exp (-εS) * ((1 - 2 * δ) * ϖ / 3)) ^ 2 = (exp (-εS) * ((1 - 2 * δ) / 3)) ^ 2 * ϖ ^ 2 := by
    ring
  rw [this]
  have hϖ2 := sq_nonneg ϖ
  nlinarith

variable {W M' : ℕ} [NeZero W] [NeZero M']

/-- **TR1 at the chosen level**, for one window. -/
theorem tr1_level (p : TRPar) {L X : ℕ} {f : Fin 3 → ZMod (W * M') → ℝ}
    (hf : ColourParts W M' L X f) (hWL : ∀ q, q.Prime → q ∣ W → q ≤ L) (hW2 : 2 ≤ W)
    (hWX : W ≤ X) (hXM : X < W * M')
    {B : ℝ} (hB : 0 ≤ B) (hP : FibreUniform W L X B)
    (hsupp : ∀ j x, f j x ≠ 0 → x.val ≤ X) (hsum : ∀ j, ∑ x, |f j x| ≤ 2 * X)
    (hR : ∀ j, ∑ ξ, ‖ft (fun x => (f j x : ℂ)) ξ‖ ^ 3 ≤ p.C * (W * M' : ℕ) * X ^ 2) (hX : 1 ≤ X)
    {i : ℕ} (hi : i ≤ p.I) (hlv : LevelOK p W M' L X B i)
    (hhY : 1 ≤ p.h i * ((X : ℝ) / W))
    (hWQ0 : ∀ q, q.Prime → q ≤ p.Q0 i → q ∣ W)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hkQ : k₀ ≤ p.Q0 i) [NeZero (W * k₀)]
    (hkθ : ∀ θ ∈ Sseq X f p.κ i, nrm (θ * (k₀ : ZMod M')) < 1 / p.nD i)
    (Bs : Finset ℤ)
    (hBs : ∀ t ∈ Bs, |t| ≤ ⌊p.h i * ((X : ℝ) / W)⌋₊ ∧
      ∀ θ ∈ Sseq X f p.κ i, nrm (θ * ((k₀ * t : ℤ) : ZMod M')) < 1 / p.nD i)
    (hBcard : p.h i * ((X : ℝ) / W) / p.Q0 i ≤ Bs.card)
    (hwrap : W * k₀ * (2 * ⌊p.h i * ((X : ℝ) / W)⌋₊ + 1) ≤ W * M')
    (hY : 2 * (p.Q0 i : ℝ) + 6 ≤ p.δ * ((X : ℝ) / W))
    (hNn : X + W * k₀ < W * M') (hVM : 2 * (X / W + ⌈p.δ * ((X : ℝ) / W) / 2⌉₊) < M')
    {P₀ : ℕ} (hP1 : p.δ * X ≤ P₀) (hP2 : (P₀ : ℝ) ≤ (1 - p.δ) * X)
    (Γ : Finset (ZMod (W * k₀))) (hΓ : ∀ u ∈ Γ, IsUnit u)
    (hgood : ∀ u ∈ Γ, GoodAt (W * M') (W * k₀) P₀
      (fun j x => sl p X f (i + 1) j x - sl p X f i j x) Bs εG (varpi W) u)
    {τ : ℝ} (hτ : 0 ≤ τ) {N : ℕ} (hNe : Even N) (hN1 : 2 * P₀ ≤ N) (hN2 : N < 2 * P₀ + W * k₀)
    (hmono : τ * rQ (N : ZMod (W * k₀)) ≤
      monoCount Γ (fun u => colourOf (fun j => sl p X f i j ((pu (W * k₀) P₀ u : ℕ) : ZMod (W * M')))
        ((1 - 2 * p.δ) * varpi W / 3)) (N : ZMod (W * k₀))) :
    τ * p.h i * X / (24 * p.Q0 i) ≤ ∑ j, rconv (sl p X f (i + 1) j) (N : ZMod (W * M')) := by
  classical
  have hW0 : 0 < W := by omega
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW0
  have hϖ := varpi_pos (W := W) hW0
  have hδ0 := p.hδ0
  have hδ1 := p.hδ1
  set S := Sseq X f p.κ i with hS
  set H := ⌊p.h i * ((X : ℝ) / W)⌋₊ with hH
  set a := (1 - 2 * p.δ) * varpi W / 3 with ha
  set nD := p.nD i
  have hnD : 0 < nD := p.hnD i
  have hnDr : (0 : ℝ) < nD := by exact_mod_cast hnD
  have hcard := card_Sl_le p hsupp hsum hR hX i
  -- the local Bohr set `D`
  set D : Finset ℤ := (Icc (-((H : ℤ) + 1)) ((H : ℤ) + 1)).filter
    (fun m => ∀ θ ∈ S, nrm (θ * ((k₀ * m : ℤ) : ZMod M')) ≤ 2 / nD) with hD
  have hD1 : ∀ t ∈ Bs, t ∈ D := by
    intro t ht
    obtain ⟨h1, h2⟩ := hBs t ht
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by rw [abs_le] at h1; omega, by rw [abs_le] at h1; omega⟩,
      fun θ hθ => (h2 θ hθ).le.trans ?_⟩
    gcongr; norm_num
  have hD2 : ∀ t ∈ Bs, ∀ k : ℤ, (k = 0 ∨ k = 1) → -k - t ∈ D := by
    intro t ht k hk
    obtain ⟨h1, h2⟩ := hBs t ht
    rw [abs_le] at h1
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by rcases hk with rfl | rfl <;> omega,
      by rcases hk with rfl | rfl <;> omega⟩, fun θ hθ => ?_⟩
    have e : θ * ((k₀ * (-k - t) : ℤ) : ZMod M') =
        -((k : ZMod M') * (θ * (k₀ : ZMod M')) + θ * ((k₀ * t : ℤ) : ZMod M')) := by
      push_cast; ring
    rw [e, nrm_neg]
    have h3 := h2 θ hθ
    rcases hk with rfl | rfl
    · simp only [Int.cast_zero, zero_mul, zero_add]
      linarith [show 1 / (nD : ℝ) ≤ 2 / nD by gcongr; norm_num]
    · simp only [Int.cast_one, one_mul]
      have h4 := hkθ θ hθ
      have := nrm_add_le (θ * (k₀ : ZMod M')) (θ * ((k₀ * t : ℤ) : ZMod M'))
      have : 1 / (nD : ℝ) + 1 / nD = 2 / nD := by ring
      linarith
  -- stability constant
  have hT := hlv.T1
  have hTpos : 0 < Tl p W X i := by linarith
  have hε : k₀ * (H + 1) / Tl p W X i + π * p.A i * p.d i * (2 / nD) ≤ εS := by
    have hHle : (H : ℝ) ≤ p.h i * ((X : ℝ) / W) := Nat.floor_le (by have := p.hh i; positivity)
    have hk : (k₀ : ℝ) ≤ p.Q0 i := by exact_mod_cast hkQ
    have hτ0 := p.hτ0 i
    have hY0 : (0 : ℝ) < X / W := by positivity
    have h1 : k₀ * (H + 1) / Tl p W X i ≤ εS / 2 := by
      have hs := p.hst1 i hi
      unfold Tl
      rw [div_le_iff₀ (by positivity)]
      have : ((p.nD i ^ p.d i : ℕ) : ℝ) = p.Q0 i := rfl
      rw [this] at hs
      rw [div_le_iff₀ hτ0] at hs
      have hQ0 : (0 : ℝ) ≤ p.Q0 i := by positivity
      calc (k₀ : ℝ) * (H + 1) ≤ p.Q0 i * (2 * (p.h i * (X / W))) := by
            gcongr; linarith
        _ = 4 * p.Q0 i * p.h i * (X / W) / 2 := by ring
        _ ≤ εS * p.τ i * (X / W) / 2 := by gcongr
        _ = εS / 2 * (p.τ i * (X / W)) := by ring
    have h2 : π * p.A i * p.d i * (2 / nD) ≤ εS / 2 := by
      have hs := p.hst2 i hi
      have : π * p.A i * p.d i * (2 / nD) = (4 * π * p.A i * p.d i / nD) / 2 := by ring
      rw [this]; linarith
    linarith
  have hstab : ∀ j, ∀ d ∈ D, ∀ x, exp (-εS) * sl p X f i j x ≤
      sl p X f i j (x + ((((W * k₀ : ℕ) : ℤ) * d : ℤ) : ZMod (W * M'))) := by
    intro j d hd x
    have hd' := mem_filter.mp hd
    have hdH : |d| ≤ (H : ℤ) + 1 := abs_le.mpr (mem_Icc.mp hd'.1)
    exact stab_shift (S := S) hTpos (p.hA i) hcard (hf.nonneg j) hnD hε hdH hd'.2 x
  -- colours
  have hcol : ∀ u ∈ Γ, a ≤ sl p X f i (colourOf (fun j => sl p X f i j
      ((pu (W * k₀) P₀ u : ℕ) : ZMod (W * M'))) a) ((pu (W * k₀) P₀ u : ℕ) : ZMod (W * M')) := by
    intro u hu
    refine le_colourOf (s := fun j => sl p X f i j ((pu (W * k₀) P₀ u : ℕ) : ZMod (W * M'))) ?_
    have := sum_sl_pu_ge p hf hW2 hWX hXM hB hP hsupp hsum hR hX hi hlv hk₀ hkQ hY hNn hVM
      hP1 hP2 (hΓ u hu)
    rw [ha]; linarith
  have hG : ∀ j x, 0 ≤ sl p X f i j x + (sl p X f (i + 1) j x - sl p X f i j x) := by
    intro j x
    rw [add_sub_cancel]
    exact sm_nonneg (fun t => (betaK_pos _ _ _ t).le) (hf.nonneg j) x
  have ha0 : 0 ≤ a := by rw [ha]; have := p.hδ1; have := hϖ.le; nlinarith
  have hmain := tr1_at (Q := W * k₀) (Nn := W * M') hG ha0 hϖ.le (by unfold εG; norm_num) hwrap
    (fun t ht => (hBs t ht).1) hstab hD1 hD2 (fun j x => sl_le p hf hWL hW2 hWX hXM hB hP hsupp hsum hR hX hlv j x)
    Γ _ hcol hgood hN1 hN2
  have hrc : ∀ j, rconv (fun x => sl p X f i j x + (sl p X f (i + 1) j x - sl p X f i j x))
      (N : ZMod (W * M')) = rconv (sl p X f (i + 1) j) (N : ZMod (W * M')) := by
    intro j; congr 1; funext x; ring
  simp only [hrc] at hmain
  refine le_trans ?_ hmain
  -- lower bound
  have hm := margin_ge hδ0.le hδ1 hϖ.le
  have hk0 : k₀ ≠ 0 := by omega
  have hprimes : ∀ q, q.Prime → q ∣ k₀ → q ∣ W := fun q hq hqk =>
    hWQ0 q hq ((Nat.le_of_dvd (by omega) hqk).trans hkQ)
  obtain ⟨m, rfl⟩ := hNe
  have hN2y : ((m + m : ℕ) : ZMod (W * k₀)) = 2 * (m : ZMod (W * k₀)) := by push_cast; ring
  have hr := rQ_mul_varpi_sq_ge hW0.ne' hk0 hprimes (m : ZMod (W * k₀))
  rw [← hN2y] at hr
  have hQ0 : (0 : ℝ) < p.Q0 i := by exact_mod_cast p.Q0_pos i
  have hBc : (0 : ℝ) ≤ Bs.card := Nat.cast_nonneg _
  set mc := (monoCount Γ (fun u => colourOf (fun j => sl p X f i j
      ((pu (W * k₀) P₀ u : ℕ) : ZMod (W * M'))) a) ((m + m : ℕ) : ZMod (W * k₀)) : ℝ)
  set r := (rQ ((m + m : ℕ) : ZMod (W * k₀)) : ℝ)
  have hk1 : (1 : ℝ) ≤ k₀ := by exact_mod_cast hk₀
  -- `τ h X/(24 Q0) ≤ τ Q |B| /24 ≤ τ r ϖ² |B| / 12 ≤ mc |B| ϖ²/12`
  have s1 : τ * p.h i * X / (24 * p.Q0 i) ≤ τ * ((W * k₀ : ℕ) : ℝ) * Bs.card / 24 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (W : ℝ) * (p.h i * (X / W) / p.Q0 i) ≤ ((W * k₀ : ℕ) : ℝ) * Bs.card := by
      push_cast
      calc (W : ℝ) * (p.h i * (X / W) / p.Q0 i) ≤ W * k₀ * (p.h i * (X / W) / p.Q0 i) := by
            have : 0 ≤ p.h i * (X / W) / p.Q0 i := by have := p.hh i; positivity
            exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hWr.le hk1) this
        _ ≤ W * k₀ * Bs.card := by gcongr
    have e : (W : ℝ) * (p.h i * (X / W) / p.Q0 i) = p.h i * X / p.Q0 i := by field_simp
    rw [e, div_le_iff₀ hQ0] at this
    calc τ * p.h i * X * 24 = 24 * (τ * (p.h i * X)) := by ring
      _ ≤ 24 * (τ * (((W * k₀ : ℕ) : ℝ) * Bs.card * p.Q0 i)) := by gcongr
      _ = τ * ((W * k₀ : ℕ) : ℝ) * Bs.card * (24 * p.Q0 i) := by ring
  have s2 : τ * ((W * k₀ : ℕ) : ℝ) * Bs.card / 24 ≤ τ * r * varpi W ^ 2 * Bs.card / 12 := by
    calc τ * ((W * k₀ : ℕ) : ℝ) * Bs.card / 24 = τ * (((W * k₀ : ℕ) : ℝ) / 2) * Bs.card / 12 := by
          ring
      _ ≤ τ * (r * varpi W ^ 2) * Bs.card / 12 := by gcongr
      _ = τ * r * varpi W ^ 2 * Bs.card / 12 := by ring
  have s3 : τ * r * varpi W ^ 2 * Bs.card / 12 ≤ mc * (Bs.card * ((exp (-εS) * a) ^ 2 -
      4 * √εG * varpi W ^ 2 - εG * varpi W ^ 2)) := by
    have h1 : τ * r ≤ mc := hmono
    have h2 : 0 ≤ mc := Nat.cast_nonneg _
    calc τ * r * varpi W ^ 2 * Bs.card / 12 = (τ * r) * (Bs.card * (varpi W ^ 2 / 12)) := by ring
      _ ≤ mc * (Bs.card * ((exp (-εS) * a) ^ 2 - 4 * √εG * varpi W ^ 2 - εG * varpi W ^ 2)) := by
          gcongr
  linarith

end RamseyGoldbach.TR
