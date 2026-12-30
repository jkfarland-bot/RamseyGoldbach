/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.TRPar
public import RamseyGoldbach.TRFixedA
public import RamseyGoldbach.KMaj2

@[expose] public section

/-!
# Lemma TR at a fixed scale: the iteration and the energy pigeonhole

Level `i`: frequency set `S_i = SseqK X f κ i`, scale `T_i = τ_i X/W`, kernel `β_i`, structured
parts `s_{i,j} = sm β_i f_j`. Some `i < I` has `∑_j ‖s_{i+1,j} - s_{i,j}‖² ≤ (4/I + 8ζ) ϖ X`.
-/

namespace RamseyGoldbach.TR

variable {nc : ℕ} [NeZero nc]

open Finset Real Kernel RamseyGoldbach.Fourier

variable {W M' : ℕ} [NeZero W] [NeZero M'] (p : TRPar)

/-- `T_i = τ_i X/W`. -/
noncomputable def TlK (W X : ℕ) (i : ℕ) : ℝ := p.τ i * ((X : ℝ) / W)

/-- The level kernel. -/
noncomputable def βlK (X : ℕ) (f : Fin nc → ZMod (W * M') → ℝ) (i : ℕ) : ZMod M' → ℝ :=
  betaK (SseqK X f p.κ i) (p.A i) (TlK p W X i)

/-- The structured parts. -/
noncomputable def slK (X : ℕ) (f : Fin nc → ZMod (W * M') → ℝ) (i : ℕ) (j : Fin nc) :
    ZMod (W * M') → ℝ :=
  sm (βlK p X f i) (f j)

variable {L X : ℕ} {f : Fin nc → ZMod (W * M') → ℝ}

theorem card_Sl_leK (hsupp : ∀ j x, f j x ≠ 0 → x.val ≤ X) (hsum : ∀ j, ∑ x, |f j x| ≤ 2 * X)
    (hR : ∀ j, ∑ ξ, ‖ft (fun x => (f j x : ℂ)) ξ‖ ^ 3 ≤ 3 * p.C / nc * (W * M' : ℕ) * X ^ 2) (hX : 1 ≤ X)
    (i : ℕ) : (SseqK X f p.κ i).card ≤ p.d i := by
  induction i with
  | zero => simp [SseqK, p.hd0]
  | succ i ih =>
    have := card_Sseq_succ_leK f p.κ hsupp hsum hR hX i (p.hκ0 i) (p.hκ1 i)
    rw [p.hd i]; omega

/-- Validity of the levels at scale `X`. -/
structure LevelOKK (p : TRPar) (W M' L X : ℕ) [NeZero W] [NeZero M'] (B : ℝ) (i : ℕ) : Prop where
  T1 : 1 ≤ TlK p W X i
  TM : 2 * TlK p W X i ≤ M'
  Bδ : B / (p.μ i * TlK p W X i) ≤ p.δ

theorem sl_leK (hf : ColourPartsK W M' L X f) (hWL : ∀ q, q.Prime → q ∣ W → q ≤ L) (hW2 : 2 ≤ W)
    (hWX : W ≤ X) (hXM : X < W * M') {B : ℝ} (hB : 0 ≤ B) (hP : FibreUniform W L X B)
    (hsupp : ∀ j x, f j x ≠ 0 → x.val ≤ X) (hsum : ∀ j, ∑ x, |f j x| ≤ 2 * X)
    (hR : ∀ j, ∑ ξ, ‖ft (fun x => (f j x : ℂ)) ξ‖ ^ 3 ≤ 3 * p.C / nc * (W * M' : ℕ) * X ^ 2) (hX : 1 ≤ X)
    {i : ℕ} (hi : LevelOKK p W M' L X B i) (j : Fin nc) (x : ZMod (W * M')) :
    slK p X f i j x ≤ 2 * varpi W :=
  sm_f_leK hf hWL hW2 hWX hXM hi.T1 hi.TM (p.hA i) (p.hnB i) (card_Sl_leK p hsupp hsum hR hX i)
    hB hP (by linarith [p.hδ1]) hi.Bδ j x

/-- **Energy pigeonhole at scale `X`.** -/
theorem exists_levelK (hf : ColourPartsK W M' L X f) (hWL : ∀ q, q.Prime → q ∣ W → q ≤ L)
    (hW2 : 2 ≤ W) (hWX : W ≤ X) (hXM : X < W * M') {B : ℝ} (hB : 0 ≤ B) (hP : FibreUniform W L X B)
    (hsupp : ∀ j x, f j x ≠ 0 → x.val ≤ X) (hsum : ∀ j, ∑ x, |f j x| ≤ 2 * X)
    (hR : ∀ j, ∑ ξ, ‖ft (fun x => (f j x : ℂ)) ξ‖ ^ 3 ≤ 3 * p.C / nc * (W * M' : ℕ) * X ^ 2) (hX : 1 ≤ X)
    (hlam : ∑ x, lamG (W := W) (M' := M') L X x ≤ 2 * X)
    (hlev : ∀ i ≤ p.I, LevelOKK p W M' L X B i) :
    ∃ i < p.I, ∑ j, ∑ x, (slK p X f (i + 1) j x - slK p X f i j x) ^ 2 ≤
      (4 / p.I + 8 * p.ζ) * (varpi W * X) := by
  have hϖ := varpi_pos (W := W) (by omega)
  have hXr : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hfsum : ∑ j, ∑ x, f j x ≤ 2 * X := by
    rw [sum_comm]; simp_rw [hf.sum]; exact hlam
  -- energies
  set E : ℕ → ℝ := fun i => ∑ j, ∑ x, slK p X f i j x ^ 2
  set b : ℕ → ℝ := fun i => 2 * Zdef (SseqK X f p.κ i) (SseqK X f p.κ (i + 1)) (p.A i) (p.A (i + 1))
    (TlK p W X i) (TlK p W X (i + 1)) * ∑ j, ∑ x, slK p X f i j x * f j x
  set a : ℕ → ℝ := fun i => ∑ j, ∑ x, (slK p X f (i + 1) j x - slK p X f i j x) ^ 2
  have hsl0 : ∀ i j x, 0 ≤ slK p X f i j x := fun i j x =>
    sm_nonneg (fun t => (betaK_pos _ _ _ t).le) (hf.nonneg j) x
  have hsum_sl : ∀ i j, ∑ x, slK p X f i j x = ∑ x, f j x := fun i j => sum_sm (sum_betaK _ _ _) (f j)
  have hstep : ∀ i < p.I, a i ≤ E (i + 1) - E i + b i := by
    intro i hi
    have hT : 0 < TlK p W X i := by linarith [(hlev i hi.le).T1]
    simp only [a, E, b]
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have := energy_step (S := SseqK X f p.κ i) (S' := SseqK X f p.κ (i + 1)) (A' := p.A (i + 1))
      (T' := TlK p W X (i + 1)) hT (p.hA i) (hf.nonneg j)
    simp only [slK, βlK]
    linarith
  have hE0 : 0 ≤ E 0 := by positivity
  have hEI : E p.I ≤ 4 * (varpi W * X) := by
    have hlv := hlev p.I le_rfl
    calc E p.I ≤ ∑ j, ∑ x, 2 * varpi W * slK p X f p.I j x :=
          sum_le_sum fun j _ => sum_le_sum fun x _ => by
            have h1 := sl_leK p hf hWL hW2 hWX hXM hB hP hsupp hsum hR hX hlv j x
            have h2 := hsl0 p.I j x
            nlinarith
      _ = 2 * varpi W * ∑ j, ∑ x, f j x := by simp_rw [← mul_sum, hsum_sl]
      _ ≤ 2 * varpi W * (2 * X) := mul_le_mul_of_nonneg_left hfsum (by positivity)
      _ = 4 * (varpi W * X) := by ring
  have hb : ∀ i < p.I, b i ≤ 8 * p.ζ * (varpi W * X) := by
    intro i hi
    have hlv := hlev i hi.le
    have hlv' := hlev (i + 1) hi
    have hT0 : 0 < TlK p W X i := by linarith [hlv.T1]
    have h2T : 2 * TlK p W X (i + 1) ≤ TlK p W X i := by
      unfold TlK
      have : (0 : ℝ) ≤ X / W := by positivity
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (p.hτ2 i) this
    have hZ := Zbound_muK hT0 (p.hA i) hlv'.T1 hlv'.TM (p.hA (i + 1))
      (p.hnB (i + 1)) (card_Sl_leK p hsupp hsum hR hX i) (card_Sl_leK p hsupp hsum hR hX (i + 1))
      h2T (Sseq_mono_succK X f p.κ i) (p.hρ (i + 1))
    have hZ' : Zdef (SseqK X f p.κ i) (SseqK X f p.κ (i + 1)) (p.A i) (p.A (i + 1))
        (TlK p W X i) (TlK p W X (i + 1)) ≤ p.ζ := by
      refine hZ.trans (le_trans (le_of_eq ?_) (p.hZ i hi))
      have hY : (0 : ℝ) < X / W := by
        have : (0 : ℝ) < X := by exact_mod_cast hX
        have : (0 : ℝ) < W := by exact_mod_cast (show 0 < W by omega)
        positivity
      have e : 480 * TlK p W X (i + 1) / (TlK p W X i * muL (p.d (i + 1)) (p.A (i + 1)) (p.nB (i + 1)) ^ 2) =
          480 * p.τ (i + 1) / (p.τ i * muL (p.d (i + 1)) (p.A (i + 1)) (p.nB (i + 1)) ^ 2) := by
        unfold TlK; have := p.hτ0 i; field_simp
      rw [e]
    have hZ0 : 0 ≤ Zdef (SseqK X f p.κ i) (SseqK X f p.κ (i + 1)) (p.A i) (p.A (i + 1))
        (TlK p W X i) (TlK p W X (i + 1)) := Zdef_nonneg (by linarith [hlv.T1]) (p.hA i)
    have hin : ∑ j, ∑ x, slK p X f i j x * f j x ≤ 4 * (varpi W * X) := by
      calc ∑ j, ∑ x, slK p X f i j x * f j x ≤ ∑ j, ∑ x, 2 * varpi W * f j x :=
            sum_le_sum fun j _ => sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_right (sl_leK p hf hWL hW2 hWX hXM hB hP hsupp hsum hR hX hlv j x)
                (hf.nonneg j x)
        _ = 2 * varpi W * ∑ j, ∑ x, f j x := by simp_rw [← mul_sum]
        _ ≤ 2 * varpi W * (2 * X) := mul_le_mul_of_nonneg_left hfsum (by positivity)
        _ = 4 * (varpi W * X) := by ring
    have hin0 : 0 ≤ ∑ j, ∑ x, slK p X f i j x * f j x :=
      sum_nonneg fun j _ => sum_nonneg fun x _ => mul_nonneg (hsl0 i j x) (hf.nonneg j x)
    simp only [b]
    calc 2 * Zdef (SseqK X f p.κ i) (SseqK X f p.κ (i + 1)) (p.A i) (p.A (i + 1)) (TlK p W X i)
          (TlK p W X (i + 1)) * ∑ j, ∑ x, slK p X f i j x * f j x
        ≤ 2 * p.ζ * (4 * (varpi W * X)) := by have := p.hζ; gcongr
      _ = 8 * p.ζ * (varpi W * X) := by ring
  obtain ⟨i, hi, hai⟩ := exists_smallK a E b p.hI hstep hE0 hEI hb
  refine ⟨i, hi, hai.trans (le_of_eq ?_)⟩
  have : (0 : ℝ) < p.I := by exact_mod_cast p.hI
  field_simp

end RamseyGoldbach.TR
