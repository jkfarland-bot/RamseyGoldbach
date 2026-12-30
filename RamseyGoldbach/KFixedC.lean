/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.TRAux
public import RamseyGoldbach.TRFixedC
public import RamseyGoldbach.KFixedB

@[expose] public section

/-!
# Lemma TR at a fixed scale: Step 4 (stability along `Q ℤ`)
-/

namespace RamseyGoldbach.TR

variable {nc : ℕ} [NeZero nc]

open Finset Real Kernel RamseyGoldbach.Fourier

variable {W M' : ℕ} [NeZero W] [NeZero M']

/-- **(‡)**: the structured part is stable under shifts by `Q m = W k₀ m` with `m` in the
local Bohr set. -/
theorem stab_shiftK {S : Finset (ZMod M')} {A T : ℝ} {d : ℕ} (hT : 0 < T) (hA : 0 ≤ A)
    (hd : S.card ≤ d) {f : ZMod (W * M') → ℝ} (hf : ∀ x, 0 ≤ f x) {k₀ H nD : ℕ} (hnD : 0 < nD)
    {ε : ℝ} (hε : k₀ * (H + 1) / T + π * A * d * (2 / nD) ≤ ε) {m : ℤ} (hm : |m| ≤ H + 1)
    (hθ : ∀ θ ∈ S, nrm (θ * ((k₀ * m : ℤ) : ZMod M')) ≤ 2 / nD) (x : ZMod (W * M')) :
    exp (-ε) * sm (betaK S A T) f x ≤
      sm (betaK S A T) f (x + ((((W * k₀ : ℕ) : ℤ) * m : ℤ) : ZMod (W * M'))) := by
  set z : ZMod M' := ((k₀ * m : ℤ) : ZMod M')
  have hx : x + ((((W * k₀ : ℕ) : ℤ) * m : ℤ) : ZMod (W * M')) = x - iota (-z) := by
    rw [iota_neg, sub_neg_eq_add, iota_intCast]; push_cast; ring
  rw [hx]
  have h := sm_shift_ge (S := S) hT hA hf x (-z)
  rw [omegaK_neg] at h
  refine le_trans ?_ h
  refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (sm_nonneg (fun t => (betaK_pos S A T t).le) hf x)
  have hω : omegaK S A T z ≤ ε := by
    unfold omegaK
    have h1 : (absZ z : ℝ) ≤ k₀ * (H + 1) := by
      have := absZ_le_of_cast z (k₀ * m) rfl
      have h2 : ((k₀ * m : ℤ).natAbs : ℝ) ≤ k₀ * (H + 1) := by
        rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul]
        have : (m.natAbs : ℝ) ≤ H + 1 := by
          rw [Nat.cast_natAbs, Int.cast_abs]; exact_mod_cast hm
        gcongr
      exact (by exact_mod_cast this : (absZ z : ℝ) ≤ ((k₀ * m : ℤ).natAbs : ℝ)).trans h2
    have h3 : ∑ θ ∈ S, nrm (θ * z) ≤ d * (2 / nD) := by
      calc ∑ θ ∈ S, nrm (θ * z) ≤ ∑ θ ∈ S, (2 / (nD : ℝ)) := sum_le_sum hθ
        _ = S.card * (2 / nD) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ d * (2 / nD) := by gcongr
    have h4 : (absZ z : ℝ) / T ≤ k₀ * (H + 1) / T := by gcongr
    have h5 : π * A * ∑ θ ∈ S, nrm (θ * z) ≤ π * A * (d * (2 / nD)) := by gcongr
    have : π * A * (d * (2 / nD)) = π * A * d * (2 / nD) := by ring
    linarith
  linarith

end RamseyGoldbach.TR

namespace RamseyGoldbach.TR

variable {nc : ℕ} [NeZero nc]

open Finset Real Kernel RamseyGoldbach.Fourier

theorem natDiv_gtK (n W : ℕ) (hW : 0 < W) : (n : ℝ) / W - 1 < ((n / W : ℕ) : ℝ) := by
  have h := Nat.lt_mul_div_succ n hW
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have : (n : ℝ) < W * ((n / W : ℕ) + 1) := by exact_mod_cast h
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hWr]; linarith

theorem natDiv_leK (n W : ℕ) : ((n / W : ℕ) : ℝ) ≤ (n : ℝ) / W := Nat.cast_div_le

open Classical in
/-- A colour carrying a `1/nc` share of the mass. -/
noncomputable def colourOfK (s : Fin nc → ℝ) (a : ℝ) : Fin nc :=
  if h : ∃ j, a ≤ s j then h.choose else 0

theorem le_colourOfK {s : Fin nc → ℝ} {a : ℝ} (h : nc * a ≤ ∑ j, s j) : a ≤ s (colourOfK s a) := by
  classical
  unfold colourOfK
  by_cases hx : ∃ j, a ≤ s j
  · rw [dif_pos hx]; exact hx.choose_spec
  · exfalso
    push Not at hx
    have hn : (0 : ℝ) < nc := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne nc)
    have : ∑ j, s j < ∑ _j : Fin nc, a :=
      sum_lt_sum_of_nonempty ⟨0, mem_univ _⟩ fun j _ => hx j
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith

variable {W M' : ℕ} [NeZero W] [NeZero M']

/-- The lower majorant at a representative `p_u` of a unit. -/
theorem sum_sl_pu_geK (p : TRPar) {L X : ℕ} {f : Fin nc → ZMod (W * M') → ℝ}
    (hf : ColourPartsK W M' L X f) (hW2 : 2 ≤ W) (hWX : W ≤ X) (hXM : X < W * M')
    {B : ℝ} (hB : 0 ≤ B) (hP : FibreUniform W L X B)
    (hsupp : ∀ j x, f j x ≠ 0 → x.val ≤ X) (hsum : ∀ j, ∑ x, |f j x| ≤ 2 * X)
    (hR : ∀ j, ∑ ξ, ‖ft (fun x => (f j x : ℂ)) ξ‖ ^ 3 ≤ 3 * p.C / nc * (W * M' : ℕ) * X ^ 2) (hX : 1 ≤ X)
    {i : ℕ} (hi : i ≤ p.I) (hlv : LevelOKK p W M' L X B i)
    {k₀ : ℕ} (hkQ : k₀ ≤ p.Q0 i)
    (hY : 2 * (p.Q0 i : ℝ) + 6 ≤ p.δ * ((X : ℝ) / W))
    (hNn : X + W * k₀ < W * M')
    {P₀ : ℕ} (hP1 : p.δ * X ≤ P₀) (hP2 : (P₀ : ℝ) ≤ (1 - p.δ) * X)
    {u : ZMod (W * k₀)} [NeZero (W * k₀)] (hu : IsUnit u) :
    (1 - 2 * p.δ) * varpi W ≤ ∑ j, slK p X f i j ((pu (W * k₀) P₀ u : ℕ) : ZMod (W * M')) := by
  have hW0 : 0 < W := by omega
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW0
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  set Y : ℝ := (X : ℝ) / W with hYdef
  set n := pu (W * k₀) P₀ u
  have hn1 := pu_ge P₀ u
  have hn2 := pu_lt P₀ u
  have hnNn : n < W * M' := by
    have : (P₀ : ℝ) < X := by nlinarith [p.hδ0]
    have : P₀ < X := by exact_mod_cast this
    omega
  set x : ZMod (W * M') := (n : ZMod (W * M'))
  have hxv : x.val = n := ZMod.val_natCast_of_lt hnNn
  -- coprimality
  have hcop : Nat.Coprime (x.val % W) W := by
    rw [hxv]
    have h1 : IsUnit ((n : ℕ) : ZMod (W * k₀)) := by rw [pu_cast]; exact hu
    rw [ZMod.isUnit_iff_coprime] at h1
    have h2 : Nat.Coprime n W := Nat.Coprime.coprime_mul_right_right h1
    rw [Nat.Coprime, ← Nat.gcd_rec]
    exact Nat.Coprime.symm h2
  set V := ⌈p.δ * Y / 2⌉₊
  have hδY : 0 < p.δ * Y := by have := p.hδ0; positivity
  have hV0 : 0 < V := Nat.ceil_pos.mpr (by linarith)
  have hVge : p.δ * Y / 2 ≤ V := Nat.le_ceil _
  have hVlt : (V : ℝ) < p.δ * Y / 2 + 1 := Nat.ceil_lt_add_one (by linarith)
  have hQ0 : (k₀ : ℝ) ≤ p.Q0 i := by exact_mod_cast hkQ
  have hV1 : V ≤ x.val / W := by
    rw [hxv]
    have h1 := natDiv_gtK n W hW0
    have h2 : (P₀ : ℝ) / W ≤ (n : ℝ) / W := by gcongr
    have h3 : p.δ * Y ≤ (P₀ : ℝ) / W := by rw [hYdef, ← mul_div_assoc]; gcongr
    have : (V : ℝ) < ((n / W : ℕ) : ℝ) := by linarith
    exact_mod_cast this.le
  have hV2 : x.val / W + V ≤ (X - x.val % W) / W := by
    rw [hxv]
    have hb : n % W < W := Nat.mod_lt _ hW0
    have h1 := natDiv_leK n W
    have h2 := natDiv_gtK (X - n % W) W hW0
    have h3 : ((X - n % W : ℕ) : ℝ) ≥ X - W := by
      rw [Nat.cast_sub (by omega)]; have : ((n % W : ℕ) : ℝ) < W := by exact_mod_cast hb
      linarith
    have h4 : (n : ℝ) < P₀ + W * k₀ := by exact_mod_cast hn2
    have h5 : (n : ℝ) / W < (1 - p.δ) * Y + k₀ := by
      rw [div_lt_iff₀ hWr, hYdef]
      calc (n : ℝ) < P₀ + W * k₀ := h4
        _ ≤ (1 - p.δ) * X + W * k₀ := by linarith
        _ = ((1 - p.δ) * (X / W) + k₀) * W := by field_simp
    have h6 : ((X - n % W : ℕ) : ℝ) / W ≥ Y - 1 := by
      rw [ge_iff_le, le_div_iff₀ hWr, hYdef]
      have : (X / W - 1 : ℝ) * W = X - W := by field_simp
      linarith
    have : ((n / W : ℕ) : ℝ) + V < (((X - n % W) / W : ℕ) : ℝ) := by
      have := p.hδ1
      nlinarith
    exact_mod_cast this.le
  have hmaj := sum_sm_f_geK hf hW2 hWX hXM hlv.T1 hlv.TM (p.hA i) (p.hnB i)
    (card_Sl_leK p hsupp hsum hR hX i) hB hP hlv.Bδ x hcop V hV0 hV1 hV2
  refine le_trans ?_ hmaj
  have hμ : 0 < muL (p.d i) (p.A i) (p.nB i) := p.μ_pos i
  have htl := p.htail i hi
  have h48 : 48 * TlK p W X i / (V * muL (p.d i) (p.A i) (p.nB i)) ≤ p.δ := by
    refine le_trans ?_ htl
    rw [div_le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hV0) hμ) (mul_pos p.hδ0 hμ)]
    unfold TlK
    have hτ := p.hτ0 i
    have : (0 : ℝ) ≤ muL (p.d i) (p.A i) (p.nB i) := hμ.le
    calc 48 * (p.τ i * (X / W)) * (p.δ * muL (p.d i) (p.A i) (p.nB i))
        = 96 * p.τ i * muL (p.d i) (p.A i) (p.nB i) * (p.δ * Y / 2) := by rw [hYdef]; ring
      _ ≤ 96 * p.τ i * muL (p.d i) (p.A i) (p.nB i) * V := by gcongr
      _ = 96 * p.τ i * (V * muL (p.d i) (p.A i) (p.nB i)) := by ring
  have hϖ := varpi_pos (W := W) hW0
  nlinarith

end RamseyGoldbach.TR
