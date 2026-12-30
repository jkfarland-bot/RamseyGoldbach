/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.TRWindows
public import RamseyGoldbach.TRFixedX
public import RamseyGoldbach.KWindows

@[expose] public section

/-!
# Lemma TR at a fixed scale `X`

`tr_fixedK`: given the prime-free core in the form `hcore` (supplied later by `prop36`), many even
`N < 2X` have `Σ_j f_j ⋆ f_j(N) ≥ c* X`.
-/

namespace RamseyGoldbach.TR

variable {nc : ℕ} [NeZero nc]

open Finset Real Kernel RamseyGoldbach.Fourier

theorem card_evenClasses_geK {Q : ℕ} [NeZero Q] (hQ : 2 ∣ Q) : Q / 2 ≤ (evenClasses Q).card := by
  classical
  have : (range (Q / 2)).card ≤ (evenClasses Q).card := by
    refine card_le_card_of_injOn (fun k => ((2 * k : ℕ) : ZMod Q)) (fun k hk => ?_)
      (fun k hk k' hk' h => ?_)
    · have hk := mem_range.mp hk
      have hlt : 2 * k < Q := by omega
      simp only [evenClasses, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; exact even_two_mul k
    · have hk := mem_range.mp hk; have hk' := mem_range.mp hk'
      have := congrArg ZMod.val h
      simp only [ZMod.val_natCast] at this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
  simpa using this

theorem card_mid_geK {X : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < X) :
    b - a - 1 ≤ (#((range X).filter fun P : ℕ => a ≤ P ∧ (P : ℝ) ≤ b) : ℝ) := by
  have hb0 : 0 ≤ b := ha.trans hab
  have hsub : Icc ⌈a⌉₊ ⌊b⌋₊ ⊆ (range X).filter fun P : ℕ => a ≤ P ∧ (P : ℝ) ≤ b := by
    intro P hP
    obtain ⟨h1, h2⟩ := mem_Icc.mp hP
    have h3 := (Nat.le_floor_iff hb0).mp h2
    refine mem_filter.mpr ⟨mem_range.mpr ?_, Nat.ceil_le.mp h1, h3⟩
    exact_mod_cast h3.trans_lt hb
  refine le_trans ?_ (Nat.cast_le.mpr (card_le_card hsub))
  rw [Nat.card_Icc]
  have h1 : (⌈a⌉₊ : ℝ) < a + 1 := Nat.ceil_lt_add_one ha
  have h2 : b - 1 < (⌊b⌋₊ : ℝ) := Nat.sub_one_lt_floor b
  rcases le_or_gt ⌈a⌉₊ (⌊b⌋₊ + 1) with h | h
  · rw [Nat.cast_sub h]; push_cast; linarith
  · rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero]
    have : (⌊b⌋₊ : ℝ) + 1 < ⌈a⌉₊ := by exact_mod_cast h
    linarith

variable {W M' : ℕ} [NeZero W] [NeZero M']

set_option maxHeartbeats 1000000 in
open Classical in
/-- **Lemma TR at a fixed scale.** -/
theorem tr_fixedK (p : TRPar) {L X : ℕ} {f : Fin nc → ZMod (W * M') → ℝ}
    (hf : ColourPartsK W M' L X f) (hWL : ∀ q, q.Prime → q ∣ W → q ≤ L) (hW2 : 2 ≤ W) (h2W : 2 ∣ W)
    (hWX : W ≤ X) (hXM : X < W * M') (h2X : 2 * X ≤ W * M')
    {B : ℝ} (hB : 0 ≤ B) (hP : FibreUniform W L X B)
    (hsupp : ∀ j x, f j x ≠ 0 → x.val ≤ X) (hsum : ∀ j, ∑ x, |f j x| ≤ 2 * X)
    (hR : ∀ j, ∑ ξ, ‖ft (fun x => (f j x : ℂ)) ξ‖ ^ 3 ≤ 3 * p.C / nc * (W * M' : ℕ) * X ^ 2) (hX : 1 ≤ X)
    (hlam : ∑ x, lamG (W := W) (M' := M') L X x ≤ 2 * X)
    (hlev : ∀ i ≤ p.I, LevelOKK p W M' L X B i)
    (hhY : ∀ i ≤ p.I, 1 ≤ p.h i * ((X : ℝ) / W))
    (hWQ0 : ∀ i ≤ p.I, ∀ q, q.Prime → q ≤ p.Q0 i → q ∣ W)
    (hwrap : ∀ i ≤ p.I, p.Q0 i * (2 * ⌊p.h i * ((X : ℝ) / W)⌋₊ + 1) ≤ M')
    (hY : ∀ i ≤ p.I, 2 * (p.Q0 i : ℝ) + 6 ≤ p.δ * ((X : ℝ) / W))
    (hNn : ∀ i ≤ p.I, X + W * p.Q0 i < W * M')
    (hQX : ∀ i ≤ p.I, ((W * p.Q0 i : ℕ) : ℝ) ≤ 2 * p.δ * X)
    {θ : ℝ} (hθ : 0 ≤ θ)
    (hcore : ∀ i ≤ p.I, ∀ k₀ : ℕ, 1 ≤ k₀ → k₀ ≤ p.Q0 i → ∀ _ : NeZero (W * k₀),
      ∀ (Γ : Finset (ZMod (W * k₀))) (g : ZMod (W * k₀) → Fin nc), (∀ u ∈ Γ, IsUnit u) →
      (1 - (nc : ℝ) ^ 4 * p.ε₀) * (Nat.totient (W * k₀) : ℝ) ≤ Γ.card →
      θ * ((evenClasses (W * k₀)).card : ℝ) ≤
        (#{c ∈ evenClasses (W * k₀) | (nc : ℝ) ^ 2 * (nc + 1) / 36 * p.τf (p.Q0 i) * rQ c ≤ monoCountK Γ g c} : ℕ)) :
    ∃ i < p.I, θ * ((1 - 3 * p.δ) * X - 1) * (1 - 2 / W) - p.δ * X ≤
      (#((range (2 * X)).filter fun N : ℕ => Even N ∧
        p.cstar i * X ≤ ∑ j, rconv (f j) (N : ZMod (W * M'))) : ℝ) := by
  have hW0 : 0 < W := by omega
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW0
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have hδ0 := p.hδ0
  have hδ1 := p.hδ1
  obtain ⟨i, hiI, he⟩ := exists_levelK p hf hWL hW2 hWX hXM hB hP hsupp hsum hR hX hlam hlev
  have hi : i ≤ p.I := hiI.le
  refine ⟨i, hiI, ?_⟩
  set S := SseqK X f p.κ i
  have hcard := card_Sl_leK p hsupp hsum hR hX i
  obtain ⟨k₀, hk1, hkQ, hkθ, Bs, hBs, hBcard⟩ :=
    exists_k₀_BK S (p.hnD i) hcard (p.h i * ((X : ℝ) / W))
  have hkQ' : k₀ ≤ p.Q0 i := hkQ
  have hk0 : k₀ ≠ 0 := by omega
  haveI : NeZero (W * k₀) := ⟨Nat.mul_ne_zero hW0.ne' hk0⟩
  have hprimes : ∀ q, q.Prime → q ∣ k₀ → q ∣ W := fun q hq hqk =>
    hWQ0 i hi q hq ((Nat.le_of_dvd (by omega) hqk).trans hkQ')
  set e : Fin nc → ZMod (W * M') → ℝ := fun j x => slK p X f (i + 1) j x - slK p X f i j x
  have hXQ : X + W * k₀ ≤ W * M' := by
    have := hNn i hi; have : W * k₀ ≤ W * p.Q0 i := Nat.mul_le_mul_left _ hkQ'; omega
  -- bad `P₀`
  set bad := (range X).filter fun P₀ => (nc : ℝ) ^ 4 * p.ε₀ * (Nat.totient (W * k₀) : ℝ) <
    #((Box.unitsF (ZMod (W * k₀))).filter fun u => ¬ GoodAtK (W * M') (W * k₀) P₀ e Bs (εG / (nc : ℝ) ^ 4) (varpi W) u)
  have hbad : (bad.card : ℝ) ≤ p.δ * X := card_badP_smallK p hW0.ne' hk0 hprimes e Bs hXQ he
  set mid := (range X).filter fun P : ℕ => p.δ * X ≤ P ∧ (P : ℝ) ≤ (1 - p.δ) * X
  set GP := mid.filter fun P => P ∉ bad
  have hmid : (1 - p.δ) * X - p.δ * X - 1 ≤ (mid.card : ℝ) :=
    card_mid_geK (by positivity) (by nlinarith) (by nlinarith)
  have hGP : (1 - 3 * p.δ) * X - 1 ≤ (GP.card : ℝ) := by
    have h1 := card_filter_add_card_filter_not (s := mid) (fun P => P ∈ bad)
    have h2 : #(mid.filter fun P => P ∈ bad) ≤ bad.card :=
      card_le_card fun P hP => (mem_filter.mp hP).2
    have h3 : (mid.card : ℝ) ≤ GP.card + bad.card := by
      have : mid.card ≤ GP.card + bad.card := by
        rw [← h1, add_comm]; exact Nat.add_le_add_left h2 _
      exact_mod_cast this
    linarith
  -- the good-`N` property for the structured parts
  set Gs : ℕ → Prop := fun N => N < 2 * X ∧
    ((nc : ℝ) + 1) * p.cstar i * X ≤ ∑ j, rconv (slK p X f (i + 1) j) (N : ZMod (W * M'))
  set q := W * k₀ / 2 with hq
  have h2q : 2 * q = W * k₀ := Nat.mul_div_cancel' (dvd_mul_of_dvd_left h2W k₀)
  set mN := ⌈θ * (q : ℝ)⌉₊
  have hwin : ∀ P₀ ∈ GP, mN ≤ #((Ico (2 * P₀) (2 * P₀ + W * k₀)).filter fun N => Even N ∧ Gs N) := by
    intro P₀ hP₀
    have hPm := (mem_filter.mp hP₀)
    have hP1 := (mem_filter.mp hPm.1).2.1
    have hP2 := (mem_filter.mp hPm.1).2.2
    have hnb : ¬ ((nc : ℝ) ^ 4 * p.ε₀ * (Nat.totient (W * k₀) : ℝ) < #((Box.unitsF (ZMod (W * k₀))).filter
        fun u => ¬ GoodAtK (W * M') (W * k₀) P₀ e Bs (εG / (nc : ℝ) ^ 4) (varpi W) u)) := by
      intro h; exact hPm.2 (mem_filter.mpr ⟨(mem_filter.mp hPm.1).1, h⟩)
    set Γ := (Box.unitsF (ZMod (W * k₀))).filter fun u => GoodAtK (W * M') (W * k₀) P₀ e Bs (εG / (nc : ℝ) ^ 4) (varpi W) u
    have hΓc := card_good_geK (fun u => GoodAtK (W * M') (W * k₀) P₀ e Bs (εG / (nc : ℝ) ^ 4) (varpi W) u) hnb
    set g : ZMod (W * k₀) → Fin nc := fun u => colourOfK
      (fun j => slK p X f i j ((pu (W * k₀) P₀ u : ℕ) : ZMod (W * M'))) ((1 - 2 * p.δ) * varpi W / nc)
    have hΓu : ∀ u ∈ Γ, IsUnit u := fun u hu => (Box.mem_unitsF _).mp (mem_filter.mp hu).1
    have hC := hcore i hi k₀ hk1 hkQ' inferInstance Γ g hΓu hΓc
    set C := (evenClasses (W * k₀)).filter fun c => (nc : ℝ) ^ 2 * (nc + 1) / 36 * p.τf (p.Q0 i) * rQ c ≤ monoCountK Γ g c
    have hmC : mN ≤ C.card := by
      refine Nat.ceil_le.mpr (le_trans ?_ hC)
      have := card_evenClasses_geK (Q := W * k₀) (dvd_mul_of_dvd_left h2W k₀)
      gcongr
    refine hmC.trans ((card_window_geK (dvd_mul_of_dvd_left h2W k₀) P₀ C (filter_subset _ _)).trans
      (card_le_card fun N hN => ?_))
    obtain ⟨hNI, hNe, hNC⟩ := mem_filter.mp hN
    obtain ⟨hN1, hN2⟩ := mem_Ico.mp hNI
    refine mem_filter.mpr ⟨hNI, hNe, ?_, ?_⟩
    · have hQ := hQX i hi
      have : ((W * k₀ : ℕ) : ℝ) ≤ ((W * p.Q0 i : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_left _ hkQ'
      have h3 : (N : ℝ) < 2 * P₀ + ((W * k₀ : ℕ) : ℝ) := by exact_mod_cast hN2
      have : (N : ℝ) < 2 * X := by nlinarith
      exact_mod_cast this
    · have hmono := (mem_filter.mp hNC).2
      have hwr : W * k₀ * (2 * ⌊p.h i * ((X : ℝ) / W)⌋₊ + 1) ≤ W * M' := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hkQ').trans (hwrap i hi))
      have hNn' : X + W * k₀ < W * M' := by
        have := hNn i hi; have : W * k₀ ≤ W * p.Q0 i := Nat.mul_le_mul_left _ hkQ'; omega
      have key := tr1_levelK p hf hWL hW2 hWX hXM hB hP hsupp hsum hR hX hi (hlev i hi) (hhY i hi)
        (hWQ0 i hi) hk1 hkQ' hkθ Bs hBs hBcard hwr (hY i hi) hNn' hP1 hP2 Γ hΓu
        (fun u hu => (mem_filter.mp hu).2) (τ := ((nc : ℝ) + 1) / 4 * p.τf (p.Q0 i))
        (by have := p.hτf (p.Q0 i); positivity) hNe hN1 hN2 (hmono.trans' (le_of_eq (by ring)))
      have : ((nc : ℝ) + 1) * p.cstar i * X =
          ((nc : ℝ) + 1) / 4 * p.τf (p.Q0 i) * p.h i * X / (24 * p.Q0 i) := by
        unfold TRPar.cstar; have := p.Q0_pos i
        field_simp; ring
      rw [this]; exact key
  have hGPr : GP ⊆ range X := fun P hP => (mem_filter.mp (mem_filter.mp hP).1).1
  have hT := card_of_windowsK (Q := W * k₀) (R := X) Gs GP hGPr (m := mN)
    (fun P hP => by convert hwin P hP)
  set T := (range (2 * X + W * k₀)).filter fun N => Even N ∧ Gs N
  -- TR2
  set Z := univ.filter fun z : ZMod (W * M') => ∃ j, p.cstar i * X <
    |rconv (f j) z - rconv (slK p X f (i + 1) j) z|
  have hZ : (Z.card : ℝ) ≤ p.δ * X := tr2_levelK p hsupp hsum hR hX hi (hlev (i + 1) hiI)
  set F := (range (2 * X)).filter fun N : ℕ => Even N ∧
    p.cstar i * X ≤ ∑ j, rconv (f j) (N : ZMod (W * M'))
  have hTF : (T.card : ℝ) ≤ F.card + Z.card := by
    have h1 := card_filter_add_card_filter_not (s := T) (fun N : ℕ => (N : ZMod (W * M')) ∈ Z)
    have h2 : #(T.filter fun N : ℕ => (N : ZMod (W * M')) ∈ Z) ≤ Z.card := by
      refine card_le_card_of_injOn (fun N => (N : ZMod (W * M'))) (fun N hN => (mem_filter.mp hN).2)
        (fun N hN N' hN' h => ?_)
      have a1 := (mem_filter.mp (mem_filter.mp hN).1).2.2.1
      have a2 := (mem_filter.mp (mem_filter.mp hN').1).2.2.1
      have := congrArg ZMod.val h
      simp only [ZMod.val_natCast] at this
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    have h3 : #(T.filter fun N : ℕ => (N : ZMod (W * M')) ∉ Z) ≤ F.card := by
      refine card_le_card (s := T.filter fun N : ℕ => (N : ZMod (W * M')) ∉ Z) (t := F) ?_
      intro N hN
      obtain ⟨hNT, hNZ⟩ := mem_filter.mp hN
      obtain ⟨_, hNe, hN2, hNs⟩ := mem_filter.mp hNT
      refine mem_filter.mpr ⟨mem_range.mpr hN2, hNe, ?_⟩
      have hj : ∀ j, rconv (slK p X f (i + 1) j) (N : ZMod (W * M')) - p.cstar i * X ≤
          rconv (f j) (N : ZMod (W * M')) := by
        intro j
        by_contra hc
        push Not at hc
        apply hNZ
        refine mem_filter.mpr ⟨mem_univ _, j, ?_⟩
        rw [abs_sub_comm]
        exact lt_of_lt_of_le (by linarith) (le_abs_self _)
      have hs := sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin nc))) => hj j)
      simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      linarith [show ((nc : ℝ) + 1) * p.cstar i * X = nc * (p.cstar i * X) + p.cstar i * X by ring]
    have : T.card ≤ F.card + Z.card := by
      rw [← h1, add_comm]; exact Nat.add_le_add h3 h2
    exact_mod_cast this
  -- arithmetic
  have hqpos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hqW : (W : ℝ) ≤ 2 * q + 2 := by
    have : W ≤ 2 * q := by rw [h2q]; exact Nat.le_mul_of_pos_right _ (by omega)
    have : (W : ℝ) ≤ 2 * q := by exact_mod_cast this
    linarith
  have hA : 0 ≤ (1 - 3 * p.δ) * X - 1 := by
    have h6 : (6 : ℝ) ≤ X / W := by
      have := hY i hi
      have : (0 : ℝ) ≤ p.Q0 i := Nat.cast_nonneg _
      have hXW : 0 ≤ (X : ℝ) / W := by positivity
      have : p.δ * (X / W) ≤ X / W := mul_le_of_le_one_left hXW (by linarith)
      linarith
    have : (X : ℝ) / W ≤ X := div_le_self hXr.le (by exact_mod_cast hW0)
    have : (97 / 100 : ℝ) * X ≤ (1 - 3 * p.δ) * X := by gcongr; linarith
    linarith
  have hT' : GP.card * mN ≤ T.card * (q + 1) := by convert hT using 3; ext N; simp [T]
  have hTr : (GP.card : ℝ) * mN ≤ T.card * (q + 1) := by exact_mod_cast hT'
  have hmN : θ * q ≤ (mN : ℝ) := Nat.le_ceil _
  have hfac : (1 - 2 / (W : ℝ)) * (q + 1) ≤ q := by
    have : 1 ≤ 2 * ((q : ℝ) + 1) / W := by rw [le_div_iff₀ hWr]; linarith
    calc (1 - 2 / (W : ℝ)) * (q + 1) = q + 1 - 2 * ((q : ℝ) + 1) / W := by ring
      _ ≤ q := by linarith
  have h1 : θ * ((1 - 3 * p.δ) * X - 1) * (1 - 2 / W) * (q + 1) ≤ T.card * (q + 1) := by
    calc θ * ((1 - 3 * p.δ) * X - 1) * (1 - 2 / W) * (q + 1)
        = θ * ((1 - 3 * p.δ) * X - 1) * ((1 - 2 / W) * (q + 1)) := by ring
      _ ≤ θ * ((1 - 3 * p.δ) * X - 1) * q := by gcongr
      _ = ((1 - 3 * p.δ) * X - 1) * (θ * q) := by ring
      _ ≤ GP.card * mN := by gcongr
      _ ≤ T.card * (q + 1) := hTr
  have h2 : θ * ((1 - 3 * p.δ) * X - 1) * (1 - 2 / W) ≤ T.card := le_of_mul_le_mul_right h1 hqpos
  linarith

end RamseyGoldbach.TR
