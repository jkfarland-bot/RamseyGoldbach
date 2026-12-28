/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.TRMain
public import RamseyGoldbach.TwoLocal

@[expose] public section

/-!
# Two colours: the transference with an unused third colour (seat A1, 28 Dec 2026)

`tr_fixed_two` is `tr_fixed` (the proof text is copied from `TRFixedX.lean`) with one change: if the
third colour part vanishes (`f 2 = 0`), the local colouring built in Step 5 never takes the value `2`
on a unit, so the prime-free core is needed only for colourings avoiding `2` on `Γ`.
-/

namespace RamseyGoldbach.TR

open Finset Real Kernel RamseyGoldbach.Fourier

variable {W M' : ℕ} [NeZero W] [NeZero M']

theorem sl_two_zero (p : TRPar) {X : ℕ} {f : Fin 3 → ZMod (W * M') → ℝ} (hf2 : ∀ x, f 2 x = 0)
    (i : ℕ) (x : ZMod (W * M')) : sl p X f i 2 x = 0 := by
  unfold sl sm; simp [hf2]

set_option maxHeartbeats 1000000 in
open Classical in
/-- **Lemma TR at a fixed scale.** -/
theorem tr_fixed_two (p : TRPar) {L X : ℕ} {f : Fin 3 → ZMod (W * M') → ℝ}
    (hf : ColourParts W M' L X f) (hf2 : ∀ x, f 2 x = 0) (hWL : ∀ q, q.Prime → q ∣ W → q ≤ L) (hW2 : 2 ≤ W) (h2W : 2 ∣ W)
    (hWX : W ≤ X) (hXM : X < W * M') (h2X : 2 * X ≤ W * M')
    {B : ℝ} (hB : 0 ≤ B) (hP : FibreUniform W L X B)
    (hsupp : ∀ j x, f j x ≠ 0 → x.val ≤ X) (hsum : ∀ j, ∑ x, |f j x| ≤ 2 * X)
    (hR : ∀ j, ∑ ξ, ‖ft (fun x => (f j x : ℂ)) ξ‖ ^ 3 ≤ p.C * (W * M' : ℕ) * X ^ 2) (hX : 1 ≤ X)
    (hlam : ∑ x, lamG (W := W) (M' := M') L X x ≤ 2 * X)
    (hlev : ∀ i ≤ p.I, LevelOK p W M' L X B i)
    (hhY : ∀ i ≤ p.I, 1 ≤ p.h i * ((X : ℝ) / W))
    (hWQ0 : ∀ i ≤ p.I, ∀ q, q.Prime → q ≤ p.Q0 i → q ∣ W)
    (hwrap : ∀ i ≤ p.I, p.Q0 i * (2 * ⌊p.h i * ((X : ℝ) / W)⌋₊ + 1) ≤ M')
    (hY : ∀ i ≤ p.I, 2 * (p.Q0 i : ℝ) + 6 ≤ p.δ * ((X : ℝ) / W))
    (hNn : ∀ i ≤ p.I, X + W * p.Q0 i < W * M')
    (hQX : ∀ i ≤ p.I, ((W * p.Q0 i : ℕ) : ℝ) ≤ 2 * p.δ * X)
    {θ : ℝ} (hθ : 0 ≤ θ)
    (hcore : ∀ i ≤ p.I, ∀ k₀ : ℕ, 1 ≤ k₀ → k₀ ≤ p.Q0 i → ∀ _ : NeZero (W * k₀),
      ∀ (Γ : Finset (ZMod (W * k₀))) (g : ZMod (W * k₀) → Fin 3), (∀ u ∈ Γ, IsUnit u) →
      (∀ u ∈ Γ, g u ≠ 2) → (1 - p.ε₀) * (Nat.totient (W * k₀) : ℝ) ≤ Γ.card →
      θ * ((evenClasses (W * k₀)).card : ℝ) ≤
        (#{c ∈ evenClasses (W * k₀) | p.τf (p.Q0 i) * rQ c ≤ monoCount Γ g c} : ℕ)) :
    ∃ i < p.I, θ * ((1 - 3 * p.δ) * X - 1) * (1 - 2 / W) - p.δ * X ≤
      (#((range (2 * X)).filter fun N : ℕ => Even N ∧
        p.cstar i * X ≤ ∑ j, rconv (f j) (N : ZMod (W * M'))) : ℝ) := by
  have hW0 : 0 < W := by omega
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW0
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have hδ0 := p.hδ0
  have hδ1 := p.hδ1
  obtain ⟨i, hiI, he⟩ := exists_level p hf hWL hW2 hWX hXM hB hP hsupp hsum hR hX hlam hlev
  have hi : i ≤ p.I := hiI.le
  refine ⟨i, hiI, ?_⟩
  set S := Sseq X f p.κ i
  have hcard := card_Sl_le p hsupp hsum hR hX i
  obtain ⟨k₀, hk1, hkQ, hkθ, Bs, hBs, hBcard⟩ :=
    exists_k₀_B S (p.hnD i) hcard (p.h i * ((X : ℝ) / W))
  have hkQ' : k₀ ≤ p.Q0 i := hkQ
  have hk0 : k₀ ≠ 0 := by omega
  haveI : NeZero (W * k₀) := ⟨Nat.mul_ne_zero hW0.ne' hk0⟩
  have hprimes : ∀ q, q.Prime → q ∣ k₀ → q ∣ W := fun q hq hqk =>
    hWQ0 i hi q hq ((Nat.le_of_dvd (by omega) hqk).trans hkQ')
  set e : Fin 3 → ZMod (W * M') → ℝ := fun j x => sl p X f (i + 1) j x - sl p X f i j x
  have hXQ : X + W * k₀ ≤ W * M' := by
    have := hNn i hi; have : W * k₀ ≤ W * p.Q0 i := Nat.mul_le_mul_left _ hkQ'; omega
  -- bad `P₀`
  set bad := (range X).filter fun P₀ => p.ε₀ * (Nat.totient (W * k₀) : ℝ) <
    #((Box.unitsF (ZMod (W * k₀))).filter fun u => ¬ GoodAt (W * M') (W * k₀) P₀ e Bs εG (varpi W) u)
  have hbad : (bad.card : ℝ) ≤ p.δ * X := card_badP_small p hW0.ne' hk0 hprimes e Bs hXQ he
  set mid := (range X).filter fun P : ℕ => p.δ * X ≤ P ∧ (P : ℝ) ≤ (1 - p.δ) * X
  set GP := mid.filter fun P => P ∉ bad
  have hmid : (1 - p.δ) * X - p.δ * X - 1 ≤ (mid.card : ℝ) :=
    card_mid_ge (by positivity) (by nlinarith) (by nlinarith)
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
    4 * p.cstar i * X ≤ ∑ j, rconv (sl p X f (i + 1) j) (N : ZMod (W * M'))
  set q := W * k₀ / 2 with hq
  have h2q : 2 * q = W * k₀ := Nat.mul_div_cancel' (dvd_mul_of_dvd_left h2W k₀)
  set mN := ⌈θ * (q : ℝ)⌉₊
  have hwin : ∀ P₀ ∈ GP, mN ≤ #((Ico (2 * P₀) (2 * P₀ + W * k₀)).filter fun N => Even N ∧ Gs N) := by
    intro P₀ hP₀
    have hPm := (mem_filter.mp hP₀)
    have hP1 := (mem_filter.mp hPm.1).2.1
    have hP2 := (mem_filter.mp hPm.1).2.2
    have hnb : ¬ (p.ε₀ * (Nat.totient (W * k₀) : ℝ) < #((Box.unitsF (ZMod (W * k₀))).filter
        fun u => ¬ GoodAt (W * M') (W * k₀) P₀ e Bs εG (varpi W) u)) := by
      intro h; exact hPm.2 (mem_filter.mpr ⟨(mem_filter.mp hPm.1).1, h⟩)
    set Γ := (Box.unitsF (ZMod (W * k₀))).filter fun u => GoodAt (W * M') (W * k₀) P₀ e Bs εG (varpi W) u
    have hΓc := card_good_ge (fun u => GoodAt (W * M') (W * k₀) P₀ e Bs εG (varpi W) u) hnb
    set g : ZMod (W * k₀) → Fin 3 := fun u => colourOf
      (fun j => sl p X f i j ((pu (W * k₀) P₀ u : ℕ) : ZMod (W * M'))) ((1 - 2 * p.δ) * varpi W / 3)
    have hΓu : ∀ u ∈ Γ, IsUnit u := fun u hu => (Box.mem_unitsF _).mp (mem_filter.mp hu).1
    have hNn0 : X + W * k₀ < W * M' := by
      have := hNn i hi; have : W * k₀ ≤ W * p.Q0 i := Nat.mul_le_mul_left _ hkQ'; omega
    have hg2 : ∀ u ∈ Γ, g u ≠ 2 := by
      intro u hu h2
      have hs3 := sum_sl_pu_ge p hf hW2 hWX hXM hB hP hsupp hsum hR hX hi (hlev i hi) hkQ'
        (hY i hi) hNn0 hP1 hP2 (hΓu u hu)
      have hϖ := varpi_pos (W := W) hW0
      have hle : (1 - 2 * p.δ) * varpi W / 3 ≤
          sl p X f i (g u) ((pu (W * k₀) P₀ u : ℕ) : ZMod (W * M')) :=
        le_colourOf (s := fun j => sl p X f i j ((pu (W * k₀) P₀ u : ℕ) : ZMod (W * M')))
          (a := (1 - 2 * p.δ) * varpi W / 3) (by linarith)
      rw [h2, sl_two_zero p hf2] at hle
      have : 0 < (1 - 2 * p.δ) * varpi W / 3 := by
        have : 0 < 1 - 2 * p.δ := by linarith
        positivity
      linarith
    have hC := hcore i hi k₀ hk1 hkQ' inferInstance Γ g hΓu hg2 hΓc
    set C := (evenClasses (W * k₀)).filter fun c => p.τf (p.Q0 i) * rQ c ≤ monoCount Γ g c
    have hmC : mN ≤ C.card := by
      refine Nat.ceil_le.mpr (le_trans ?_ hC)
      have := card_evenClasses_ge (Q := W * k₀) (dvd_mul_of_dvd_left h2W k₀)
      gcongr
    refine hmC.trans ((card_window_ge (dvd_mul_of_dvd_left h2W k₀) P₀ C (filter_subset _ _)).trans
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
      have key := tr1_level p hf hWL hW2 hWX hXM hB hP hsupp hsum hR hX hi (hlev i hi) (hhY i hi)
        (hWQ0 i hi) hk1 hkQ' hkθ Bs hBs hBcard hwr (hY i hi) hNn' hP1 hP2 Γ hΓu
        (fun u hu => (mem_filter.mp hu).2) (p.hτf _).le hNe hN1 hN2 hmono
      have : 4 * p.cstar i * X = p.τf (p.Q0 i) * p.h i * X / (24 * p.Q0 i) := by
        unfold TRPar.cstar; have := p.Q0_pos i
        field_simp; ring
      rw [this]; exact key
  have hGPr : GP ⊆ range X := fun P hP => (mem_filter.mp (mem_filter.mp hP).1).1
  have hT := card_of_windows (Q := W * k₀) (R := X) Gs GP hGPr (m := mN)
    (fun P hP => by convert hwin P hP)
  set T := (range (2 * X + W * k₀)).filter fun N => Even N ∧ Gs N
  -- TR2
  set Z := univ.filter fun z : ZMod (W * M') => ∃ j, p.cstar i * X <
    |rconv (f j) z - rconv (sl p X f (i + 1) j) z|
  have hZ : (Z.card : ℝ) ≤ p.δ * X := tr2_level p hsupp hsum hR hX hi (hlev (i + 1) hiI)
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
      have hj : ∀ j, rconv (sl p X f (i + 1) j) (N : ZMod (W * M')) - p.cstar i * X ≤
          rconv (f j) (N : ZMod (W * M')) := by
        intro j
        by_contra hc
        push Not at hc
        apply hNZ
        refine mem_filter.mpr ⟨mem_univ _, j, ?_⟩
        rw [abs_sub_comm]
        exact lt_of_lt_of_le (by linarith) (le_abs_self _)
      rw [Fin.sum_univ_three] at hNs ⊢
      linarith [hj 0, hj 1, hj 2]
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
