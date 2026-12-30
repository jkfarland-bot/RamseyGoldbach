/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.TRFixedD
public import RamseyGoldbach.TRWindows
public import RamseyGoldbach.KFixedD

@[expose] public section

/-!
# Lemma TR: windows, the choice of `k₀` and `B`, and the good units

* `card_window_geK`: a window `[2P₀, 2P₀ + Q)` holds one even `N` for each even class mod `Q`.
* `card_of_windowsK`: double counting over the windows.
* `exists_k₀_BK`: Dirichlet's `k₀` and the Bohr set `B` (Step 4).
* `card_good_geK`: outside few `P₀`, most units are good (Step 5).
-/

namespace RamseyGoldbach.TR

variable {nc : ℕ} [NeZero nc]

open Finset Real Kernel RamseyGoldbach.Fourier

open Classical in
/-- Each even class mod `Q` (`2 ∣ Q`) has a representative `N` in the window, and it is even. -/
theorem card_window_geK {Q : ℕ} [NeZero Q] (hQ : 2 ∣ Q) (P₀ : ℕ) (C : Finset (ZMod Q))
    (hC : C ⊆ evenClasses Q) :
    C.card ≤ #((Ico (2 * P₀) (2 * P₀ + Q) : Finset ℕ).filter fun N : ℕ => Even N ∧ (N : ZMod Q) ∈ C) := by
  refine card_le_card_of_injOn (fun c => pu Q (2 * P₀) c) (fun c hc => ?_)
    (fun c _ c' _ h => pu_inj (P₀ := 2 * P₀) h)
  have h1 := pu_ge (2 * P₀) c
  have h2 := pu_lt (2 * P₀) c
  have h3 := pu_cast (2 * P₀) c
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨h1, h2⟩, ?_, by rw [h3]; exact hc⟩
  have hev : Even c.val := by
    have := hC hc; unfold evenClasses at this; exact (mem_filter.mp this).2
  rw [← h3, ZMod.val_natCast] at hev
  show Even (pu Q (2 * P₀) c)
  rw [← Nat.div_add_mod (pu Q (2 * P₀) c) Q]
  exact ((even_iff_two_dvd.mpr hQ).mul_right _).add hev

open Classical in
/-- Double counting over windows. -/
theorem card_of_windowsK {Q R : ℕ} (G : ℕ → Prop) (GP : Finset ℕ) (hGP : GP ⊆ range R) {m : ℕ}
    (hm : ∀ P₀ ∈ GP, m ≤ #((Ico (2 * P₀) (2 * P₀ + Q)).filter fun N => Even N ∧ G N)) :
    GP.card * m ≤ #((range (2 * R + Q)).filter fun N => Even N ∧ G N) * (Q / 2 + 1) := by
  set T := (range (2 * R + Q)).filter fun N => Even N ∧ G N
  have h1 : GP.card * m ≤ ∑ P₀ ∈ GP, #((Ico (2 * P₀) (2 * P₀ + Q)).filter fun N => Even N ∧ G N) := by
    rw [card_eq_sum_ones, sum_mul, one_mul]; exact sum_le_sum hm
  refine h1.trans ?_
  have h2 : ∀ P₀ ∈ GP, #((Ico (2 * P₀) (2 * P₀ + Q)).filter fun N => Even N ∧ G N) =
      ∑ N ∈ T, if 2 * P₀ ≤ N ∧ N < 2 * P₀ + Q then 1 else 0 := by
    intro P₀ hP
    rw [← card_filter]
    congr 1
    ext N
    have := mem_range.mp (hGP hP)
    simp only [mem_filter, mem_Ico, mem_range, T]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, h3⟩, h1, h2⟩
    · rintro ⟨⟨_, h3⟩, h1, h2⟩; exact ⟨⟨h1, h2⟩, h3⟩
  rw [sum_congr rfl h2, sum_comm]
  rw [card_eq_sum_ones, sum_mul, one_mul]
  refine sum_le_sum fun N _ => ?_
  rw [← card_filter]
  refine (card_le_card (s := GP.filter _) (t := Icc (N / 2 - Q / 2) (N / 2)) ?_).trans ?_
  · intro P₀ hP
    have := (mem_filter.mp hP).2
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [Nat.card_Icc]; omega

variable {M' : ℕ} [NeZero M']

/-- **Step 4**: Dirichlet's `k₀` and the Bohr set. -/
theorem exists_k₀_BK (S : Finset (ZMod M')) {n d : ℕ} (hn : 0 < n) (hd : S.card ≤ d) (y : ℝ) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ k₀ ≤ n ^ d ∧ (∀ θ ∈ S, nrm (θ * (k₀ : ZMod M')) < 1 / n) ∧
    ∃ B : Finset ℤ, (∀ t ∈ B, |t| ≤ ⌊y⌋₊ ∧ ∀ θ ∈ S, nrm (θ * ((k₀ * t : ℤ) : ZMod M')) < 1 / n) ∧
      y / (n ^ d : ℕ) ≤ B.card := by
  obtain ⟨k₀, hk1, hk2, hk3⟩ := dirichlet S hn
  have hpow : n ^ S.card ≤ n ^ d := Nat.pow_le_pow_right hn hd
  refine ⟨k₀, hk1, hk2.trans hpow, hk3, ?_⟩
  obtain ⟨B, hB, hBc⟩ := bohr_card (S.image (· * (k₀ : ZMod M'))) hn ⌊y⌋₊
  refine ⟨B, fun t ht => ⟨(hB t ht).1, fun θ hθ => ?_⟩, ?_⟩
  · have := (hB t ht).2 (θ * k₀) (mem_image_of_mem _ hθ)
    rwa [show θ * (k₀ : ZMod M') * (t : ZMod M') = θ * ((k₀ * t : ℤ) : ZMod M') by push_cast; ring]
      at this
  · refine le_trans ?_ hBc
    have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hc : (S.image (· * (k₀ : ZMod M'))).card ≤ d := (card_image_le).trans hd
    have h1 : (n : ℝ) ^ (S.image (· * (k₀ : ZMod M'))).card ≤ (n ^ d : ℕ) := by
      push_cast; exact pow_le_pow_right₀ hnr hc
    have h2 : y ≤ (⌊y⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one y).le
    have h3 : (0 : ℝ) < (n : ℝ) ^ (S.image (· * (k₀ : ZMod M'))).card := by positivity
    calc y / (n ^ d : ℕ) ≤ ((⌊y⌋₊ : ℝ) + 1) / (n ^ d : ℕ) := by gcongr
      _ ≤ ((⌊y⌋₊ : ℝ) + 1) / (n : ℝ) ^ (S.image (· * (k₀ : ZMod M'))).card := by gcongr

variable {W : ℕ} [NeZero W]

open Classical in
/-- **Step 5**: few `P₀` have many bad units. -/
theorem card_badP_smallK (p : TRPar) {k₀ : ℕ} [NeZero (W * k₀)] (hW : W ≠ 0) (hk : k₀ ≠ 0)
    (hpr : ∀ q, q.Prime → q ∣ k₀ → q ∣ W) (e : Fin nc → ZMod (W * M') → ℝ) (Bs : Finset ℤ)
    {X : ℕ} (hXQ : X + W * k₀ ≤ W * M')
    (he : ∑ j, ∑ x, e j x ^ 2 ≤ (4 / p.I + 8 * p.ζ) * (varpi W * X)) :
    (#((range X).filter fun P₀ => (nc : ℝ) ^ 4 * p.ε₀ * (Nat.totient (W * k₀) : ℝ) <
      #((Box.unitsF (ZMod (W * k₀))).filter fun u => ¬ GoodAtK (W * M') (W * k₀) P₀ e Bs (εG / (nc : ℝ) ^ 4) (varpi W) u)) : ℝ)
      ≤ p.δ * X := by
  have hϖ := varpi_pos (W := W) (Nat.pos_of_ne_zero hW)
  have hφ : (0 : ℝ) < Nat.totient (W * k₀) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hG : (0 : ℝ) < εG / (nc : ℝ) ^ 4 := by
    have : (0 : ℝ) < nc := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne nc)
    unfold εG; positivity
  have hG0 : (0 : ℝ) < εG := by unfold εG; norm_num
  have hε4 : (0 : ℝ) < (nc : ℝ) ^ 4 * p.ε₀ := by
    have : (0 : ℝ) < nc := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne nc)
    have := p.hε₀; positivity
  have h := card_badP_leK (Nn := W * M') (Q := W * k₀) e Bs hG hϖ hε4 hφ hXQ (Box.unitsF (ZMod (W * k₀)))
  refine h.trans ?_
  have hv := varpi_mul_totient hW hk hpr
  have hpig := p.hpig
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have e1 : 3 * ((W * k₀ : ℕ) : ℝ) / (εG / (nc : ℝ) ^ 4 * varpi W ^ 2 * ((nc : ℝ) ^ 4 * p.ε₀) *
      (Nat.totient (W * k₀) : ℝ)) = 3 / (εG * p.ε₀ * varpi W) := by
    have : (0 : ℝ) < nc := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne nc)
    rw [← hv]; have := p.hε₀; unfold εG; field_simp
  rw [e1]
  have hc : 0 ≤ 3 / (εG * p.ε₀ * varpi W) := by have := p.hε₀; positivity
  calc 3 / (εG * p.ε₀ * varpi W) * ∑ j, ∑ x, e j x ^ 2
      ≤ 3 / (εG * p.ε₀ * varpi W) * ((4 / p.I + 8 * p.ζ) * (varpi W * X)) := by gcongr
    _ = 3 * (4 / p.I + 8 * p.ζ) / (εG * p.ε₀) * X := by have := p.hε₀; field_simp
    _ ≤ 3 * (p.δ * εG * p.ε₀ / 3) / (εG * p.ε₀) * X := by have := p.hε₀; gcongr
    _ = p.δ * X := by have := p.hε₀; field_simp

open Classical in
theorem card_good_geK {Q : ℕ} [NeZero Q] (P : ZMod Q → Prop) {ε₀ : ℝ}
    (h : ¬ ε₀ * (Nat.totient Q : ℝ) < #((Box.unitsF (ZMod Q)).filter fun u => ¬ P u)) :
    (1 - ε₀) * (Nat.totient Q : ℝ) ≤ #((Box.unitsF (ZMod Q)).filter P) := by
  push Not at h
  have h1 := card_filter_add_card_filter_not (s := Box.unitsF (ZMod Q)) P
  have h2 : (Box.unitsF (ZMod Q)).card = Nat.totient Q := by
    rw [Box.card_unitsF_eq, ZMod.card_units_eq_totient]
  have : (#((Box.unitsF (ZMod Q)).filter P) : ℝ) + #((Box.unitsF (ZMod Q)).filter fun u => ¬ P u) =
      Nat.totient Q := by exact_mod_cast h1.trans h2
  linarith

end RamseyGoldbach.TR
