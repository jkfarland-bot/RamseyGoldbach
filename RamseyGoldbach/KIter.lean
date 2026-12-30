/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.TRClaimU
public import RamseyGoldbach.TRIter
public import RamseyGoldbach.KClaimU

@[expose] public section

/-!
# Lemma TR: the frequency sets of the iteration and the energy pigeonhole

* `SseqK`: `S₀ = ∅`, `S_{i+1} = S_i ∪ proj(Net_i)`, `Net_i` a maximal `2r_i`-separated subset of the
  `κ_i`-spectrum (`netOfK`).
* `card_Sseq_succ_leK`: `|S_{i+1}| ≤ |S_i| + ⌊192πC/κ_i⁴⌋`.
* `exists_smallK`: the pigeonhole step of the energy increment.
-/

namespace RamseyGoldbach.TR

variable {nc : ℕ} [NeZero nc]

open Finset Real Kernel RamseyGoldbach.Fourier

variable {W M' : ℕ} [NeZero W] [NeZero M']

/-- A maximal `2r`-separated subset of the `κ`-spectrum. -/
noncomputable def netOfK (X : ℕ) (f : Fin nc → ZMod (W * M') → ℝ) (κ : ℝ) (r : ℕ) :
    Finset (ZMod (W * M')) :=
  Classical.choose (exists_net (specSetK (X := X) f κ) r)

theorem netOf_specK (X : ℕ) (f : Fin nc → ZMod (W * M') → ℝ) (κ : ℝ) (r : ℕ) :
    netOfK X f κ r ⊆ specSetK (X := X) f κ ∧
      (∀ a ∈ netOfK X f κ r, ∀ b ∈ netOfK X f κ r, a ≠ b → 2 * r < absZ (a - b)) ∧
      ∀ α ∈ specSetK (X := X) f κ, ∃ a ∈ netOfK X f κ r, absZ (α - a) ≤ 2 * r :=
  Classical.choose_spec (exists_net (specSetK (X := X) f κ) r)

/-- The separation radius used at level `i`: `r = ⌊κ N/(8πX)⌋`. -/
noncomputable def radK (N X : ℕ) (κ : ℝ) : ℕ := ⌊κ * N / (8 * π * X)⌋₊

/-- The frequency sets. -/
noncomputable def SseqK (X : ℕ) (f : Fin nc → ZMod (W * M') → ℝ) (κs : ℕ → ℝ) :
    ℕ → Finset (ZMod M')
  | 0 => ∅
  | i + 1 => SseqK X f κs i ∪ (netOfK X f (κs i) (radK (W * M') X (κs i))).image proj

theorem Sseq_mono_succK (X : ℕ) (f : Fin nc → ZMod (W * M') → ℝ) (κs : ℕ → ℝ) (i : ℕ) :
    SseqK X f κs i ⊆ SseqK X f κs (i + 1) := subset_union_left

theorem net_subset_SseqK (X : ℕ) (f : Fin nc → ZMod (W * M') → ℝ) (κs : ℕ → ℝ) (i : ℕ) :
    (netOfK X f (κs i) (radK (W * M') X (κs i))).image proj ⊆ SseqK X f κs (i + 1) := subset_union_right

theorem card_Sseq_succ_leK {X : ℕ} (f : Fin nc → ZMod (W * M') → ℝ) (κs : ℕ → ℝ)
    (hsupp : ∀ j x, f j x ≠ 0 → x.val ≤ X) (hsum : ∀ j, ∑ x, |f j x| ≤ 2 * X)
    {C : ℝ} (hR : ∀ j, ∑ ξ, ‖ft (fun x => (f j x : ℂ)) ξ‖ ^ 3 ≤ 3 * C / nc * (W * M' : ℕ) * X ^ 2)
    (hX : 1 ≤ X) (i : ℕ) (hκ : 0 < κs i) (hκ1 : κs i ≤ 1) :
    (SseqK X f κs (i + 1)).card ≤ (SseqK X f κs i).card + ⌊192 * π * C / κs i ^ 4⌋₊ := by
  obtain ⟨hsub, hsep, -⟩ := netOf_specK X f (κs i) (radK (W * M') X (κs i))
  have hcard := net_card_leK f hsupp hsum hR hX hκ hκ1 hsub hsep
  have h1 : (netOfK X f (κs i) (radK (W * M') X (κs i))).card ≤ ⌊192 * π * C / κs i ^ 4⌋₊ :=
    Nat.le_floor hcard
  calc (SseqK X f κs (i + 1)).card
      ≤ (SseqK X f κs i).card + ((netOfK X f (κs i) (radK (W * M') X (κs i))).image proj).card :=
        card_union_le _ _
    _ ≤ (SseqK X f κs i).card + ⌊192 * π * C / κs i ^ 4⌋₊ := by
        have := card_image_le (s := netOfK X f (κs i) (radK (W * M') X (κs i))) (f := proj)
        omega

/-- **Energy pigeonhole.** If `a_i ≤ E_{i+1} - E_i + b_i` with `E ≥ 0`, `E_I ≤ Eb`, `b_i ≤ bb`, then
some `i < I` has `a_i ≤ (Eb + I bb)/I`. -/
theorem exists_smallK (a E b : ℕ → ℝ) {I : ℕ} (hI : 0 < I) {Eb bb : ℝ}
    (hstep : ∀ i < I, a i ≤ E (i + 1) - E i + b i) (hE0 : 0 ≤ E 0) (hEI : E I ≤ Eb)
    (hb : ∀ i < I, b i ≤ bb) :
    ∃ i < I, a i ≤ (Eb + I * bb) / I := by
  by_contra h
  push Not at h
  have hIr : (0 : ℝ) < I := by exact_mod_cast hI
  have hsum : ∑ i ∈ range I, a i ≤ E I - E 0 + ∑ i ∈ range I, b i := by
    have : ∑ i ∈ range I, a i ≤ ∑ i ∈ range I, (E (i + 1) - E i + b i) :=
      sum_le_sum fun i hi => hstep i (mem_range.mp hi)
    rw [sum_add_distrib, sum_range_sub] at this
    exact this
  have hb' : ∑ i ∈ range I, b i ≤ I * bb := by
    calc ∑ i ∈ range I, b i ≤ ∑ i ∈ range I, bb := sum_le_sum fun i hi => hb i (mem_range.mp hi)
      _ = I * bb := by rw [sum_const, card_range, nsmul_eq_mul]
  have ha : I * ((Eb + I * bb) / I) < ∑ i ∈ range I, a i := by
    calc (I : ℝ) * ((Eb + I * bb) / I) = ∑ i ∈ range I, (Eb + I * bb) / I := by
          rw [sum_const, card_range, nsmul_eq_mul]
      _ < ∑ i ∈ range I, a i := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hI.ne')
          fun i hi => h i (mem_range.mp hi)
  rw [mul_div_cancel₀ _ hIr.ne'] at ha
  linarith

end RamseyGoldbach.TR
