/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.TRPattern

@[expose] public section

/-!
# Lemma TR, Steps 5 and 6: representatives, patterns and the lower bound for `G ⋆ G`

* `pu Q P₀ u`: the integer `≡ u (mod Q)` in `[P₀, P₀ + Q)`.
* `rconv F N = ∑_x F(x) F(N - x)` on `ZMod Nn`.
* `rconv_ge_pattern`: if the points `p_u + Q t` (`u ∈ P`, `t ∈ B`, `|t| ≤ H`) do not wrap around,
  `F ⋆ F (N) ≥ ∑_{u ∈ P} ∑_{t ∈ B} F(p_u + Qt) F(N - p_u - Qt)` for `F ≥ 0`.
* `sum_pu_le`: averaging over `P₀`: `∑_{P₀ < R} ∑_u F(p_u(P₀)) ≤ Q ∑_{p < R + Q} F(p)`.
-/

namespace RamseyGoldbach.TR

open Finset Real

/-- The representative of `u` in `[P₀, P₀ + Q)`. -/
def pu (Q P₀ : ℕ) (u : ZMod Q) : ℕ := P₀ + (u.val + Q - P₀ % Q) % Q

variable {Q : ℕ} [NeZero Q]

theorem pu_ge (P₀ : ℕ) (u : ZMod Q) : P₀ ≤ pu Q P₀ u := Nat.le_add_right _ _

theorem pu_lt (P₀ : ℕ) (u : ZMod Q) : pu Q P₀ u < P₀ + Q := by
  unfold pu; have := Nat.mod_lt (u.val + Q - P₀ % Q) (Nat.pos_of_ne_zero (NeZero.ne Q)); omega

theorem pu_cast (P₀ : ℕ) (u : ZMod Q) : ((pu Q P₀ u : ℕ) : ZMod Q) = u := by
  unfold pu
  have hQ := Nat.pos_of_ne_zero (NeZero.ne Q)
  have h1 := Nat.mod_lt P₀ hQ
  rw [Nat.cast_add, ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self,
    ZMod.natCast_mod, ZMod.natCast_zmod_val]
  ring

theorem pu_inj {P₀ : ℕ} {u v : ZMod Q} (h : pu Q P₀ u = pu Q P₀ v) : u = v := by
  rw [← pu_cast P₀ u, ← pu_cast P₀ v, h]

/-- Real self-convolution on `ZMod Nn`. -/
noncomputable def rconv {Nn : ℕ} [NeZero Nn] (F : ZMod Nn → ℝ) (z : ZMod Nn) : ℝ := ∑ x, F x * F (z - x)

theorem conv_ofReal {Nn : ℕ} [NeZero Nn] (F : ZMod Nn → ℝ) (z : ZMod Nn) :
    Fourier.conv (fun x => (F x : ℂ)) (fun x => (F x : ℂ)) z = (rconv F z : ℂ) := by
  unfold Fourier.conv rconv; push_cast; rfl

variable {Nn : ℕ} [NeZero Nn]

/-- The pattern point `p_u + Q t` in `ZMod Nn`. -/
def ptG (Nn Q P₀ : ℕ) (u : ZMod Q) (t : ℤ) : ZMod Nn := ((pu Q P₀ u : ℤ) + Q * t : ℤ)

theorem ptG_inj {P₀ H : ℕ} (hwrap : Q * (2 * H + 1) ≤ Nn) {u v : ZMod Q} {t t' : ℤ}
    (ht : |t| ≤ H) (ht' : |t'| ≤ H) (h : ptG Nn Q P₀ u t = ptG Nn Q P₀ v t') : u = v ∧ t = t' := by
  unfold ptG at h
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  obtain ⟨m, hm⟩ := h
  have hu1 := pu_ge P₀ u; have hu2 := pu_lt P₀ u
  have hv1 := pu_ge P₀ v; have hv2 := pu_lt P₀ v
  rw [abs_le] at ht ht'
  have hQ : (0 : ℤ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hb : |((pu Q P₀ v : ℤ) + Q * t') - ((pu Q P₀ u : ℤ) + Q * t)| < Nn := by
    have e1 : (Q : ℤ) * t' - Q * t ≤ Q * (2 * H) := by nlinarith
    have e2 : -(Q * (2 * H) : ℤ) ≤ Q * t' - Q * t := by nlinarith
    have : ((Q * (2 * H + 1) : ℕ) : ℤ) ≤ Nn := by exact_mod_cast hwrap
    push_cast at this
    rw [abs_lt]; constructor <;> nlinarith
  have hm0 : m = 0 := by
    by_contra hm0
    have : (Nn : ℤ) ≤ |(Nn : ℤ) * m| := by
      rw [abs_mul, abs_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Nn) : (0 : ℤ) < Nn)]
      exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hm0)
    rw [← hm] at this; linarith
  rw [hm0, mul_zero, sub_eq_zero] at hm
  -- reduce mod `Q`
  have hmod : ((pu Q P₀ v : ℤ) : ZMod Q) = ((pu Q P₀ u : ℤ) : ZMod Q) := by
    have := congrArg (fun z : ℤ => (z : ZMod Q)) hm
    simpa using this
  have huv : u = v := by
    have := hmod; push_cast at this; rw [pu_cast, pu_cast] at this; exact this.symm
  subst huv
  refine ⟨rfl, ?_⟩
  have : (Q : ℤ) * t' = Q * t := by linarith
  exact (mul_left_cancel₀ hQ.ne' this).symm

/-- **Step 6, the convolution lower bound.** -/
theorem rconv_ge_pattern {F : ZMod Nn → ℝ} (hF : ∀ x, 0 ≤ F x) {P₀ H : ℕ}
    (hwrap : Q * (2 * H + 1) ≤ Nn) (P : Finset (ZMod Q)) (B : Finset ℤ) (hB : ∀ t ∈ B, |t| ≤ H)
    (z : ZMod Nn) :
    ∑ u ∈ P, ∑ t ∈ B, F (ptG Nn Q P₀ u t) * F (z - ptG Nn Q P₀ u t) ≤ rconv F z := by
  have hinj : Set.InjOn (fun p : ZMod Q × ℤ => ptG Nn Q P₀ p.1 p.2) ↑(P ×ˢ B) := by
    intro p hp q hq h
    have hp' := mem_product.mp hp; have hq' := mem_product.mp hq
    obtain ⟨h1, h2⟩ := ptG_inj hwrap (hB _ hp'.2) (hB _ hq'.2) h
    exact Prod.ext h1 h2
  rw [← sum_product' (f := fun u t => F (ptG Nn Q P₀ u t) * F (z - ptG Nn Q P₀ u t)),
    ← sum_image (f := fun x : ZMod Nn => F x * F (z - x)) hinj]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => mul_nonneg (hF _) (hF _)

/-- **Step 5, averaging over `P₀`**: each `p` is `p_u(P₀)` for at most `Q` pairs `(P₀, u)`. -/
theorem sum_pu_le (F : ℕ → ℝ) (hF : ∀ p, 0 ≤ F p) (R : ℕ) :
    ∑ P₀ ∈ range R, ∑ u : ZMod Q, F (pu Q P₀ u) ≤ Q * ∑ p ∈ range (R + Q), F p := by
  have h1 : ∀ P₀, ∑ u : ZMod Q, F (pu Q P₀ u) ≤ ∑ i ∈ range Q, F (P₀ + i) := by
    intro P₀
    have hinj : Set.InjOn (fun u : ZMod Q => pu Q P₀ u) ↑(univ : Finset (ZMod Q)) :=
      fun u _ v _ h => pu_inj h
    rw [← sum_image (f := F) hinj]
    have e : ∑ i ∈ range Q, F (P₀ + i) = ∑ p ∈ Ico P₀ (P₀ + Q), F p := by
      rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    rw [e]
    refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => hF p
    obtain ⟨u, -, rfl⟩ := mem_image.mp hp
    exact mem_Ico.mpr ⟨pu_ge P₀ u, pu_lt P₀ u⟩
  calc ∑ P₀ ∈ range R, ∑ u : ZMod Q, F (pu Q P₀ u)
      ≤ ∑ P₀ ∈ range R, ∑ i ∈ range Q, F (P₀ + i) := sum_le_sum fun P₀ _ => h1 P₀
    _ = ∑ i ∈ range Q, ∑ P₀ ∈ range R, F (P₀ + i) := sum_comm
    _ ≤ ∑ i ∈ range Q, ∑ p ∈ range (R + Q), F p := by
        refine sum_le_sum fun i hi => ?_
        have hinj : Set.InjOn (fun P₀ : ℕ => P₀ + i) ↑(range R) := fun a _ b _ h => by
          simp only at h; omega
        rw [← sum_image (f := F) hinj]
        refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => hF p
        obtain ⟨P₀, hP, rfl⟩ := mem_image.mp hp
        have := mem_range.mp hP; have := mem_range.mp hi
        exact mem_range.mpr (by omega)
    _ = Q * ∑ p ∈ range (R + Q), F p := by rw [sum_const, card_range, nsmul_eq_mul]

end RamseyGoldbach.TR
