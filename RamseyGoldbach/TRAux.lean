/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.TRFixedB

@[expose] public section

/-!
# Lemma TR: arithmetic of `Q = W k₀`

* `totient_mul_of_primeFactors_sub`: if every prime of `k` divides `W`, `φ(W k) = k φ(W)`; hence
  `ϖ(W) φ(Q) = Q`.
* `rQ_eq_unitPairs`, `rQ_mul_varpi_sq_ge`: for even `c`, `r_Q(c) ϖ² ≥ Q/2`.
-/

namespace RamseyGoldbach.TR

open Finset

theorem totient_mul_of_primeFactors_sub {W k : ℕ} (hW : W ≠ 0) (hk : k ≠ 0)
    (h : ∀ q, q.Prime → q ∣ k → q ∣ W) : Nat.totient (W * k) = k * Nat.totient W := by
  have hpf : (W * k).primeFactors = W.primeFactors := by
    rw [Nat.primeFactors_mul hW hk]
    refine union_eq_left.mpr fun q hq => ?_
    have hq' := Nat.mem_primeFactors.mp hq
    exact Nat.mem_primeFactors.mpr ⟨hq'.1, h q hq'.1 hq'.2.1, hW⟩
  have h1 := Nat.totient_mul_prod_primeFactors (W * k)
  have h2 := Nat.totient_mul_prod_primeFactors W
  rw [hpf] at h1
  have hP : 0 < ∏ p ∈ W.primeFactors, p :=
    prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  apply Nat.eq_of_mul_eq_mul_right hP
  rw [h1, mul_assoc, mul_comm k, mul_assoc, h2]; ring

theorem varpi_mul_totient {W k : ℕ} (hW : W ≠ 0) (hk : k ≠ 0)
    (h : ∀ q, q.Prime → q ∣ k → q ∣ W) : varpi W * Nat.totient (W * k) = (W * k : ℕ) := by
  rw [totient_mul_of_primeFactors_sub hW hk h]
  unfold varpi
  have : (Nat.totient W : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hW)).ne'
  push_cast; field_simp

open Classical in
theorem rQ_eq_unitPairs {Q : ℕ} [NeZero Q] (c : ZMod Q) : rQ c = unitPairs (ZMod Q) c := by
  unfold rQ unitPairs
  refine card_nbij' (fun p => p.1) (fun u => (u, c - u)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [coe_filter, mem_product, Box.mem_unitsF, Set.mem_ofPred_eq, mem_univ, true_and] at hp ⊢
    have : c - p.1 = p.2 := by rw [← hp.2]; ring
    rw [this]; exact hp.1
  · intro u hu
    simp only [coe_filter, mem_product, Box.mem_unitsF, Set.mem_ofPred_eq, mem_univ, true_and] at hu ⊢
    exact ⟨hu, by ring⟩
  · intro p hp
    simp only [coe_filter, mem_product, Box.mem_unitsF, Set.mem_ofPred_eq] at hp
    have : c - p.1 = p.2 := by rw [← hp.2]; ring
    exact Prod.ext rfl this
  · intro u _; rfl

theorem rQ_mul_varpi_sq_ge {W k : ℕ} [NeZero (W * k)] (hW : W ≠ 0) (hk : k ≠ 0)
    (h : ∀ q, q.Prime → q ∣ k → q ∣ W) (y : ZMod (W * k)) :
    ((W * k : ℕ) : ℝ) / 2 ≤ (rQ (2 * y) : ℝ) * varpi W ^ 2 := by
  have h1 := unitPairs_even_ge y
  rw [← rQ_eq_unitPairs] at h1
  have h2 := varpi_mul_totient hW hk h
  have hQ : (0 : ℝ) < ((W * k : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  -- `Q/2 = (ϖ φ)²/(2Q) ≤ ϖ² r_Q`
  have e : ((W * k : ℕ) : ℝ) / 2 = varpi W ^ 2 * ((Nat.totient (W * k) : ℝ) ^ 2 / 2) / (W * k : ℕ) := by
    rw [show varpi W ^ 2 * ((Nat.totient (W * k) : ℝ) ^ 2 / 2) =
      (varpi W * Nat.totient (W * k)) ^ 2 / 2 by ring, h2]
    field_simp
  rw [e, div_le_iff₀ hQ]
  have hv : 0 ≤ varpi W ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h1 hv]

end RamseyGoldbach.TR
