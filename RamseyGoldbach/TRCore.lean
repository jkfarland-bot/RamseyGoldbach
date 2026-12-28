/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.TRFixedX
public import RamseyGoldbach.TRParExists

@[expose] public section

/-!
# Lemma TR: the prime-free core in the form used at a fixed scale

`hcore_of_prop36`: Proposition 3.6 (`prop36`) applied to `Q = W_L k₀`, after splitting `Q` into
its `L₁`-smooth part `W' = W_{L₁} s` and its rough part `Q₂ = R r`.
-/

namespace RamseyGoldbach.TR

open Finset

theorem four_dvd_WL (L : ℕ) : 4 ∣ WL L := dvd_mul_right 4 _

theorem WL_pos (L : ℕ) : 0 < WL L := by
  unfold WL
  exact Nat.mul_pos (by norm_num) (prod_pos fun l hl => (mem_filter.mp hl).2.pos)

theorem prime_dvd_WL {L p : ℕ} (hL : 2 ≤ L) (hp : p.Prime) (h : p ∣ WL L) : p ≤ L := by
  unfold WL at h
  rcases (Nat.Prime.dvd_mul hp).mp h with h4 | hP
  · have : p ∣ 2 ^ 2 := by norm_num; exact h4
    have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow this)
    omega
  · obtain ⟨l, hl, hpl⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hP
    obtain ⟨hl1, hl2⟩ := mem_filter.mp hl
    have := (Nat.prime_dvd_prime_iff_eq hp hl2).mp hpl
    have := (mem_Icc.mp hl1).2
    omega

theorem WL_split {L₀ L : ℕ} (h3 : 2 ≤ L₀) (hL : L₀ ≤ L) :
    WL L = WL L₀ * ∏ l ∈ (Ioc L₀ L).filter Nat.Prime, l := by
  unfold WL
  have hU : (Icc 3 L).filter Nat.Prime = (Icc 3 L₀).filter Nat.Prime ∪ (Ioc L₀ L).filter Nat.Prime := by
    ext l; simp only [mem_filter, mem_union, mem_Icc, mem_Ioc]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      rcases le_or_gt l L₀ with h | h
      · exact Or.inl ⟨⟨h1, h⟩, hp⟩
      · exact Or.inr ⟨⟨h, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, by omega⟩, hp⟩
      · exact ⟨⟨by omega, h2⟩, hp⟩
  have hD : Disjoint ((Icc 3 L₀).filter Nat.Prime) ((Ioc L₀ L).filter Nat.Prime) := by
    rw [disjoint_left]
    intro l h1 h2
    have := (mem_Icc.mp (mem_filter.mp h1).1).2
    have := (mem_Ioc.mp (mem_filter.mp h2).1).1
    omega
  rw [hU, prod_union hD]; ring

theorem prime_dvd_rough {L₀ L p : ℕ} (hp : p.Prime) (h : p ∣ ∏ l ∈ (Ioc L₀ L).filter Nat.Prime, l) :
    L₀ < p := by
  obtain ⟨l, hl, hpl⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
  obtain ⟨hl1, hl2⟩ := mem_filter.mp hl
  have := (Nat.prime_dvd_prime_iff_eq hp hl2).mp hpl
  have := (mem_Ioc.mp hl1).1
  omega

/-- The smooth/rough split of a positive integer. -/
theorem smooth_rough (n L₀ : ℕ) (hn : n ≠ 0) :
    ∃ s r : ℕ, n = s * r ∧ (∀ q, q.Prime → q ∣ s → q ≤ L₀) ∧ (∀ q, q.Prime → q ∣ r → L₀ < q) := by
  classical
  refine ⟨∏ p ∈ n.primeFactors.filter (· ≤ L₀), p ^ n.factorization p,
    ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ L₀), p ^ n.factorization p, ?_, ?_, ?_⟩
  · rw [prod_filter_mul_prod_filter_not]
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rfl
  · intro q hq hqs
    obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hqs
    obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
    have := (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors hp1)).mp
      (hq.dvd_of_dvd_pow hqp)
    omega
  · intro q hq hqs
    obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hqs
    obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
    have := (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors hp1)).mp
      (hq.dvd_of_dvd_pow hqp)
    omega

theorem L1_ge : 2 ≤ L1 := by norm_num [L1]

/-- **The prime-free core at `Q = W_L k₀`.** -/
theorem hcore_of_prop36 {L : ℕ} (hL : L1 ≤ L) (K : ℕ) :
    ∀ k₀ : ℕ, 1 ≤ k₀ → k₀ ≤ K → ∀ _ : NeZero (WL L * k₀),
      ∀ (Γ : Finset (ZMod (WL L * k₀))) (g : ZMod (WL L * k₀) → Fin 3), (∀ u ∈ Γ, IsUnit u) →
      (1 - eps0) * (Nat.totient (WL L * k₀) : ℝ) ≤ Γ.card →
      (1 / 3 + gammaR) * ((evenClasses (WL L * k₀)).card : ℝ) ≤
        (#{c ∈ evenClasses (WL L * k₀) | tauD (WL L1 * K) * rQ c ≤ monoCount Γ g c} : ℕ) := by
  intro k₀ hk1 hkK _ Γ g hΓ hcard
  obtain ⟨s, r, hsr, hs, hr⟩ := smooth_rough k₀ L1 (by omega)
  set R := ∏ l ∈ (Ioc L1 L).filter Nat.Prime, l
  have hsplit := WL_split L1_ge hL
  have hs0 : s ≠ 0 := by rintro rfl; simp at hsr; omega
  have hr0 : r ≠ 0 := by rintro rfl; simp at hsr; omega
  have hR0 : R ≠ 0 := (prod_pos fun l hl => (mem_filter.mp hl).2.pos).ne'
  have hW0 := (WL_pos L1).ne'
  have hQ : WL L1 * s * (R * r) = WL L * k₀ := by rw [hsplit, hsr]; ring
  have hsmooth : ∀ q, q.Prime → q ∣ WL L1 * s → q ≤ L1 := by
    intro q hq h
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · exact prime_dvd_WL L1_ge hq h
    · exact hs q hq h
  have hrough : ∀ q, q.Prime → q ∣ R * r → L1 < q := by
    intro q hq h
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · exact prime_dvd_rough hq h
    · exact hr q hq h
  have hcop : Nat.Coprime (WL L1 * s) (R * r) := by
    refine Nat.coprime_of_dvd fun q hq h1 h2 => ?_
    have := hsmooth q hq h1; have := hrough q hq h2; omega
  have hsk : s ≤ k₀ := Nat.le_of_dvd (by omega) ⟨r, hsr⟩
  refine prop36 (WL L * k₀) (WL L1 * s) (R * r) (WL L1 * K) inferInstance hQ hcop
    (dvd_mul_of_dvd_left (four_dvd_WL L1) s) (Nat.mul_le_mul_left _ (hsk.trans hkK))
    (fun p hp => hsmooth p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
    (fun p hp => hrough p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
    Γ g hΓ hcard

end RamseyGoldbach.TR
