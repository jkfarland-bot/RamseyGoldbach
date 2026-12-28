/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.SelbergMean

@[expose] public section

/-!
# The Fourier expansion of the Selberg majorant

Green–Tao (2006, Proposition 3.1(iii)–(iv) and Proposition 7.1) expand `β_R` over Ramanujan sums:
`β_R(n) = ∑_{q ≤ R²} w(q) c_q(n)`, with `w(1) = 1` and `w(q) = 0` for non-squarefree `q`.
Here `c_q(n) = ∑_{e ∣ (q, n)} μ(q/e) e` (Ramanujan's evaluation of `∑_{a ∈ (ℤ/q)^*} e(an/q)`; the exponential
form is `ft_unitInd` in `Ramanujan.lean`), and
`w(q) = G(R) ∑_{d₁, d₂ ≤ R, q ∣ [d₁, d₂]} λ_{d₁} λ_{d₂} / [d₁, d₂]`.
The input is `∑_{q ∣ l} c_q(n) = l · 1_{l ∣ n}` (`sum_ramC_divisors`).
-/

namespace RamseyGoldbach

open Finset ArithmeticFunction

/-- Ramanujan's sum in arithmetic form, `c_q(n) = ∑_{e ∣ q, e ∣ n} μ(q/e) e`. -/
noncomputable def ramC (q n : ℕ) : ℝ :=
  ∑ e ∈ q.divisors.filter (· ∣ n), (moebius (q / e) : ℝ) * e

/-- `∑_{q ∣ l} c_q(n) = l · 1_{l ∣ n}`. -/
theorem sum_ramC_divisors {l : ℕ} (hl : l ≠ 0) (n : ℕ) :
    ∑ q ∈ l.divisors, ramC q n = if l ∣ n then (l : ℝ) else 0 := by
  unfold ramC
  rw [sum_sigma']
  have hre : ∑ x ∈ l.divisors.sigma (fun q => q.divisors.filter (· ∣ n)),
      (moebius (x.1 / x.2) : ℝ) * x.2 =
      ∑ e ∈ l.divisors.filter (· ∣ n), ∑ k ∈ (l / e).divisors, (moebius k : ℝ) * e := by
    rw [sum_sigma']
    refine sum_nbij' (fun x => ⟨x.2, x.1 / x.2⟩) (fun x => ⟨x.1 * x.2, x.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨q, e⟩ hx
      simp only [mem_sigma, mem_filter, Nat.mem_divisors] at hx ⊢
      obtain ⟨⟨hql, -⟩, ⟨heq, hq0⟩, hen⟩ := hx
      refine ⟨⟨⟨heq.trans hql, hl⟩, hen⟩, ?_, ?_⟩
      · obtain ⟨k, rfl⟩ := heq
        have he0 : 0 < e := Nat.pos_of_ne_zero (left_ne_zero_of_mul hq0)
        rw [Nat.mul_div_cancel_left k he0]
        obtain ⟨m, hm⟩ := hql
        exact ⟨m, by rw [hm, Nat.mul_assoc, Nat.mul_div_cancel_left _ he0]⟩
      · have he0 : 0 < e := Nat.pos_of_dvd_of_pos heq (Nat.pos_of_ne_zero hq0)
        exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hl) (heq.trans hql)) he0).ne'
    · rintro ⟨e, k⟩ hx
      simp only [mem_sigma, mem_filter, Nat.mem_divisors] at hx ⊢
      obtain ⟨⟨⟨hel, -⟩, hen⟩, hkd, hk0⟩ := hx
      have he0 : 0 < e := Nat.pos_of_dvd_of_pos hel (Nat.pos_of_ne_zero hl)
      refine ⟨⟨?_, hl⟩, ⟨dvd_mul_right e k, ?_⟩, hen⟩
      · obtain ⟨m, hm⟩ := hkd
        exact ⟨m, by rw [Nat.mul_assoc, ← hm, Nat.mul_div_cancel' hel]⟩
      · exact Nat.mul_ne_zero he0.ne' (fun h => by subst h; exact hk0 (Nat.eq_zero_of_zero_dvd hkd))
    · rintro ⟨q, e⟩ hx
      simp only [mem_sigma, mem_filter, Nat.mem_divisors] at hx
      simp only [Nat.mul_div_cancel' hx.2.1.1]
    · rintro ⟨e, k⟩ hx
      simp only [mem_sigma, mem_filter, Nat.mem_divisors] at hx
      have he0 : 0 < e := Nat.pos_of_dvd_of_pos hx.1.1.1 (Nat.pos_of_ne_zero hl)
      simp only [Nat.mul_div_cancel_left k he0]
    · rintro ⟨q, e⟩ hx
      rfl
  rw [hre]
  simp_rw [← sum_mul]
  have hin : ∀ e ∈ l.divisors.filter (· ∣ n), (∑ k ∈ (l / e).divisors, (moebius k : ℝ)) * e =
      if e = l then (l : ℝ) else 0 := by
    intro e he
    have hel := Nat.dvd_of_mem_divisors (mem_filter.mp he).1
    have he0 : 0 < e := Nat.pos_of_dvd_of_pos hel (Nat.pos_of_ne_zero hl)
    split_ifs with h
    · subst h; rw [Nat.div_self he0]; simp
    · have : l / e ≠ 1 := by
        intro h1
        exact h (by have := Nat.div_mul_cancel hel; rw [h1, one_mul] at this; exact this)
      rw [sum_divisors_moebius_eq_zero this, zero_mul]
  rw [sum_congr rfl hin, sum_ite_eq']
  simp only [mem_filter, Nat.mem_divisors, dvd_refl, ne_eq, hl, not_false_eq_true, and_self, true_and]

theorem selBeta_eq_sum {R n : ℕ} (hn : n ≠ 0) : selBeta R n = selG R * ∑ a ∈ Icc 1 R, ∑ b ∈ Icc 1 R,
    if Nat.lcm a b ∣ n then selLam R a * selLam R b else 0 := by
  have hdiv : ∑ d ∈ n.divisors.filter (· ≤ R), selLam R d =
      ∑ d ∈ Icc 1 R, if d ∣ n then selLam R d else 0 := by
    rw [← sum_filter]
    congr 1
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_Icc]
    constructor
    · rintro ⟨⟨hdn, -⟩, hdR⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn), hdR⟩, hdn⟩
    · rintro ⟨⟨-, hdR⟩, hdn⟩; exact ⟨⟨hdn, hn⟩, hdR⟩
  rw [selBeta, hdiv, sq, sum_mul_sum]
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases ha : a ∣ n <;> by_cases hb : b ∣ n <;> simp [ha, hb, Nat.lcm_dvd_iff]

/-- The Fourier coefficients `w(q) = G(R) ∑_{d₁, d₂ ≤ R, q ∣ [d₁, d₂]} λ_{d₁} λ_{d₂} / [d₁, d₂]`. -/
noncomputable def selW (R q : ℕ) : ℝ :=
  selG R * ∑ a ∈ Icc 1 R, ∑ b ∈ Icc 1 R,
    if q ∣ Nat.lcm a b then selLam R a * selLam R b / (Nat.lcm a b : ℝ) else 0

/-- **Fourier expansion** (Green–Tao, Proposition 3.1(iii)): `β_R(n) = ∑_{q ≤ R²} w(q) c_q(n)` for `n ≥ 1`. -/
theorem selBeta_expand (R : ℕ) {n : ℕ} (hn : n ≠ 0) :
    selBeta R n = ∑ q ∈ Icc 1 (R ^ 2), selW R q * ramC q n := by
  have hpt : ∀ a ∈ Icc 1 R, ∀ b ∈ Icc 1 R, (if Nat.lcm a b ∣ n then selLam R a * selLam R b else 0) =
      ∑ q ∈ Icc 1 (R ^ 2), (if q ∣ Nat.lcm a b then selLam R a * selLam R b / (Nat.lcm a b : ℝ) else 0) *
        ramC q n := by
    intro a ha b hb
    have ha1 := (mem_Icc.mp ha); have hb1 := (mem_Icc.mp hb)
    have hl0 : Nat.lcm a b ≠ 0 := (Nat.lcm_pos (by omega) (by omega)).ne'
    have hlR : Nat.lcm a b ≤ R ^ 2 := by
      calc Nat.lcm a b ≤ a * b := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) (Nat.lcm_dvd_mul a b)
        _ ≤ R * R := Nat.mul_le_mul ha1.2 hb1.2
        _ = R ^ 2 := (sq R).symm
    have hlr : (Nat.lcm a b : ℝ) ≠ 0 := by exact_mod_cast hl0
    simp_rw [ite_mul, zero_mul]
    rw [← sum_filter, ← mul_sum]
    have hset : (Icc 1 (R ^ 2)).filter (· ∣ Nat.lcm a b) = (Nat.lcm a b).divisors := by
      ext q
      simp only [mem_filter, mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨-, h⟩; exact ⟨h, hl0⟩
      · rintro ⟨h, -⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero hl0), (Nat.le_of_dvd (Nat.pos_of_ne_zero hl0) h).trans hlR⟩, h⟩
    rw [hset, sum_ramC_divisors hl0]
    split_ifs
    · field_simp
    · simp
  rw [selBeta_eq_sum hn, sum_congr rfl fun a ha => sum_congr rfl fun b hb => hpt a ha b hb]
  unfold selW
  rw [sum_congr rfl fun a _ => sum_comm, sum_comm, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_assoc, sum_mul]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul]

theorem selW_one {R : ℕ} (hR : 1 ≤ R) : selW R 1 = 1 := by
  have hG := selG_one_le hR
  unfold selW
  simp only [one_dvd, ite_true]
  rw [sum_selLam_lcm hR]
  field_simp

theorem squarefree_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) : Squarefree (Nat.lcm a b) := by
  have ha0 := ha.ne_zero; have hb0 := hb.ne_zero
  rw [Nat.squarefree_iff_factorization_le_one (Nat.lcm_ne_zero ha0 hb0), Nat.factorization_lcm ha0 hb0]
  intro p
  rw [Finsupp.sup_apply]
  exact max_le ((Nat.squarefree_iff_factorization_le_one ha0).mp ha p)
    ((Nat.squarefree_iff_factorization_le_one hb0).mp hb p)

theorem selLam_eq_zero_of_not_squarefree (R : ℕ) {d : ℕ} (hd : ¬ Squarefree d) : selLam R d = 0 := by
  rw [selLam_eq, moebius_eq_zero_of_not_squarefree hd]; simp

/-- **Fourier vanishing** (Green–Tao, Proposition 3.1(iv)): `w(q) = 0` for non-squarefree `q`. -/
theorem selW_eq_zero_of_not_squarefree (R : ℕ) {q : ℕ} (hq : ¬ Squarefree q) : selW R q = 0 := by
  unfold selW
  rw [sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_, mul_zero]
  split_ifs with h
  · by_cases ha : Squarefree a
    · by_cases hb : Squarefree b
      · exact absurd ((squarefree_lcm ha hb).squarefree_of_dvd h) hq
      · rw [selLam_eq_zero_of_not_squarefree R hb]; simp
    · rw [selLam_eq_zero_of_not_squarefree R ha]; simp
  · rfl

/-- `w(q) = 0` for `q > R²`, so the expansion is over `q ≤ R²`. -/
theorem selW_eq_zero_of_lt (R : ℕ) {q : ℕ} (hq : R ^ 2 < q) : selW R q = 0 := by
  unfold selW
  rw [sum_eq_zero fun a ha => sum_eq_zero fun b hb => ?_, mul_zero]
  have ha1 := mem_Icc.mp ha; have hb1 := mem_Icc.mp hb
  rw [ite_eq_right]
  intro h
  have hl0 : 0 < Nat.lcm a b := Nat.lcm_pos (by omega) (by omega)
  have : q ≤ a * b := (Nat.le_of_dvd hl0 h).trans
    (Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) (Nat.lcm_dvd_mul a b))
  nlinarith [Nat.mul_le_mul ha1.2 hb1.2]

end RamseyGoldbach
