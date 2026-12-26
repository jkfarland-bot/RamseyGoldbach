/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import RamseyGoldbach.RestrictionSel

/-!
# The Selberg weights: `|λ_d| ≤ 1`, the quadratic form, and the mean of `β_R`

Green–Tao (2006, Lemma 4.1 and §7) use these facts about the Selberg weights `λ_d` of `RestrictionSel.lean`.
All are proved here, with no hypotheses:

* `abs_selLam_le_one : |λ_d| ≤ 1`. For squarefree `d`, `d/φ(d) = ∑_{l ∣ d} 1/φ(l)`, and the products `l q`
  (`l ∣ d`, `q ≤ R/d` coprime to `d`) are distinct squarefree numbers `≤ R`, so `(d/φ(d)) S_d ≤ G(R)`.
* `selY_eq : y_m = ∑_{m ∣ d ≤ R} λ_d/d = μ(m)/(φ(m) G(R))` for `m ≤ R`, by the substitution `t = d q`
  and `∑_{m ∣ d ∣ t} μ(d) = 0` for squarefree `t ≠ m`.
* `sum_selLam_lcm : ∑_{d₁,d₂ ≤ R} λ_{d₁}λ_{d₂}/[d₁,d₂] = 1/G(R)`, from `gcd = ∑_{k ∣ gcd} φ(k)`.
* `sum_selBeta_le : ∑_{n ≤ N} β_R(n) ≤ N + R³` (Green–Tao's Lemma 4.1, with an explicit error).
-/

namespace RamseyGoldbach

open Finset

/-- The inner sum `S_d = ∑_{q ≤ R/d, (q,d)=1} μ²(q)/φ(q)` of `λ_d`. -/
noncomputable def selS (R d : ℕ) : ℝ :=
  ∑ q ∈ (Icc 1 (R / d)).filter (fun q => Nat.Coprime q d),
    ((ArithmeticFunction.moebius q : ℝ)) ^ 2 / (Nat.totient q : ℝ)

theorem selS_nonneg (R d : ℕ) : 0 ≤ selS R d :=
  sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

theorem selLam_eq (R d : ℕ) :
    selLam R d = (d * (ArithmeticFunction.moebius d : ℝ)) / ((Nat.totient d : ℝ) * selG R) * selS R d := rfl

/-- For squarefree `d`, `∑_{l ∣ d} φ(d)/φ(l) = d`. -/
theorem sum_totient_div_divisors {d : ℕ} (hd : Squarefree d) :
    ∑ l ∈ d.divisors, (Nat.totient d : ℝ) / Nat.totient l = d := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have key : ∀ l ∈ d.divisors, (Nat.totient d : ℝ) / Nat.totient l = Nat.totient (d / l) := by
    intro l hl
    obtain ⟨k, hk⟩ := Nat.dvd_of_mem_divisors hl
    have hl0 : 0 < l := Nat.pos_of_ne_zero fun h => hd0 (by rw [hk, h, zero_mul])
    have hcop : l.Coprime k := Nat.coprime_of_squarefree_mul (hk ▸ hd)
    have hφ : (Nat.totient l : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hl0).ne'
    rw [hk, Nat.mul_div_cancel_left k hl0, Nat.totient_mul hcop, Nat.cast_mul]
    field_simp
  rw [sum_congr rfl key, Nat.sum_div_divisors d (fun k => (Nat.totient k : ℝ)), ← Nat.cast_sum,
    Nat.sum_totient]

/-- `(∑_{l ∣ d} 1/φ(l)) S_d ≤ G(R)`. -/
theorem sum_divisors_mul_selS_le (R : ℕ) {d : ℕ} (hd : Squarefree d) :
    (∑ l ∈ d.divisors, ((Nat.totient l : ℝ))⁻¹) * selS R d ≤ selG R := by
  set Q := (Icc 1 (R / d)).filter (fun q => Nat.Coprime q d) with hQ
  have hd0 : d ≠ 0 := hd.ne_zero
  have hd1 : 0 < d := Nat.pos_of_ne_zero hd0
  rw [selS, ← hQ, sum_mul_sum, ← sum_product']
  have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) ↑(d.divisors ×ˢ Q) := by
    rintro ⟨l, q⟩ h ⟨l', q'⟩ h' heq
    simp only [coe_product, Set.mem_prod, mem_coe, Nat.mem_divisors, hQ, mem_filter] at h h'
    simp only at heq
    have hg : ∀ {a b : ℕ}, a ∣ d → b.Coprime d → Nat.gcd (a * b) d = a := fun ha hb => by
      rw [Nat.Coprime.gcd_mul_right_cancel _ hb, Nat.gcd_eq_left ha]
    have hl : l = l' := by rw [← hg h.1.1 h.2.2, heq, hg h'.1.1 h'.2.2]
    subst hl
    have hl0 : 0 < l := Nat.pos_of_dvd_of_pos h.1.1 hd1
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hl0 heq)
  have hterm : ∀ x ∈ d.divisors ×ˢ Q, ((Nat.totient x.1 : ℝ))⁻¹ *
      (((ArithmeticFunction.moebius x.2 : ℝ)) ^ 2 / (Nat.totient x.2 : ℝ)) =
      (fun m : ℕ => ((ArithmeticFunction.moebius m : ℝ)) ^ 2 / (Nat.totient m : ℝ)) (x.1 * x.2) := by
    rintro ⟨l, q⟩ hx
    simp only [mem_product, Nat.mem_divisors, hQ, mem_filter] at hx
    have hcop : l.Coprime q := (Nat.Coprime.coprime_dvd_right hx.1.1 hx.2.2).symm
    have hlsq : Squarefree l := hd.squarefree_of_dvd hx.1.1
    have hl1 : ((ArithmeticFunction.moebius l : ℝ)) ^ 2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hlsq
    simp only
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop, Nat.totient_mul hcop,
      Int.cast_mul, mul_pow, hl1, one_mul, Nat.cast_mul, inv_mul_eq_div, div_div, mul_comm (Nat.totient q : ℝ)]
  rw [sum_congr rfl hterm]
  rw [← sum_image (f := fun m : ℕ => ((ArithmeticFunction.moebius m : ℝ)) ^ 2 / (Nat.totient m : ℝ))
    (g := fun x : ℕ × ℕ => x.1 * x.2) hinj]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  intro m hm
  simp only [mem_image, mem_product, Nat.mem_divisors, hQ, mem_filter, mem_Icc] at hm
  obtain ⟨⟨l, q⟩, ⟨⟨hld, -⟩, ⟨hq1, hqR⟩, -⟩, rfl⟩ := hm
  have hl0 : 0 < l := Nat.pos_of_dvd_of_pos hld hd1
  refine mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hl0.ne' (by omega)), ?_⟩
  calc l * q ≤ d * (R / d) := Nat.mul_le_mul (Nat.le_of_dvd hd1 hld) hqR
    _ ≤ R := Nat.mul_div_le R d

/-- **The Selberg weights satisfy `|λ_d| ≤ 1`.** -/
theorem abs_selLam_le_one {R : ℕ} (hR : 1 ≤ R) (d : ℕ) : |selLam R d| ≤ 1 := by
  have hG := selG_one_le hR
  by_cases hd : Squarefree d
  · have hd1 : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
    have hφ : (0 : ℝ) < Nat.totient d := by exact_mod_cast Nat.totient_pos.mpr hd1
    have hsum : ∑ l ∈ d.divisors, ((Nat.totient l : ℝ))⁻¹ = d / Nat.totient d := by
      rw [← sum_totient_div_divisors hd, sum_div]
      refine sum_congr rfl fun l _ => ?_
      field_simp
    have h1 := sum_divisors_mul_selS_le R hd
    rw [hsum] at h1
    have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hd]
      simp
    have hS := selS_nonneg R d
    rw [selLam_eq, abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos hφ, abs_of_pos (by linarith : (0 : ℝ) < selG R),
      abs_of_nonneg hS, Nat.abs_cast]
    calc (d : ℝ) * |(ArithmeticFunction.moebius d : ℝ)| / (Nat.totient d * selG R) * selS R d
        ≤ (d : ℝ) * 1 / (Nat.totient d * selG R) * selS R d := by gcongr
      _ = (d / Nat.totient d * selS R d) / selG R := by field_simp
      _ ≤ 1 := by rw [div_le_one (by linarith)]; exact h1
  · rw [selLam_eq, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hd]
    simp

open ArithmeticFunction in
theorem sum_divisors_moebius_eq_zero {s : ℕ} (hs1 : s ≠ 1) :
    ∑ k ∈ s.divisors, (moebius k : ℝ) = 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f s) (coe_moebius_mul_coe_zeta (R := ℝ))
  simp only [coe_mul_zeta_apply, intCoe_apply, one_apply_ne hs1] at h
  exact h

open ArithmeticFunction in
/-- For squarefree `t`, `∑_{m ∣ d ∣ t} μ(d) = 0` unless `t = m`. -/
theorem sum_moebius_multiples {t m : ℕ} (ht : Squarefree t) (hmt : m ∣ t) (hne : t ≠ m) :
    ∑ d ∈ t.divisors.filter (m ∣ ·), (moebius d : ℝ) = 0 := by
  obtain ⟨s, rfl⟩ := hmt
  have hm0 : m ≠ 0 := left_ne_zero_of_mul ht.ne_zero
  have hs1 : s ≠ 1 := by rintro rfl; exact hne (mul_one m)
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
  have hbij : ∑ d ∈ (m * s).divisors.filter (m ∣ ·), (moebius d : ℝ) =
      ∑ k ∈ s.divisors, (moebius (m * k) : ℝ) := by
    refine sum_nbij' (fun d => d / m) (fun k => m * k) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      simp only [mem_filter, Nat.mem_divisors] at hd ⊢
      obtain ⟨⟨hd1, hd2⟩, k, rfl⟩ := hd
      rw [Nat.mul_div_cancel_left k hmpos]
      exact ⟨(Nat.mul_dvd_mul_iff_left hmpos).mp hd1, right_ne_zero_of_mul hd2⟩
    · intro k hk
      simp only [mem_filter, Nat.mem_divisors, mem_coe] at hk ⊢
      exact ⟨⟨Nat.mul_dvd_mul_left m hk.1, Nat.mul_ne_zero hm0 hk.2⟩, dvd_mul_right m k⟩
    · intro d hd
      simp only [mem_filter, mem_coe] at hd
      exact Nat.mul_div_cancel' hd.2
    · intro k _
      exact Nat.mul_div_cancel_left k hmpos
    · intro d hd
      simp only [mem_filter] at hd
      rw [Nat.mul_div_cancel' hd.2]
  rw [hbij]
  have hmul : ∀ k ∈ s.divisors, (moebius (m * k) : ℝ) = moebius m * moebius k := by
    intro k hk
    have hks : m * k ∣ m * s := Nat.mul_dvd_mul_left m (Nat.dvd_of_mem_divisors hk)
    have hcop : m.Coprime k := Nat.coprime_of_squarefree_mul (ht.squarefree_of_dvd hks)
    rw [isMultiplicative_moebius.map_mul_of_coprime hcop, Int.cast_mul]
  rw [sum_congr rfl hmul, ← mul_sum, sum_divisors_moebius_eq_zero hs1, mul_zero]

open ArithmeticFunction in
/-- The inner sum after the substitution `t = d q`. -/
noncomputable def selI (m t : ℕ) : ℝ :=
  ∑ d ∈ (t.divisors.filter (m ∣ ·)).filter (fun d => Nat.Coprime (t / d) d),
    (moebius d : ℝ) * (moebius (t / d) : ℝ) ^ 2 / ((Nat.totient d : ℝ) * Nat.totient (t / d))

open ArithmeticFunction in
theorem selI_eq {m t : ℕ} (ht : 1 ≤ t) :
    selI m t = if t = m then (moebius m : ℝ) / Nat.totient m else 0 := by
  split_ifs with htm
  · subst htm
    have hset : (t.divisors.filter (t ∣ ·)).filter (fun d => Nat.Coprime (t / d) d) = {t} := by
      ext d
      simp only [mem_filter, Nat.mem_divisors, mem_singleton]
      constructor
      · rintro ⟨⟨⟨hdt, -⟩, htd⟩, -⟩; exact Nat.dvd_antisymm hdt htd
      · rintro rfl
        refine ⟨⟨⟨dvd_rfl, by omega⟩, dvd_rfl⟩, ?_⟩
        rw [Nat.div_self (by omega)]; exact Nat.coprime_one_left _
    rw [selI, hset, sum_singleton, Nat.div_self (by omega)]
    simp
  · by_cases hsq : Squarefree t
    · have hcop : ∀ d ∈ t.divisors.filter (m ∣ ·), Nat.Coprime (t / d) d := by
        intro d hd
        have hdt := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
        refine Nat.coprime_of_squarefree_mul ?_
        rwa [Nat.div_mul_cancel hdt]
      rw [selI, filter_true_of_mem hcop]
      have hterm : ∀ d ∈ t.divisors.filter (m ∣ ·),
          (moebius d : ℝ) * (moebius (t / d) : ℝ) ^ 2 / ((Nat.totient d : ℝ) * Nat.totient (t / d)) =
          (moebius d : ℝ) / Nat.totient t := by
        intro d hd
        have hdt := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
        have hsq' : Squarefree (t / d) := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hdt)
        have h1 : ((moebius (t / d) : ℝ)) ^ 2 = 1 := by
          exact_mod_cast moebius_sq_eq_one_of_squarefree hsq'
        have h2 : Nat.totient d * Nat.totient (t / d) = Nat.totient t := by
          rw [← Nat.totient_mul (hcop d hd).symm, Nat.mul_div_cancel' hdt]
        rw [h1, mul_one, ← Nat.cast_mul, h2]
      rw [sum_congr rfl hterm, ← sum_div]
      by_cases hmt : m ∣ t
      · rw [sum_moebius_multiples hsq hmt htm, zero_div]
      · have : t.divisors.filter (m ∣ ·) = ∅ :=
          filter_eq_empty_iff.mpr fun d hd hmd => hmt (hmd.trans (Nat.dvd_of_mem_divisors hd))
        rw [this, sum_empty, zero_div]
    · refine sum_eq_zero fun d hd => ?_
      simp only [mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨⟨hdt, -⟩, -⟩, hcop⟩ := hd
      have hnot : ¬ (Squarefree (t / d) ∧ Squarefree d) := fun h =>
        hsq (by rw [← Nat.div_mul_cancel hdt]; exact Nat.squarefree_mul_iff.mpr ⟨hcop, h.1, h.2⟩)
      rcases not_and_or.mp hnot with h | h
      · rw [moebius_eq_zero_of_not_squarefree h]; simp
      · rw [moebius_eq_zero_of_not_squarefree h]; simp

/-- `y_m = ∑_{d ≤ R, m ∣ d} λ_d / d`. -/
noncomputable def selY (R m : ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 R).filter (m ∣ ·), selLam R d / d

open ArithmeticFunction in
theorem selG_mul_selY {R : ℕ} (hR : 1 ≤ R) (m : ℕ) :
    selG R * selY R m = ∑ t ∈ Icc 1 R, selI m t := by
  have hG := selG_one_le hR
  have h1 : selG R * selY R m = ∑ d ∈ (Icc 1 R).filter (m ∣ ·),
      ∑ q ∈ (Icc 1 (R / d)).filter (fun q => Nat.Coprime q d),
        (moebius d : ℝ) / Nat.totient d * (((moebius q : ℝ)) ^ 2 / Nat.totient q) := by
    rw [selY, mul_sum]
    refine sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (mem_Icc.mp (mem_filter.mp hd).1).1
    have hφ : (0 : ℝ) < Nat.totient d := by exact_mod_cast Nat.totient_pos.mpr hd1
    rw [← mul_sum, show (∑ q ∈ (Icc 1 (R / d)).filter (fun q => Nat.Coprime q d),
      ((moebius q : ℝ)) ^ 2 / Nat.totient q) = selS R d from rfl, selLam_eq]
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    field_simp
  rw [h1, sum_sigma']
  unfold selI
  rw [sum_sigma']
  refine sum_nbij' (fun x => ⟨x.1 * x.2, x.1⟩) (fun x => ⟨x.2, x.1 / x.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d, q⟩ hx
    simp only [mem_sigma, mem_filter, mem_Icc, mem_coe] at hx
    obtain ⟨⟨⟨hd1, hdR⟩, hmd⟩, ⟨hq1, hqR⟩, hcop⟩ := hx
    simp only [mem_coe, mem_sigma, mem_filter, mem_Icc, Nat.mem_divisors]
    have hd0 : 0 < d := by omega
    rw [Nat.mul_div_cancel_left q hd0]
    refine ⟨⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩,
      ⟨⟨dvd_mul_right d q, Nat.mul_ne_zero (by omega) (by omega)⟩, hmd⟩, hcop⟩
    calc d * q ≤ d * (R / d) := Nat.mul_le_mul_left d hqR
      _ ≤ R := Nat.mul_div_le R d
  · rintro ⟨t, d⟩ hx
    simp only [mem_coe, mem_sigma, mem_filter, mem_Icc, Nat.mem_divisors] at hx
    obtain ⟨⟨ht1, htR⟩, ⟨⟨hdt, -⟩, hmd⟩, hcop⟩ := hx
    simp only [mem_coe, mem_sigma, mem_filter, mem_Icc]
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdt (by omega)
    have hdle : d ≤ t := Nat.le_of_dvd (by omega) hdt
    exact ⟨⟨⟨hd0, by omega⟩, hmd⟩, ⟨Nat.div_pos hdle hd0, Nat.div_le_div_right htR⟩, hcop⟩
  · rintro ⟨d, q⟩ hx
    simp only [mem_coe, mem_sigma, mem_filter, mem_Icc] at hx
    have hd0 : 0 < d := by omega
    simp only [Nat.mul_div_cancel_left q hd0]
  · rintro ⟨t, d⟩ hx
    simp only [mem_coe, mem_sigma, mem_filter, mem_Icc, Nat.mem_divisors] at hx
    simp only [Nat.mul_div_cancel' hx.2.1.1.1]
  · rintro ⟨d, q⟩ hx
    simp only [mem_sigma, mem_filter, mem_Icc] at hx
    have hd0 : 0 < d := by omega
    simp only [Nat.mul_div_cancel_left q hd0]
    ring

open ArithmeticFunction in
/-- **`y_m = μ(m)/(φ(m) G(R))`** for `1 ≤ m ≤ R`. -/
theorem selY_eq {R m : ℕ} (hR : 1 ≤ R) (hm : m ∈ Icc 1 R) :
    selY R m = (moebius m : ℝ) / (Nat.totient m * selG R) := by
  have hG := selG_one_le hR
  have h := selG_mul_selY hR m
  rw [sum_congr rfl fun t ht => selI_eq (m := m) (mem_Icc.mp ht).1, sum_ite_eq' , if_pos hm] at h
  have hG0 : selG R ≠ 0 := by linarith
  rw [mul_comm, ← div_div, div_right_comm, ← h]
  field_simp

open ArithmeticFunction in
/-- **The Selberg quadratic form**: `∑_{d₁, d₂ ≤ R} λ_{d₁} λ_{d₂} / [d₁, d₂] = 1/G(R)`. -/
theorem sum_selLam_lcm {R : ℕ} (hR : 1 ≤ R) :
    ∑ a ∈ Icc 1 R, ∑ b ∈ Icc 1 R, selLam R a * selLam R b / (Nat.lcm a b : ℝ) = 1 / selG R := by
  have hG := selG_one_le hR
  have hexp : ∀ a ∈ Icc 1 R, ∀ b ∈ Icc 1 R, selLam R a * selLam R b / (Nat.lcm a b : ℝ) =
      ∑ k ∈ Icc 1 R, (Nat.totient k : ℝ) *
        ((if k ∣ a then selLam R a / a else 0) * (if k ∣ b then selLam R b / b else 0)) := by
    intro a ha b hb
    have ha1 := (mem_Icc.mp ha).1
    have hb1 := (mem_Icc.mp hb).1
    have hgcd : (Nat.gcd a b : ℝ) = ∑ k ∈ Icc 1 R, if k ∣ a ∧ k ∣ b then (Nat.totient k : ℝ) else 0 := by
      rw [← sum_filter]
      have hset : (Icc 1 R).filter (fun k => k ∣ a ∧ k ∣ b) = (Nat.gcd a b).divisors := by
        ext k
        simp only [mem_filter, mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨-, h⟩; exact ⟨h, (Nat.gcd_pos_of_pos_left b (by omega)).ne'⟩
        · rintro ⟨h, -⟩
          have := Nat.le_of_dvd (by omega) h.1
          exact ⟨⟨Nat.pos_of_dvd_of_pos h.1 (by omega), by have := (mem_Icc.mp ha).2; omega⟩, h⟩
      rw [hset, ← Nat.cast_sum, Nat.sum_totient]
    have hl : (Nat.lcm a b : ℝ) = a * b / Nat.gcd a b := by
      have h := Nat.gcd_mul_lcm a b
      have hg : (Nat.gcd a b : ℝ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_left b (by omega)).ne'
      rw [eq_div_iff hg, mul_comm]; exact_mod_cast h
    have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
    have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
    have hg0 : (Nat.gcd a b : ℝ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_left b (by omega)).ne'
    have : selLam R a * selLam R b / (Nat.lcm a b : ℝ) = selLam R a / a * (selLam R b / b) * Nat.gcd a b := by
      rw [hl]; field_simp
    rw [this, hgcd, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    by_cases hka : k ∣ a <;> by_cases hkb : k ∣ b <;> simp [hka, hkb]; ring
  rw [sum_congr rfl fun a ha => sum_congr rfl fun b hb => hexp a ha b hb]
  rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
  have hk : ∀ k ∈ Icc 1 R, (∑ a ∈ Icc 1 R, ∑ b ∈ Icc 1 R, (Nat.totient k : ℝ) *
      ((if k ∣ a then selLam R a / a else 0) * (if k ∣ b then selLam R b / b else 0))) =
      ((moebius k : ℝ)) ^ 2 / Nat.totient k / selG R ^ 2 := by
    intro k hkm
    have hφ : (0 : ℝ) < Nat.totient k := by exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp hkm).1
    have hy := selY_eq hR hkm
    rw [selY, sum_filter] at hy
    have : (∑ a ∈ Icc 1 R, ∑ b ∈ Icc 1 R, (Nat.totient k : ℝ) *
        ((if k ∣ a then selLam R a / a else 0) * (if k ∣ b then selLam R b / b else 0))) =
        Nat.totient k * ((∑ a ∈ Icc 1 R, if k ∣ a then selLam R a / a else 0) *
          (∑ b ∈ Icc 1 R, if k ∣ b then selLam R b / b else 0)) := by
      rw [sum_mul_sum, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
    rw [this, hy]
    have hG0 : selG R ≠ 0 := by linarith
    field_simp
  rw [sum_congr rfl hk, ← sum_div]
  have hG0 : selG R ≠ 0 := by linarith
  rw [show (∑ k ∈ Icc 1 R, ((moebius k : ℝ)) ^ 2 / Nat.totient k) = selG R from rfl]
  field_simp

theorem selG_le (R : ℕ) : selG R ≤ R := by
  unfold selG
  calc (∑ m ∈ Icc 1 R, ((ArithmeticFunction.moebius m : ℝ)) ^ 2 / (Nat.totient m : ℝ))
      ≤ ∑ m ∈ Icc 1 R, (1 : ℝ) := by
        refine sum_le_sum fun m hm => ?_
        have hφ : (1 : ℝ) ≤ Nat.totient m := by
          exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp hm).1
        have hμ : ((ArithmeticFunction.moebius m : ℝ)) ^ 2 ≤ 1 := by
          rw [← sq_abs]
          have : |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := by
            have := ArithmeticFunction.abs_moebius_le_one (n := m)
            exact_mod_cast this
          nlinarith [abs_nonneg (ArithmeticFunction.moebius m : ℝ)]
        rw [div_le_one (by linarith)]; linarith
    _ = R := by simp

/-- **Mean of the Selberg majorant** (Green–Tao, Lemma 4.1): `∑_{n ≤ N} β_R(n) ≤ N + R³`. -/
theorem sum_selBeta_le {R : ℕ} (hR : 1 ≤ R) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, selBeta R n ≤ N + (R : ℝ) ^ 3 := by
  have hG := selG_one_le hR
  have hdiv : ∀ n ∈ Ioc 0 N, ∑ d ∈ n.divisors.filter (· ≤ R), selLam R d =
      ∑ d ∈ Icc 1 R, if d ∣ n then selLam R d else 0 := by
    intro n hn
    have hn0 : n ≠ 0 := by have := (mem_Ioc.mp hn).1; omega
    rw [← sum_filter]
    congr 1
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_Icc]
    constructor
    · rintro ⟨⟨hdn, -⟩, hdR⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn0), hdR⟩, hdn⟩
    · rintro ⟨⟨-, hdR⟩, hdn⟩; exact ⟨⟨hdn, hn0⟩, hdR⟩
  have hsq : ∀ n ∈ Ioc 0 N, selBeta R n = selG R * ∑ a ∈ Icc 1 R, ∑ b ∈ Icc 1 R,
      if Nat.lcm a b ∣ n then selLam R a * selLam R b else 0 := by
    intro n hn
    rw [selBeta, hdiv n hn, sq, sum_mul_sum]
    congr 1
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    by_cases ha : a ∣ n <;> by_cases hb : b ∣ n <;> simp [ha, hb, Nat.lcm_dvd_iff]
  rw [sum_congr rfl hsq, ← mul_sum, sum_comm, sum_congr rfl fun a _ => sum_comm]
  have hcount : ∀ a ∈ Icc 1 R, ∀ b ∈ Icc 1 R, (∑ n ∈ Ioc 0 N,
      if Nat.lcm a b ∣ n then selLam R a * selLam R b else 0) =
      selLam R a * selLam R b * ((N / Nat.lcm a b : ℕ) : ℝ) := by
    intro a _ b _
    rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div, mul_comm]
  rw [sum_congr rfl fun a ha => sum_congr rfl fun b hb => hcount a ha b hb]
  have hpt : ∀ a ∈ Icc 1 R, ∀ b ∈ Icc 1 R, selLam R a * selLam R b * ((N / Nat.lcm a b : ℕ) : ℝ) ≤
      N * (selLam R a * selLam R b / (Nat.lcm a b : ℝ)) + 1 := by
    intro a ha b hb
    have hl0 : 0 < Nat.lcm a b :=
      Nat.lcm_pos (by have := (mem_Icc.mp ha).1; omega) (by have := (mem_Icc.mp hb).1; omega)
    have hlr : (0 : ℝ) < Nat.lcm a b := by exact_mod_cast hl0
    set x := selLam R a * selLam R b with hx
    have hx1 : |x| ≤ 1 := by
      rw [hx, abs_mul]
      have h1 := abs_selLam_le_one hR a
      have h2 := abs_selLam_le_one hR b
      nlinarith [abs_nonneg (selLam R a), abs_nonneg (selLam R b)]
    set q := N / Nat.lcm a b with hq
    have hq1 : (q : ℝ) ≤ N / Nat.lcm a b := Nat.cast_div_le
    have hq2 : (N : ℝ) / Nat.lcm a b < q + 1 := by
      rw [div_lt_iff₀ hlr]
      have := Nat.lt_mul_div_succ N hl0
      have : (N : ℝ) < Nat.lcm a b * (q + 1) := by exact_mod_cast this
      linarith
    have heq : N * (x / Nat.lcm a b) = x * (N / Nat.lcm a b) := by ring
    rw [heq]
    obtain ⟨hxl, hxu⟩ := abs_le.mp hx1
    nlinarith [mul_le_mul_of_nonneg_right hxu (show (0 : ℝ) ≤ N / Nat.lcm a b - q by linarith),
      mul_le_mul_of_nonneg_right (show -x ≤ 1 by linarith) (show (0 : ℝ) ≤ N / Nat.lcm a b - q by linarith)]
  have hsum : ∑ a ∈ Icc 1 R, ∑ b ∈ Icc 1 R, selLam R a * selLam R b * ((N / Nat.lcm a b : ℕ) : ℝ) ≤
      N / selG R + (R : ℝ) ^ 2 := by
    calc ∑ a ∈ Icc 1 R, ∑ b ∈ Icc 1 R, selLam R a * selLam R b * ((N / Nat.lcm a b : ℕ) : ℝ)
        ≤ ∑ a ∈ Icc 1 R, ∑ b ∈ Icc 1 R, (N * (selLam R a * selLam R b / (Nat.lcm a b : ℝ)) + 1) :=
          sum_le_sum fun a ha => sum_le_sum fun b hb => hpt a ha b hb
      _ = N * (1 / selG R) + (R : ℝ) ^ 2 := by
          simp only [sum_add_distrib, ← mul_sum, sum_selLam_lcm hR, sum_const, Nat.card_Icc,
            add_tsub_cancel_right, nsmul_eq_mul, mul_one]
          ring
      _ = N / selG R + (R : ℝ) ^ 2 := by ring
  have hGR := selG_le R
  calc selG R * ∑ a ∈ Icc 1 R, ∑ b ∈ Icc 1 R, selLam R a * selLam R b * ((N / Nat.lcm a b : ℕ) : ℝ)
      ≤ selG R * (N / selG R + (R : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hsum (by linarith)
    _ = N + selG R * (R : ℝ) ^ 2 := by field_simp
    _ ≤ N + (R : ℝ) * (R : ℝ) ^ 2 := by gcongr
    _ = N + (R : ℝ) ^ 3 := by ring

end RamseyGoldbach
