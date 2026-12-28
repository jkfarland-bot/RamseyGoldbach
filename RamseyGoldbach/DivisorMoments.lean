/-
Moments of the restricted divisor function `d_X(t) = #{q ≤ X : q ∣ t}` (step (iv) of the route to `GTSmallQ`):
`∑_{0<t≤N} d_X(t)^m ≤ N ∑_{q_1,…,q_m ≤ X} 1/lcm(q_i) ≤ N ∑_{l ≤ X^m} τ(l)^m / l`.
-/
module

public import RamseyGoldbach.DivisorBound
public import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section

namespace RamseyGoldbach

open Finset Real

/-- `d_X(t)`. -/
def dX (X t : ℕ) : ℕ := ((Icc 1 X).filter (· ∣ t)).card

theorem sum_dX_pow_le (X N m : ℕ) :
    ∑ t ∈ Ioc 0 N, ((dX X t : ℕ) : ℝ) ^ m ≤
      N * ∑ f ∈ Fintype.piFinset (fun _ : Fin m => Icc 1 X), (1 : ℝ) / ((univ.lcm f : ℕ) : ℝ) := by
  classical
  have hpow : ∀ t, ((dX X t : ℕ) : ℝ) ^ m = ∑ f ∈ Fintype.piFinset (fun _ : Fin m => Icc 1 X),
      (if univ.lcm f ∣ t then (1 : ℝ) else 0) := by
    intro t
    rw [sum_boole]
    have : (Fintype.piFinset (fun _ : Fin m => Icc 1 X)).filter (fun f => univ.lcm f ∣ t) =
        Fintype.piFinset (fun _ : Fin m => (Icc 1 X).filter (· ∣ t)) := by
      ext f
      simp only [mem_filter, Fintype.mem_piFinset, Finset.lcm_dvd_iff, mem_univ, true_implies]
      constructor
      · rintro ⟨h1, h2⟩ i; exact ⟨h1 i, h2 i⟩
      · intro h; exact ⟨fun i => (h i).1, fun i => (h i).2⟩
    rw [this, Fintype.card_piFinset_const, dX]; push_cast; rfl
  simp_rw [hpow]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun f _ => ?_
  rw [sum_boole]
  have hc : ((Ioc 0 N).filter (fun t => univ.lcm f ∣ t)).card = N / univ.lcm f :=
    Nat.Ioc_filter_dvd_card_eq_div N _
  rw [hc]
  calc ((N / univ.lcm f : ℕ) : ℝ) ≤ (N : ℝ) / (univ.lcm f : ℕ) := Nat.cast_div_le
    _ = N * (1 / ((univ.lcm f : ℕ) : ℝ)) := by ring

theorem sum_inv_lcm_le (X m : ℕ) :
    ∑ f ∈ Fintype.piFinset (fun _ : Fin m => Icc 1 X), (1 : ℝ) / ((univ.lcm f : ℕ) : ℝ) ≤
      ∑ l ∈ Icc 1 (X ^ m), ((l.divisors.card : ℝ)) ^ m / l := by
  classical
  have hmaps : ∀ f ∈ Fintype.piFinset (fun _ : Fin m => Icc 1 X), univ.lcm f ∈ Icc 1 (X ^ m) := by
    intro f hf
    rw [Fintype.mem_piFinset] at hf
    have hpos : ∀ i, 0 < f i := fun i => (mem_Icc.mp (hf i)).1
    have hdvd : univ.lcm f ∣ ∏ i, f i := Finset.lcm_dvd_prod _ _
    have hprod_pos : 0 < ∏ i, f i := prod_pos fun i _ => hpos i
    have hprod_le : ∏ i, f i ≤ X ^ m := by
      calc ∏ i, f i ≤ ∏ _i : Fin m, X := prod_le_prod fun i _ => (mem_Icc.mp (hf i)).2
        _ = X ^ m := by rw [prod_const, card_univ, Fintype.card_fin]
    have hl0 : univ.lcm f ≠ 0 := by
      intro h0; rw [h0] at hdvd; exact hprod_pos.ne' (Nat.eq_zero_of_zero_dvd hdvd)
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero hl0, (Nat.le_of_dvd hprod_pos hdvd).trans hprod_le⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_le_sum fun l hl => ?_
  have hl1 := (mem_Icc.mp hl).1
  rw [sum_congr rfl fun f hf => by rw [(mem_filter.mp hf).2], sum_const, nsmul_eq_mul,
    div_eq_mul_one_div ((l.divisors.card : ℝ) ^ m)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hsub : (Fintype.piFinset (fun _ : Fin m => Icc 1 X)).filter (fun f => univ.lcm f = l) ⊆
      Fintype.piFinset (fun _ : Fin m => l.divisors) := by
    intro f hf
    obtain ⟨-, hfl⟩ := mem_filter.mp hf
    rw [Fintype.mem_piFinset]
    intro i
    rw [Nat.mem_divisors]
    refine ⟨?_, by omega⟩
    rw [← hfl]
    exact Finset.dvd_lcm (mem_univ i)
  have := card_le_card hsub
  rw [Fintype.card_piFinset_const] at this
  exact_mod_cast this

theorem sum_inv_Icc_le (Y : ℕ) : ∑ l ∈ Icc 1 Y, (1 : ℝ) / l ≤ 1 + Real.log Y := by
  have h := harmonic_le_one_add_log Y
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa [one_div] using h

/-- **Moments of `d_X`**: for every `m` and `η > 0`, `∑_{0<t≤N} d_X(t)^m ≤ C N X^η` for all `X ≥ 1`, `N`. -/
theorem dX_moment_le (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ X N : ℕ, 1 ≤ X → ∑ t ∈ Ioc 0 N, ((dX X t : ℕ) : ℝ) ^ m ≤ C * N * (X : ℝ) ^ η := by
  set δ : ℝ := η / (2 * ((m : ℝ) + 1) ^ 2) with hδ
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hδ0 : 0 < δ := by positivity
  obtain ⟨Cτ, hCτ0, hCτ⟩ := card_divisors_le_rpow hδ0
  refine ⟨Cτ ^ m * (1 + 1 / δ), by positivity, fun X N hX => ?_⟩
  have hX0 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  set Y := X ^ m with hY
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by rw [hY]; push_cast; exact one_le_pow₀ hX0
  have hYX : (Y : ℝ) = (X : ℝ) ^ (m : ℝ) := by rw [hY]; push_cast; rw [Real.rpow_natCast]
  -- `τ(l)^m ≤ Cτ^m Y^{mδ}` on `[1, Y]`
  have hτY : ∀ l ∈ Icc 1 Y, ((l.divisors.card : ℝ)) ^ m ≤ Cτ ^ m * ((Y : ℝ) ^ δ) ^ m := by
    intro l hl
    rw [← mul_pow]
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    refine (hCτ l).trans (mul_le_mul_of_nonneg_left ?_ hCτ0.le)
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (mem_Icc.mp hl).2) hδ0.le
  have hsumY : ∑ l ∈ Icc 1 Y, ((l.divisors.card : ℝ)) ^ m / l ≤
      Cτ ^ m * ((Y : ℝ) ^ δ) ^ m * (1 + Real.log Y) := by
    calc ∑ l ∈ Icc 1 Y, ((l.divisors.card : ℝ)) ^ m / l
        ≤ ∑ l ∈ Icc 1 Y, Cτ ^ m * ((Y : ℝ) ^ δ) ^ m * (1 / l) := by
          refine sum_le_sum fun l hl => ?_
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_right (hτY l hl) (by positivity)
      _ = Cτ ^ m * ((Y : ℝ) ^ δ) ^ m * ∑ l ∈ Icc 1 Y, (1 : ℝ) / l := by rw [mul_sum]
      _ ≤ Cτ ^ m * ((Y : ℝ) ^ δ) ^ m * (1 + Real.log Y) := by
          gcongr; exact sum_inv_Icc_le Y
  -- `log Y ≤ Y^δ / δ`, and collect powers of `X`
  have hlog : Real.log Y ≤ (Y : ℝ) ^ δ / δ := Real.log_le_rpow_div (by positivity) hδ0
  have hYδ1 : 1 ≤ (Y : ℝ) ^ δ := Real.one_le_rpow hY1 hδ0.le
  have hpowX : ((Y : ℝ) ^ δ) ^ m * (Y : ℝ) ^ δ ≤ (X : ℝ) ^ η := by
    rw [← pow_succ, hYX, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    apply Real.rpow_le_rpow_of_exponent_le hX0
    rw [hδ]; push_cast
    have : (m : ℝ) * ((m : ℝ) + 1) ≤ 2 * ((m : ℝ) + 1) ^ 2 := by nlinarith
    calc (m : ℝ) * (η / (2 * ((m : ℝ) + 1) ^ 2)) * ((m : ℝ) + 1)
        = η * ((m : ℝ) * ((m : ℝ) + 1) / (2 * ((m : ℝ) + 1) ^ 2)) := by ring
      _ ≤ η * 1 := by
          gcongr
          rw [div_le_one (by positivity)]; exact this
      _ = η := mul_one η
  have hfinal : Cτ ^ m * ((Y : ℝ) ^ δ) ^ m * (1 + Real.log Y) ≤ Cτ ^ m * (1 + 1 / δ) * (X : ℝ) ^ η := by
    have h1 : 1 + Real.log Y ≤ (1 + 1 / δ) * (Y : ℝ) ^ δ := by
      have : (Y : ℝ) ^ δ / δ = (1 / δ) * (Y : ℝ) ^ δ := by ring
      nlinarith
    calc Cτ ^ m * ((Y : ℝ) ^ δ) ^ m * (1 + Real.log Y)
        ≤ Cτ ^ m * ((Y : ℝ) ^ δ) ^ m * ((1 + 1 / δ) * (Y : ℝ) ^ δ) := by gcongr
      _ = Cτ ^ m * (1 + 1 / δ) * (((Y : ℝ) ^ δ) ^ m * (Y : ℝ) ^ δ) := by ring
      _ ≤ Cτ ^ m * (1 + 1 / δ) * (X : ℝ) ^ η := by gcongr
  calc ∑ t ∈ Ioc 0 N, ((dX X t : ℕ) : ℝ) ^ m
      ≤ N * ∑ f ∈ Fintype.piFinset (fun _ : Fin m => Icc 1 X), (1 : ℝ) / ((univ.lcm f : ℕ) : ℝ) :=
        sum_dX_pow_le X N m
    _ ≤ N * (Cτ ^ m * (1 + 1 / δ) * (X : ℝ) ^ η) := by
        gcongr
        exact (sum_inv_lcm_le X m).trans (hsumY.trans hfinal)
    _ = Cτ ^ m * (1 + 1 / δ) * N * (X : ℝ) ^ η := by ring

/-- `δ k^{δ−1} ≤ k^δ − (k − 1)^δ` for `k ≥ 1`, `0 < δ ≤ 1` (Bernoulli). -/
theorem rpow_step {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    δ * (k : ℝ) ^ (δ - 1) ≤ (k : ℝ) ^ δ - ((k : ℝ) - 1) ^ δ := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hb := rpow_one_add_le_one_add_mul_self (s := -(1 / (k : ℝ))) (p := δ)
    (by rw [neg_le_neg_iff, div_le_one hk0]; exact_mod_cast hk) hδ0.le hδ1
  have e1 : ((k : ℝ) - 1) = (k : ℝ) * (1 + -(1 / (k : ℝ))) := by field_simp; ring
  have e2 : (k : ℝ) ^ (δ - 1) = (k : ℝ) ^ δ / k := Real.rpow_sub_one hk0.ne' δ
  rw [e1, Real.mul_rpow hk0.le (by
    have : (1 : ℝ) / k ≤ 1 := by rw [div_le_one hk0]; exact_mod_cast hk
    linarith), e2]
  have hkδ : 0 ≤ (k : ℝ) ^ δ := Real.rpow_nonneg hk0.le δ
  have := mul_le_mul_of_nonneg_left hb hkδ
  have e3 : (k : ℝ) ^ δ * (1 + δ * -(1 / (k : ℝ))) = (k : ℝ) ^ δ - δ * ((k : ℝ) ^ δ / k) := by ring
  linarith

/-- `∑_{k ≤ K} k^{δ−1} ≤ K^δ / δ` for `0 < δ ≤ 1`. -/
theorem sum_rpow_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (K : ℕ) :
    ∑ k ∈ Icc 1 K, (k : ℝ) ^ (δ - 1) ≤ (K : ℝ) ^ δ / δ := by
  induction K with
  | zero => simp [Real.zero_rpow hδ0.ne']
  | succ K ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hs := rpow_step hδ0 hδ1 (k := K + 1) (by omega)
    push_cast at hs ⊢
    rw [add_sub_cancel_right] at hs
    rw [le_div_iff₀ hδ0] at ih ⊢
    rw [add_mul]
    nlinarith

/-- **Step (ii)**: `∑_{q ≤ X} q^{δ−1} gcd(q, t) ≤ δ⁻¹ X^δ d_X(t)`. -/
theorem sum_gcd_rpow_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (X t : ℕ) :
    ∑ q ∈ Icc 1 X, (q : ℝ) ^ (δ - 1) * Nat.gcd q t ≤ (X : ℝ) ^ δ / δ * dX X t := by
  classical
  -- `gcd(q, t)` is one of the common divisors `e ≤ X`
  have h1 : ∀ q ∈ Icc 1 X, (q : ℝ) ^ (δ - 1) * Nat.gcd q t ≤
      ∑ e ∈ (Icc 1 X).filter (· ∣ t), (if e ∣ q then (e : ℝ) * (q : ℝ) ^ (δ - 1) else 0) := by
    intro q hq
    have hq1 := mem_Icc.mp hq
    have hg1 : 1 ≤ Nat.gcd q t := Nat.gcd_pos_of_pos_left t (by omega)
    have hgmem : Nat.gcd q t ∈ (Icc 1 X).filter (· ∣ t) :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hg1, (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left q t)).trans hq1.2⟩,
        Nat.gcd_dvd_right q t⟩
    have := single_le_sum (f := fun e => if e ∣ q then (e : ℝ) * (q : ℝ) ^ (δ - 1) else 0)
      (fun e _ => by split_ifs <;> positivity) hgmem
    simp only [Nat.gcd_dvd_left, ite_true] at this
    linarith
  calc ∑ q ∈ Icc 1 X, (q : ℝ) ^ (δ - 1) * Nat.gcd q t
      ≤ ∑ q ∈ Icc 1 X, ∑ e ∈ (Icc 1 X).filter (· ∣ t), (if e ∣ q then (e : ℝ) * (q : ℝ) ^ (δ - 1) else 0) :=
        sum_le_sum h1
    _ = ∑ e ∈ (Icc 1 X).filter (· ∣ t), ∑ q ∈ Icc 1 X, (if e ∣ q then (e : ℝ) * (q : ℝ) ^ (δ - 1) else 0) :=
        sum_comm
    _ ≤ ∑ e ∈ (Icc 1 X).filter (· ∣ t), (X : ℝ) ^ δ / δ := by
        refine sum_le_sum fun e he => ?_
        have he1 := (mem_Icc.mp (mem_filter.mp he).1)
        have he0 : (0 : ℝ) < e := by exact_mod_cast he1.1
        -- reindex `q = e k`
        have hre : ∑ q ∈ Icc 1 X, (if e ∣ q then (e : ℝ) * (q : ℝ) ^ (δ - 1) else 0) =
            ∑ k ∈ Icc 1 (X / e), (e : ℝ) * ((e * k : ℕ) : ℝ) ^ (δ - 1) := by
          rw [← sum_filter]
          refine sum_nbij' (fun q => q / e) (fun k => e * k) ?_ ?_ ?_ ?_ ?_
          · intro q hq
            obtain ⟨hq1, hdq⟩ := mem_filter.mp hq
            obtain ⟨k, rfl⟩ := hdq
            have := mem_Icc.mp hq1
            rw [Nat.mul_div_cancel_left _ (by omega)]
            refine mem_Icc.mpr ⟨?_, ?_⟩
            · rcases Nat.eq_zero_or_pos k with h | h
              · rw [h, mul_zero] at this; omega
              · exact h
            · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact this.2)
          · intro k hk
            have := mem_Icc.mp hk
            refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right e k⟩
            · exact Nat.mul_pos (by omega) this.1
            · have := (Nat.le_div_iff_mul_le (by omega)).mp this.2; rw [mul_comm]; exact this
          · intro q hq
            obtain ⟨-, hdq⟩ := mem_filter.mp hq
            exact Nat.mul_div_cancel' hdq
          · intro k _
            exact Nat.mul_div_cancel_left _ (by omega)
          · intro q hq
            obtain ⟨-, hdq⟩ := mem_filter.mp hq
            rw [Nat.mul_div_cancel' hdq]
        rw [hre]
        have hsum := sum_rpow_le hδ0 hδ1 (X / e)
        have hXe : ((X / e : ℕ) : ℝ) ≤ (X : ℝ) / e := Nat.cast_div_le
        calc ∑ k ∈ Icc 1 (X / e), (e : ℝ) * ((e * k : ℕ) : ℝ) ^ (δ - 1)
            = (e : ℝ) ^ δ * ∑ k ∈ Icc 1 (X / e), (k : ℝ) ^ (δ - 1) := by
              rw [mul_sum]
              refine sum_congr rfl fun k _ => ?_
              push_cast
              rw [Real.mul_rpow he0.le (Nat.cast_nonneg _), ← mul_assoc]
              congr 1
              rw [Real.rpow_sub_one he0.ne']; field_simp
          _ ≤ (e : ℝ) ^ δ * (((X / e : ℕ) : ℝ) ^ δ / δ) := by gcongr
          _ ≤ (e : ℝ) ^ δ * (((X : ℝ) / e) ^ δ / δ) := by
              gcongr
          _ = (X : ℝ) ^ δ / δ := by
              rw [Real.div_rpow (Nat.cast_nonneg _) he0.le]
              field_simp
    _ = (X : ℝ) ^ δ / δ * dX X t := by rw [sum_const, nsmul_eq_mul, dX]; ring

end RamseyGoldbach
