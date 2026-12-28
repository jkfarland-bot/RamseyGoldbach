/-
The arithmetic of Lemma P's major arcs: the sum
`G(a, q) = ∑_{s < q, (Ws + b, q) = 1} e(sa/q)`
vanishes when `q` shares a prime with `W`, and has modulus `≤ 1` when `(q, W) = 1`.
-/
module

public import RamseyGoldbach.LemmaPMajor
public import RamseyGoldbach.SelbergRamanujan

@[expose] public section

namespace RamseyGoldbach

open Finset

/-- `e(x) = e(y)` when `x − y` is an integer. -/
theorem eAdd_eq_of_sub_eq_int {x y : ℝ} (k : ℤ) (h : x - y = k) : eAdd x = eAdd y := by
  have : x = y + k := by linarith
  rw [this, eAdd_add, eAdd_int, mul_one]

/-- `e(x) = 1` only at integers. -/
theorem exists_int_of_eAdd_eq_one {x : ℝ} (h : eAdd x = 1) : ∃ k : ℤ, x = k := by
  unfold eAdd at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨n, ?_⟩
  have h2 : (2 * Real.pi * (x : ℂ)) = 2 * Real.pi * (n : ℂ) := by
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have := hn
    apply mul_left_cancel₀ hI
    linear_combination this
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have := Real.pi_pos; exact_mod_cast (by positivity : (2 * Real.pi) ≠ 0)
  have h3 : (x : ℂ) = (n : ℂ) := mul_left_cancel₀ hpi (by linear_combination h2)
  exact_mod_cast h3

/-- A function of period `q` has the same sum over `[0, q)` after any shift. -/
theorem sum_range_shift_of_periodic {F : ℕ → ℂ} {q : ℕ} (hF : ∀ n, F (n + q) = F n) (k : ℕ) :
    ∑ s ∈ range q, F (s + k) = ∑ s ∈ range q, F s := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : ∑ s ∈ range q, F (s + (k + 1)) = ∑ s ∈ range q, F (s + k + 1) :=
      sum_congr rfl fun s _ => by rw [add_assoc]
    rw [h1, ← ih]
    have h2 := sum_range_succ (fun s => F (s + k)) q
    have h3 := sum_range_succ' (fun s => F (s + k)) q
    rw [show q + k = k + q by ring, hF] at h2
    rw [zero_add] at h3
    have h4 : ∑ s ∈ range q, F (s + 1 + k) = ∑ s ∈ range q, F (s + k + 1) :=
      sum_congr rfl fun s _ => by rw [add_right_comm]
    rw [h4] at h3
    linear_combination h2 - h3

/-- The major-arc arithmetic sum `G(a, q) = ∑_{s < q, (Ws + b, q) = 1} e(sa/q)`. -/
noncomputable def gaussW (W b q a : ℕ) : ℂ :=
  ∑ s ∈ range q, if Nat.Coprime (W * s + b) q then eAdd ((s : ℝ) * a / q) else 0

/-- **`G(a, q) = 0` if a prime `p` divides both `q` and `W` but not `a`.** -/
theorem gaussW_eq_zero {W b q a p : ℕ} (hq : 0 < q) (hp : p.Prime) (hpq : p ∣ q) (hpW : p ∣ W)
    (hpa : ¬ p ∣ a) : gaussW W b q a = 0 := by
  set F : ℕ → ℂ := fun s => if Nat.Coprime (W * s + b) q then eAdd ((s : ℝ) * a / q) else 0 with hFdef
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hper : ∀ n, F (n + q) = F n := by
    intro n
    simp only [hFdef]
    have hc : Nat.Coprime (W * (n + q) + b) q ↔ Nat.Coprime (W * n + b) q := by
      rw [show W * (n + q) + b = W * n + b + W * q by ring, Nat.coprime_add_mul_right_left]
    have he : eAdd (((n + q : ℕ) : ℝ) * a / q) = eAdd ((n : ℝ) * a / q) :=
      eAdd_eq_of_sub_eq_int a (by push_cast; field_simp; ring)
    by_cases h : Nat.Coprime (W * n + b) q
    · rw [if_pos (hc.mpr h), if_pos h, he]
    · rw [if_neg (fun h' => h (hc.mp h')), if_neg h]
  obtain ⟨k, hk⟩ := hpq
  obtain ⟨w, hw⟩ := hpW
  have hp0 : 0 < p := hp.pos
  have hshift : ∀ n, F (n + k) = eAdd ((a : ℝ) / p) * F n := by
    intro n
    simp only [hFdef]
    have hc : Nat.Coprime (W * (n + k) + b) q ↔ Nat.Coprime (W * n + b) q := by
      rw [show W * (n + k) + b = W * n + b + w * q by rw [hw, hk]; ring,
        Nat.coprime_add_mul_right_left]
    have he : eAdd (((n + k : ℕ) : ℝ) * a / q) = eAdd ((a : ℝ) / p) * eAdd ((n : ℝ) * a / q) := by
      rw [← eAdd_add]; congr 1
      have hpr : (0 : ℝ) < p := by exact_mod_cast hp0
      have hkr : (q : ℝ) = p * k := by rw [hk]; push_cast; ring
      rw [hkr]; push_cast
      have hk0 : (0 : ℝ) < k := by
        have : 0 < k := by
          rcases Nat.eq_zero_or_pos k with h | h
          · rw [h, mul_zero] at hk; omega
          · exact h
        exact_mod_cast this
      field_simp; ring
    by_cases h : Nat.Coprime (W * n + b) q
    · rw [if_pos (hc.mpr h), if_pos h, he]
    · rw [if_neg (fun h' => h (hc.mp h')), if_neg h, mul_zero]
  have hG : gaussW W b q a = eAdd ((a : ℝ) / p) * gaussW W b q a := by
    unfold gaussW
    rw [← hFdef]
    calc ∑ s ∈ range q, F s = ∑ s ∈ range q, F (s + k) := (sum_range_shift_of_periodic hper k).symm
      _ = eAdd ((a : ℝ) / p) * ∑ s ∈ range q, F s := by rw [mul_sum]; exact sum_congr rfl fun s _ => hshift s
  have hne : eAdd ((a : ℝ) / p) ≠ 1 := by
    intro h1
    obtain ⟨m, hm⟩ := exists_int_of_eAdd_eq_one h1
    apply hpa
    have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp0.ne'
    have : (a : ℝ) = m * p := by field_simp at hm; linarith
    have hz : (a : ℤ) = m * p := by exact_mod_cast this
    have : (p : ℤ) ∣ (a : ℤ) := ⟨m, by rw [hz]; ring⟩
    exact_mod_cast this
  have h0 : (1 - eAdd ((a : ℝ) / p)) * gaussW W b q a = 0 := by linear_combination hG
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd (by linear_combination -h) hne
  · exact h

theorem coprime_mod_iff (n q : ℕ) : Nat.Coprime (n % q) q ↔ Nat.Coprime n q := by
  unfold Nat.Coprime
  rw [← Nat.gcd_rec, Nat.gcd_comm]

/-- `c_q(n) = μ(q)` for `n` coprime to `q`. -/
theorem ramC_of_coprime {q n : ℕ} (hq : 0 < q) (h : Nat.Coprime n q) :
    ramC q n = (ArithmeticFunction.moebius q : ℝ) := by
  unfold ramC
  have : q.divisors.filter (· ∣ n) = {1} := by
    ext e
    simp only [mem_filter, Nat.mem_divisors, mem_singleton]
    constructor
    · rintro ⟨⟨heq, -⟩, hen⟩
      exact Nat.eq_one_of_dvd_coprimes h hen heq
    · rintro rfl; exact ⟨⟨one_dvd q, hq.ne'⟩, one_dvd n⟩
  rw [this, sum_singleton, Nat.div_one, Nat.cast_one, mul_one]

/-- **`|G(a, q)| ≤ 1` when `q` is coprime to `W`** (and `a` coprime to `q`): `G` is a phase times the
Ramanujan sum `c_q(w a) = μ(q)`, `w = W⁻¹ mod q`. -/
theorem norm_gaussW_le_one {W b q a : ℕ} (hq : 0 < q) (hW : Nat.Coprime W q) (ha : Nat.Coprime a q) :
    ‖gaussW W b q a‖ ≤ 1 := by
  classical
  have : NeZero q := ⟨hq.ne'⟩
  set w : ℕ := ((W : ZMod q)⁻¹).val with hwdef
  have hWw : ((W : ZMod q) * (w : ZMod q)) = 1 := by
    rw [hwdef, ZMod.natCast_zmod_val]; exact ZMod.coe_mul_inv_eq_one W hW
  have hq1 : ((q - 1 : ℕ) : ZMod q) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self]; simp
  set i : ℕ → ℕ := fun s => (W * s + b) % q with hi
  set j : ℕ → ℕ := fun u => (w * u + w * b * (q - 1)) % q with hj
  have hji : ∀ s, s < q → j (i s) = s := by
    intro s hs
    simp only [hi, hj]
    rw [← Nat.mod_eq_of_lt hs, ← ZMod.natCast_eq_natCast_iff']
    push_cast [ZMod.natCast_mod, hq1]
    linear_combination ((s : ZMod q)) * hWw
  have hij : ∀ u, u < q → i (j u) = u := by
    intro u hu
    simp only [hi, hj]
    rw [← Nat.mod_eq_of_lt hu, ← ZMod.natCast_eq_natCast_iff']
    push_cast [ZMod.natCast_mod, hq1]
    linear_combination ((u : ZMod q) - (b : ZMod q)) * hWw
  have hmodu : ∀ u, u < q → (W * j u + b) % q = u := fun u hu => hij u hu
  set ph : ℂ := eAdd (((w * b * (q - 1) : ℕ) : ℝ) * a / q) with hph
  have hG : gaussW W b q a = ph * ((ramC q (w * a) : ℝ) : ℂ) := by
    unfold gaussW
    rw [← sum_filter, ramC_eq_sum_eAdd hq, mul_sum]
    refine sum_nbij' i j (fun s hs => ?_) (fun u hu => ?_) (fun s hs => ?_) (fun u hu => ?_)
      (fun s hs => ?_)
    · obtain ⟨hs1, hs2⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq), (coprime_mod_iff _ _).mpr hs2⟩
    · obtain ⟨hu1, hu2⟩ := mem_filter.mp hu
      have hu' := mem_range.mp hu1
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq), ?_⟩
      rw [← coprime_mod_iff, hmodu u hu']; exact hu2
    · exact hji s (mem_range.mp (mem_filter.mp hs).1)
    · exact hij u (mem_range.mp (mem_filter.mp hu).1)
    · have hs' := mem_range.mp (mem_filter.mp hs).1
      -- `s = j (i s)`, and `j u ≡ w u + w b (q-1) (mod q)`
      conv_lhs => rw [← hji s hs']
      simp only [hj, hph]
      rw [← eAdd_add]
      set u := i s
      set t := w * u + w * b * (q - 1)
      refine eAdd_eq_of_sub_eq_int (((t / q : ℕ) : ℤ) * (-(a : ℤ))) ?_
      have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      have hdiv : ((t % q : ℕ) : ℝ) = t - q * (t / q : ℕ) := by
        have := Nat.mod_add_div t q
        have h' : ((t % q : ℕ) : ℝ) + q * ((t / q : ℕ) : ℝ) = t := by exact_mod_cast this
        linarith
      generalize t / q = k at hdiv ⊢
      rw [hdiv]
      simp only [t]
      push_cast
      field_simp
      ring
  rw [hG, ramC_of_coprime hq (Nat.Coprime.mul_left ?_ ha), norm_mul, norm_eAdd, one_mul]
  · have := ArithmeticFunction.abs_moebius_le_one (n := q)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact_mod_cast this
  · -- `w` is coprime to `q` as a unit's representative
    have hu : IsUnit ((w : ZMod q)) := IsUnit.of_mul_eq_one_right _ hWw
    exact (ZMod.isUnit_iff_coprime w q).mp hu

end RamseyGoldbach
