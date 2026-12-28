/-
Green–Tao's spacing step in the proof of (4.2): if `N > 2R⁴`, every real `θ` is within `1/N` (mod 1) of at
most one reduced fraction `a/q` with `q ≤ R²`.
-/
module

public import RamseyGoldbach.SelbergRamanujan

@[expose] public section

namespace RamseyGoldbach

open Finset Real

/-- Two fractions with denominators `≤ R²` that are both within `1/N` of `x`, `N > 2R⁴`, are equal. -/
theorem frac_sep {R N q q' : ℕ} {a a' : ℤ} {x : ℝ} (hq : 1 ≤ q) (hq' : 1 ≤ q') (hqR : q ≤ R ^ 2)
    (hqR' : q' ≤ R ^ 2) (hN : 2 * R ^ 4 < N) (h1 : |x - a / q| ≤ 1 / N) (h2 : |x - a' / q'| ≤ 1 / N) :
    a * q' = a' * q := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq0' : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hNpos : (0 : ℝ) < N := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hd : |(a : ℝ) / q - a' / q'| ≤ 2 / N := by
    calc |(a : ℝ) / q - a' / q'| = |(x - a' / q') - (x - a / q)| := by ring_nf
      _ ≤ |x - a' / q'| + |x - a / q| := abs_sub _ _
      _ ≤ 2 / N := by rw [show (2 : ℝ) / N = 1 / N + 1 / N by ring]; linarith
  have hqq : ((q * q' : ℕ) : ℝ) ≤ R ^ 4 := by
    have : q * q' ≤ R ^ 4 := by
      calc q * q' ≤ R ^ 2 * R ^ 2 := Nat.mul_le_mul hqR hqR'
        _ = R ^ 4 := by ring
    exact_mod_cast this
  have hNR : (2 * R ^ 4 : ℝ) < N := by exact_mod_cast hN
  by_contra hne
  have hint : (1 : ℝ) ≤ |((a * q' - a' * q : ℤ) : ℝ)| := by
    have : a * q' - a' * q ≠ 0 := sub_ne_zero.mpr hne
    exact_mod_cast Int.one_le_abs this
  have hid : (a : ℝ) / q - a' / q' = ((a * q' - a' * q : ℤ) : ℝ) / ((q * q' : ℕ) : ℝ) := by
    push_cast; field_simp
  rw [hid, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((q * q' : ℕ) : ℝ))] at hd
  have hqq0 : (0 : ℝ) < ((q * q' : ℕ) : ℝ) := by positivity
  rw [div_le_div_iff₀ hqq0 hNpos] at hd
  nlinarith

open Classical in
/-- **At most one fraction**: for `N > 2R⁴` and any real `θ`, at most one reduced fraction `a/q`
(`1 ≤ q ≤ R²`, `0 ≤ a < q`, `(a, q) = 1`) has `‖θ − a/q‖ ≤ 1/N`. -/
theorem card_near_fractions_le_one {R N : ℕ} (hN : 2 * R ^ 4 < N) (θ : ℝ) :
    ((Icc 1 (R ^ 2)).sigma (fun q => (range q).filter (fun a => Nat.Coprime a q ∧
      ∃ m : ℤ, |θ - a / q - m| ≤ 1 / N))).card ≤ 1 := by
  rw [Finset.card_le_one]
  rintro ⟨q, a⟩ h ⟨q', a'⟩ h'
  simp only [mem_sigma, mem_Icc, mem_filter, mem_range] at h h'
  obtain ⟨⟨hq1, hqR⟩, haq, hcop, m, hm⟩ := h
  obtain ⟨⟨hq1', hqR'⟩, haq', hcop', m', hm'⟩ := h'
  have e1 : |θ - (((a : ℤ) + m * q : ℤ) : ℝ) / q| ≤ 1 / N := by
    have : θ - (((a : ℤ) + m * q : ℤ) : ℝ) / q = θ - a / q - m := by
      have : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      push_cast; field_simp; ring
    rw [this]; exact hm
  have e2 : |θ - (((a' : ℤ) + m' * q' : ℤ) : ℝ) / q'| ≤ 1 / N := by
    have : θ - (((a' : ℤ) + m' * q' : ℤ) : ℝ) / q' = θ - a' / q' - m' := by
      have : (q' : ℝ) ≠ 0 := by exact_mod_cast (show q' ≠ 0 by omega)
      push_cast; field_simp; ring
    rw [this]; exact hm'
  have key := frac_sep hq1 hq1' hqR hqR' hN e1 e2
  -- `q ∣ q'` and `q' ∣ q`
  have hdvd1 : (q : ℤ) ∣ (a : ℤ) * q' := by
    have : (q : ℤ) ∣ ((a : ℤ) + m * q) * q' := by rw [key]; exact dvd_mul_left _ _
    have h2 : ((a : ℤ) + m * q) * q' = a * q' + q * (m * q') := by ring
    rw [h2] at this
    exact (dvd_add_left (dvd_mul_right _ _)).mp this
  have hdvd2 : (q' : ℤ) ∣ (a' : ℤ) * q := by
    have : (q' : ℤ) ∣ ((a' : ℤ) + m' * q') * q := by rw [← key]; exact dvd_mul_left _ _
    have h2 : ((a' : ℤ) + m' * q') * q = a' * q + q' * (m' * q) := by ring
    rw [h2] at this
    exact (dvd_add_left (dvd_mul_right _ _)).mp this
  have hqq' : q ∣ q' := by
    have : q ∣ a * q' := by exact_mod_cast hdvd1
    exact (Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.symm hcop) this)
  have hq'q : q' ∣ q := by
    have : q' ∣ a' * q := by exact_mod_cast hdvd2
    exact (Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.symm hcop') this)
  have hqe : q = q' := Nat.dvd_antisymm hqq' hq'q
  subst hqe
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have key2 : (a : ℤ) + m * q = a' + m' * q := mul_right_cancel₀ hq0 key
  have : (a : ℤ) = a' := by
    have h3 : (a : ℤ) - a' = (m' - m) * q := by linarith
    have hlt : |(a : ℤ) - a'| < q := by rw [abs_lt]; constructor <;> omega
    rcases eq_or_ne (m' - m) 0 with h0 | h0
    · rw [h0, zero_mul] at h3; linarith
    · exfalso
      have : (q : ℤ) ≤ |(a : ℤ) - a'| := by
        rw [h3, abs_mul, abs_of_pos (by omega : (0 : ℤ) < q)]
        exact le_mul_of_one_le_left (by omega) (Int.one_le_abs h0)
      linarith
  have : a = a' := by exact_mod_cast this
  subst this; rfl

end RamseyGoldbach
