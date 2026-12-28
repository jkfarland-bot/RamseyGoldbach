module

public import RamseyGoldbach.Fourier

@[expose] public section

/-!
# The Fourier transform of the units of `ZMod N` (Ramanujan sums)

`unitInd x = 1` if `x` is a unit of `ZMod N`, else `0`. We prove the Möbius form of its transform,
`ft unitInd k = ∑_{d ∣ N} μ(d) · (N/d) · [d·k = 0 in ZMod N]`,
which is the classical evaluation of the Ramanujan sum `c_N(k)` by Möbius inversion. This is the input for the
Fourier coefficients of the sparse weight `ν = 1_U · N/φ(N)` (`NOTE_THETA3_v1_1` §2).
-/

namespace RamseyGoldbach.Fourier

open Finset ZMod ArithmeticFunction

variable {N : ℕ} [NeZero N]

/-- The indicator of the units of `ZMod N`. -/
noncomputable def unitInd (x : ZMod N) : ℂ := if IsUnit x then 1 else 0

theorem moebius_sum_divisors (n : ℕ) : ∑ d ∈ n.divisors, ((moebius d : ℤ) : ℂ) = if n = 1 then 1 else 0 := by
  have := congrArg (fun f : ArithmeticFunction ℂ => f n) (coe_moebius_mul_coe_zeta (R := ℂ))
  simp only [coe_mul_zeta_apply, one_apply, intCoe_apply] at this
  exact this

theorem isUnit_iff_coprime_val (x : ZMod N) : IsUnit x ↔ Nat.Coprime x.val N := by
  conv_lhs => rw [← natCast_zmod_val x]
  exact isUnit_iff_coprime _ _

/-- Möbius expansion of the unit indicator. -/
theorem unitInd_eq (x : ZMod N) : unitInd x = ∑ d ∈ N.divisors, if d ∣ x.val then ((moebius d : ℤ) : ℂ) else 0 := by
  rw [← sum_filter]
  have hN : N ≠ 0 := NeZero.ne N
  have hset : N.divisors.filter (· ∣ x.val) = (Nat.gcd x.val N).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      exact ⟨Nat.dvd_gcd h2 h1, Nat.gcd_ne_zero_right hN⟩
    · rintro ⟨h, -⟩
      exact ⟨⟨h.trans (Nat.gcd_dvd_right _ _), hN⟩, h.trans (Nat.gcd_dvd_left _ _)⟩
  rw [hset, moebius_sum_divisors]
  unfold unitInd
  by_cases h : IsUnit x
  · rw [ite_eq_left h, ite_eq_left (by rwa [isUnit_iff_coprime_val, Nat.Coprime] at h)]
  · rw [ite_eq_right h, ite_eq_right (by rwa [isUnit_iff_coprime_val, Nat.Coprime] at h)]

/-- The character sum over the multiples of a divisor `d` of `N`. -/
theorem sum_multiples (d : ℕ) (hd : d ∣ N) (k : ZMod N) :
    (∑ x : ZMod N, if d ∣ x.val then ch (-(x * k)) else 0) =
      if (d : ZMod N) * k = 0 then ((N / d : ℕ) : ℂ) else 0 := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hN
  obtain ⟨m, hm⟩ := hd
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hm; omega
    · exact h
  have hNd : N / d = m := by rw [hm]; exact Nat.mul_div_cancel_left m hd0
  rw [← sum_filter, hNd]
  -- reindex the multiples of `d` by `j < m`
  have hbij : ∑ x ∈ univ.filter (fun x : ZMod N => d ∣ x.val), ch (-(x * k)) =
      ∑ j ∈ range m, ch (-(((d * j : ℕ) : ZMod N) * k)) := by
    refine sum_nbij' (fun x => x.val / d) (fun j => ((d * j : ℕ) : ZMod N)) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      simp only [mem_range]
      exact Nat.div_lt_of_lt_mul (by rw [← hm]; exact ZMod.val_lt x)
    · intro j hj
      simp only [mem_range] at hj
      simp only [mem_filter, mem_univ, true_and]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by rw [hm]; exact Nat.mul_lt_mul_of_pos_left hj hd0)]
      exact dvd_mul_right _ _
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      simp only [Nat.mul_div_cancel' hx, natCast_zmod_val]
    · intro j hj
      simp only [mem_range] at hj
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by rw [hm]; exact Nat.mul_lt_mul_of_pos_left hj hd0)]
      exact Nat.mul_div_cancel_left j hd0
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      simp only [Nat.mul_div_cancel' hx, natCast_zmod_val]
  rw [hbij]
  set ζ := ch (-((d : ZMod N) * k)) with hζ
  have hpow : ∀ j : ℕ, ch (-(((d * j : ℕ) : ZMod N) * k)) = ζ ^ j := by
    intro j
    rw [hζ, ← AddChar.map_nsmul_eq_pow]
    congr 1
    push_cast; rw [nsmul_eq_mul]; ring
  simp_rw [hpow]
  by_cases h0 : (d : ZMod N) * k = 0
  · rw [ite_eq_left h0]
    have : ζ = 1 := by rw [hζ, h0, neg_zero]; exact AddChar.map_zero_eq_one _
    simp [this]
  · rw [ite_eq_right h0]
    have hζ1 : ζ ≠ 1 := by
      intro h
      apply h0
      have h' : ch (-((d : ZMod N) * k)) = ch (0 : ZMod N) := by rw [← hζ, h, ch_zero]
      exact neg_eq_zero.mp (injective_stdAddChar h')
    have hζm : ζ ^ m = 1 := by
      rw [← hpow]
      have : ((d * m : ℕ) : ZMod N) = 0 := by rw [← hm]; exact ZMod.natCast_self N
      rw [this, zero_mul, neg_zero]; exact AddChar.map_zero_eq_one _
    rw [geom_sum_eq hζ1, hζm, sub_self, zero_div]

/-- **Ramanujan sum, Möbius form.** `ft unitInd k = ∑_{d ∣ N} μ(d) · (N/d) · [d k = 0]`. -/
theorem ft_unitInd (k : ZMod N) :
    ft unitInd k = ∑ d ∈ N.divisors, ((moebius d : ℤ) : ℂ) * (if (d : ZMod N) * k = 0 then ((N / d : ℕ) : ℂ) else 0) := by
  simp only [ft, unitInd_eq, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [← sum_multiples d (Nat.dvd_of_mem_divisors hd) k, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

end RamseyGoldbach.Fourier
