module

public import RamseyGoldbach.LemmaV
public import RamseyGoldbach.CubeSum

@[expose] public section

/-!
# Lemma V, local factors: `𝔼 g^k` as an Euler product

`NOTE_THETA3_v1_1` §3.1. With `J(z) = #{x : x, z-x units}` and `g = ν ⋆ ν = N/φ(N)² · J`,
`𝔼 g^k = N^{k-1} ∑_z J(z)^k / φ(N)^{2k}`. This is multiplicative in `N` (CRT) and at a prime
power `p^b` it equals `f_k(p) = (1+u)^{k-1}(u + (1-u)^k)`, `u = 1/(p-1)`, independently of `b`.
For `k = 3` this is the note's `w_l = 1 + 3u³ + u⁴ - u⁵`.

Bounds for `p ≥ 3`: `1 ≤ f₃(p) ≤ 1 + 4u³`, `1 ≤ f₆(p) ≤ 1 + 26u³`. Hence, for `w = g³`,
`𝔼w - 1 ≤ exp(4 S₃) - 1` and `Var w ≤ 𝔼w² - 1 ≤ exp(26 S₃) - 1`, and Lemma V becomes explicit:
if every prime factor of `N` exceeds `L ≥ 2`, then with `s = (1/8)(k₀⁻³ + k₀⁻²/2)`,
`Var 𝒮 ≤ m² (exp(4s) - 1) + (exp(s) (exp(26s) - 1))^{1/2}`.
-/

namespace RamseyGoldbach

open Finset

section Ring

variable (R : Type*) [CommRing R] [Fintype R] [DecidableEq R]

/-- `∑_z J(z)^k`. -/
noncomputable def unitMoment (k : ℕ) : ℕ := ∑ z, unitPairs R z ^ k

variable {R}
variable {S : Type*} [CommRing S] [Fintype S] [DecidableEq S]

theorem unitMoment_prod (k : ℕ) : unitMoment (R × S) k = unitMoment R k * unitMoment S k := by
  unfold unitMoment
  rw [Fintype.sum_prod_type, sum_mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [unitPairs_prod, mul_pow]

theorem unitMoment_congr (e : R ≃+* S) (k : ℕ) : unitMoment R k = unitMoment S k := by
  unfold unitMoment
  rw [← e.toEquiv.sum_comp]
  refine sum_congr rfl fun z _ => ?_
  simp [unitPairs_congr]

end Ring

theorem unitMoment_mul {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) (k : ℕ) :
    unitMoment (ZMod (m * n)) k = unitMoment (ZMod m) k * unitMoment (ZMod n) k := by
  rw [unitMoment_congr (ZMod.chineseRemainder h), unitMoment_prod]

section PrimePower

variable {p : ℕ} [hp : Fact p.Prime] {b : ℕ}

theorem unitMoment_primePow (hb : 0 < b) (k : ℕ) :
    unitMoment (ZMod (p ^ b)) k * p =
      p ^ b * (p ^ (b - 1)) ^ k * ((p - 1) ^ k + (p - 1) * (p - 2) ^ k) := by
  classical
  have hp0 : 0 < p := hp.out.pos
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set π := ZMod.castHom (dvd_pow_self p hb.ne') (ZMod p)
  have hsurj : Function.Surjective π.toAddMonoidHom := ZMod.ringHom_surjective π
  set g : ZMod p → ℕ := fun c => p ^ b' * (if c = 0 then p - 1 else p - 2) with hg
  have hJ : ∀ z, unitPairs (ZMod (p ^ (b' + 1))) z = g (π z) := by
    intro z
    have h := unitPairs_primePow hb z
    simp only [hg]
    have key : ∀ X : ℕ, unitPairs (ZMod (p ^ (b' + 1))) z * p = p ^ (b' + 1) * X →
        unitPairs (ZMod (p ^ (b' + 1))) z = p ^ b' * X :=
      fun X hX => Nat.eq_of_mul_eq_mul_right hp0 (hX.trans (by ring))
    exact key _ h
  have h := sum_comp_surj π.toAddMonoidHom hsurj (fun c => g c ^ k)
  rw [ZMod.card, ZMod.card] at h
  unfold unitMoment
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass] at h
  simp_rw [hJ]
  rw [h]
  have hsum : ∑ c : ZMod p, g c ^ k = (p ^ b') ^ k * ((p - 1) ^ k + (p - 1) * (p - 2) ^ k) := by
    simp only [hg, mul_pow]
    rw [← mul_sum]
    congr 1
    simp only [apply_ite (fun t : ℕ => t ^ k)]
    rw [sum_ite, filter_eq', filter_ne', sum_const, sum_const, card_erase_of_mem (mem_univ _),
      card_univ, ZMod.card]
    simp [smul_eq_mul]
  rw [hsum]; ring

end PrimePower

/-- `∑_z J(z)^k` on `ZMod N` as a function of `N` (`0` at `N = 0`). -/
noncomputable def unitMomentNat (k N : ℕ) : ℕ :=
  if h : N = 0 then 0 else haveI : NeZero N := ⟨h⟩; unitMoment (ZMod N) k

/-- `N^{k-1} ∑ J^k / φ(N)^{2k}`, which equals `𝔼 (ν⋆ν)^k` (`mean_nconv_nu_pow`). Written with
`k = j + 1`. -/
noncomputable def momentRatio (j N : ℕ) : ℝ :=
  (N : ℝ) ^ j * unitMomentNat (j + 1) N / (Nat.totient N : ℝ) ^ (2 * (j + 1))

theorem unitMomentNat_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (h : m.Coprime n) (k : ℕ) :
    unitMomentNat k (m * n) = unitMomentNat k m * unitMomentNat k n := by
  haveI : NeZero m := ⟨hm⟩
  haveI : NeZero n := ⟨hn⟩
  unfold unitMomentNat
  rw [dite_eq_right (mul_ne_zero hm hn), dite_eq_right hm, dite_eq_right hn]
  exact unitMoment_mul h k

theorem unitMomentNat_one (k : ℕ) : unitMomentNat k 1 = 1 := by
  classical
  unfold unitMomentNat unitMoment unitPairs
  simp only [one_ne_zero, dite_false]
  rw [Fintype.sum_subsingleton _ 0]
  have : (univ.filter fun x : ZMod 1 => IsUnit x ∧ IsUnit ((0 : ZMod 1) - x)) = univ := by
    ext x; simp only [mem_filter, mem_univ, true_and, iff_true]
    exact ⟨isUnit_of_subsingleton _, isUnit_of_subsingleton _⟩
  rw [this]
  simp

theorem momentRatio_mul (j m n : ℕ) (h : m.Coprime n) :
    momentRatio j (m * n) = momentRatio j m * momentRatio j n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.coprime_zero_left] at h; subst h
    simp [momentRatio, unitMomentNat_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.coprime_zero_right] at h; subst h
    simp [momentRatio, unitMomentNat_one]
  unfold momentRatio
  rw [unitMomentNat_mul hm.ne' hn.ne' h, Nat.totient_mul h]
  push_cast
  have h1 : (Nat.totient m : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hm).ne'
  have h2 : (Nat.totient n : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hn).ne'
  field_simp
  ring

theorem momentRatio_one (j : ℕ) : momentRatio j 1 = 1 := by
  simp [momentRatio, unitMomentNat_one]

/-- The local factor `f_{j+1}(p) = p^j ((p-1)^{j+1} + (p-1)(p-2)^{j+1}) / (p-1)^{2(j+1)}`. -/
noncomputable def momentLocal (j : ℕ) (p : ℝ) : ℝ :=
  p ^ j * ((p - 1) ^ (j + 1) + (p - 1) * (p - 2) ^ (j + 1)) / (p - 1) ^ (2 * (j + 1))

theorem momentRatio_primePow {p b : ℕ} (hp : p.Prime) (hb : 0 < b) (j : ℕ) :
    momentRatio j (p ^ b) = momentLocal j p := by
  haveI := Fact.mk hp
  have hp2 := hp.two_le
  have hE := unitMoment_primePow (p := p) hb (j + 1)
  unfold momentRatio unitMomentNat momentLocal
  rw [dite_eq_right (pow_ne_zero _ hp.ne_zero), Nat.totient_prime_pow hp hb]
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hE ⊢
  generalize unitMoment (ZMod (p ^ (c + 1))) (j + 1) = E at hE ⊢
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  set X : ℝ := ((p : ℝ) - 1) ^ (j + 1) + ((p : ℝ) - 1) * ((p : ℝ) - 2) ^ (j + 1)
  have hER : (E : ℝ) * p = (p : ℝ) ^ (c + 1) * ((p : ℝ) ^ c) ^ (j + 1) * X := by
    have := congrArg (fun t : ℕ => (t : ℝ)) hE
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add] at this
    rw [this, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  have hEval : (E : ℝ) = (p : ℝ) ^ c * ((p : ℝ) ^ c) ^ (j + 1) * X := by
    apply mul_right_cancel₀ hp0
    rw [hER]; ring
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega)]
  push_cast
  rw [hEval, mul_pow, ← pow_mul]
  field_simp
  ring

/-- **Euler product.** `𝔼(ν⋆ν)^{j+1} = ∏_{p ∣ N} f_{j+1}(p)`. -/
theorem momentRatio_eq_prod {N : ℕ} (hN : N ≠ 0) (j : ℕ) :
    momentRatio j N = ∏ p ∈ N.primeFactors, momentLocal j p := by
  rw [Nat.multiplicative_factorization (momentRatio j) (momentRatio_mul j) (momentRatio_one j) hN,
    Nat.prod_factorization_eq_prod_primeFactors]
  refine prod_congr rfl fun p hp => ?_
  exact momentRatio_primePow (Nat.prime_of_mem_primeFactors hp)
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)) j

/-! ## Local bounds for `k = 3` and `k = 6` -/

theorem momentLocal_two_eq {p : ℝ} (hp : 3 ≤ p) :
    momentLocal 2 p = 1 + (1 / (p - 1)) ^ 3 * (3 + 1 / (p - 1) - (1 / (p - 1)) ^ 2) := by
  have h1 : p - 1 ≠ 0 := by linarith
  unfold momentLocal; field_simp; ring

theorem momentLocal_five_eq {p : ℝ} (hp : 3 ≤ p) :
    momentLocal 5 p = 1 + (1 / (p - 1)) ^ 3 * (15 + 20 * (1 / (p - 1)) - 5 * (1 / (p - 1)) ^ 2 -
      9 * (1 / (p - 1)) ^ 3 + 10 * (1 / (p - 1)) ^ 4 + 5 * (1 / (p - 1)) ^ 5 -
      5 * (1 / (p - 1)) ^ 6 - (1 / (p - 1)) ^ 7 + (1 / (p - 1)) ^ 8) := by
  have h1 : p - 1 ≠ 0 := by linarith
  unfold momentLocal; field_simp; ring

theorem u_bounds {p : ℝ} (hp : 3 ≤ p) : 0 ≤ 1 / (p - 1) ∧ 1 / (p - 1) ≤ 1 / 2 := by
  have h : (2 : ℝ) ≤ p - 1 := by linarith
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

/-- `1 ≤ f₃(p) ≤ 1 + 4u³` for `p ≥ 3`. -/
theorem momentLocal_two_bounds {p : ℝ} (hp : 3 ≤ p) :
    1 ≤ momentLocal 2 p ∧ momentLocal 2 p ≤ 1 + 4 * (1 / (p - 1)) ^ 3 := by
  rw [momentLocal_two_eq hp]
  obtain ⟨h0, h1⟩ := u_bounds hp
  set u := 1 / (p - 1)
  have hu3 : 0 ≤ u ^ 3 := pow_nonneg h0 3
  have hq0 : 0 ≤ 3 + u - u ^ 2 := by nlinarith
  have hq1 : 3 + u - u ^ 2 ≤ 4 := by nlinarith
  exact ⟨by nlinarith [mul_nonneg hu3 hq0], by nlinarith [mul_le_mul_of_nonneg_left hq1 hu3]⟩

/-- `1 ≤ f₆(p) ≤ 1 + 26u³` for `p ≥ 3`. -/
theorem momentLocal_five_bounds {p : ℝ} (hp : 3 ≤ p) :
    1 ≤ momentLocal 5 p ∧ momentLocal 5 p ≤ 1 + 26 * (1 / (p - 1)) ^ 3 := by
  rw [momentLocal_five_eq hp]
  obtain ⟨h0, h1⟩ := u_bounds hp
  set u := 1 / (p - 1)
  have hu3 : 0 ≤ u ^ 3 := pow_nonneg h0 3
  have p2 : u ^ 2 ≤ 1 / 4 := by nlinarith
  have p3 : u ^ 3 ≤ 1 / 8 := by nlinarith
  have p4 : u ^ 4 ≤ 1 / 16 := by nlinarith
  have p5 : u ^ 5 ≤ 1 / 32 := by nlinarith [pow_nonneg h0 4]
  have p6 : u ^ 6 ≤ 1 / 64 := by nlinarith [pow_nonneg h0 5]
  have p7 : u ^ 7 ≤ 1 / 128 := by nlinarith [pow_nonneg h0 6]
  have p8 : u ^ 8 ≤ 1 / 256 := by nlinarith [pow_nonneg h0 7]
  have n2 := pow_nonneg h0 2; have n4 := pow_nonneg h0 4; have n5 := pow_nonneg h0 5
  have n6 := pow_nonneg h0 6; have n7 := pow_nonneg h0 7; have n8 := pow_nonneg h0 8
  set q := 15 + 20 * u - 5 * u ^ 2 - 9 * u ^ 3 + 10 * u ^ 4 + 5 * u ^ 5 - 5 * u ^ 6 - u ^ 7 + u ^ 8
  have hq0 : 0 ≤ q := by simp only [q]; linarith
  have hq1 : q ≤ 26 := by simp only [q]; linarith
  exact ⟨by nlinarith [mul_nonneg hu3 hq0], by nlinarith [mul_le_mul_of_nonneg_left hq1 hu3]⟩

/-- A product of local factors in `[1, 1 + C·u_p³]` lies in `[1, exp(C ∑ u_p³)]`. -/
theorem prod_bounds_of_local {T : Finset ℕ} {f : ℝ → ℝ} {C : ℝ}
    (hf : ∀ p ∈ T, 1 ≤ f p ∧ f p ≤ 1 + C * (1 / ((p : ℝ) - 1)) ^ 3) :
    1 ≤ ∏ p ∈ T, f (p : ℝ) ∧
      ∏ p ∈ T, f (p : ℝ) ≤ Real.exp (C * ∑ p ∈ T, 1 / ((p : ℝ) - 1) ^ 3) := by
  refine ⟨one_le_prod₀ fun p hp => (hf p hp).1, ?_⟩
  rw [mul_sum, Real.exp_sum]
  refine prod_le_prod₀ (fun p hp => le_trans zero_le_one (hf p hp).1) (fun p hp => ?_)
  refine (hf p hp).2.trans ?_
  rw [div_pow, one_pow, add_comm]
  exact Real.add_one_le_exp _

end RamseyGoldbach

namespace RamseyGoldbach.Sparse

open Finset

variable {N : ℕ} [NeZero N]

theorem gnu_eq_nconv (s : ZMod N) : gnu N s = nconv (nu N) (nu N) s := by
  unfold gnu nconv
  congr 1
  rw [← Equiv.sum_comp (Equiv.neg (ZMod N))]
  refine sum_congr rfl fun y _ => ?_
  simp only [Equiv.neg_apply]
  rw [nu_neg, show -y + s = s - y by ring]

/-- `𝔼 g^{j+1} = momentRatio j N`. -/
theorem mean_gnu_pow (j : ℕ) : mean (fun s => gnu N s ^ (j + 1)) = momentRatio j N := by
  unfold mean momentRatio
  rw [show unitMomentNat (j + 1) N = unitMoment (ZMod N) (j + 1) by
    simp [unitMomentNat, NeZero.ne N]]
  simp_rw [gnu_eq_nconv, nconv_nu, mul_pow, div_pow]
  rw [← mul_sum]
  unfold unitMoment
  push_cast
  have h1 : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h2 := (totient_pos' (N := N)).ne'
  field_simp
  ring

/-- **Lemma V, explicit.** If every prime factor of `N` exceeds `L ≥ 2` and `0 ≤ a ≤ ν`, then with
`s = (1/8)(k₀⁻³ + k₀⁻²/2)`, `k₀ = ⌈L/2⌉`:
`Var 𝒮 ≤ m² (exp(4s) - 1) + (exp(s) · (exp(26s) - 1))^{1/2}`. -/
theorem lemmaV_explicit {L : ℕ} (hL : 2 ≤ L) (hP : ∀ p ∈ N.primeFactors, L < p)
    {a : ZMod N → ℝ} (h0 : ∀ x, 0 ≤ a x) (h1 : ∀ x, a x ≤ nu N x) :
    mean3 (fun c₁ t c₄ => triS a c₁ t c₄ ^ 2) - mean a ^ 2 ≤
      mean a ^ 2 * (Real.exp (4 * s3Bound L) - 1) +
        Real.sqrt (Real.exp (s3Bound L) * (Real.exp (26 * s3Bound L) - 1)) := by
  have hN := NeZero.ne N
  have hP3 : ∀ p ∈ N.primeFactors, (3 : ℝ) ≤ p := fun p hp => by
    have := hP p hp; exact_mod_cast (show 3 ≤ p by omega)
  have hS3 := s3_le hL N.primeFactors fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, hP p hp⟩
  set S3 := ∑ p ∈ N.primeFactors, 1 / ((p : ℝ) - 1) ^ 3
  have hS0 : 0 ≤ S3 := sum_nonneg fun p hp => by
    have := hP3 p hp; exact div_nonneg zero_le_one (pow_nonneg (by linarith) 3)
  -- `𝔼w = 𝔼g³` and `𝔼w² = 𝔼g⁶`
  have e3 : mean (fun s => gnu N s ^ 3) = ∏ p ∈ N.primeFactors, momentLocal 2 p := by
    rw [mean_gnu_pow 2, momentRatio_eq_prod hN]
  have e6 : mean (fun s => (gnu N s ^ 3) ^ 2) = ∏ p ∈ N.primeFactors, momentLocal 5 p := by
    simp_rw [← pow_mul]; rw [mean_gnu_pow 5, momentRatio_eq_prod hN]
  obtain ⟨b3l, b3u⟩ := prod_bounds_of_local (T := N.primeFactors) (f := momentLocal 2) (C := 4)
    fun p hp => momentLocal_two_bounds (hP3 p hp)
  obtain ⟨-, b6u⟩ := prod_bounds_of_local (T := N.primeFactors) (f := momentLocal 5) (C := 26)
    fun p hp => momentLocal_five_bounds (hP3 p hp)
  rw [← e3] at b3l b3u
  rw [← e6] at b6u
  have hE3 : mean (fun s => gnu N s ^ 3) ≤ Real.exp (4 * s3Bound L) :=
    b3u.trans (Real.exp_le_exp.mpr (by linarith))
  have hE6 : mean (fun s => (gnu N s ^ 3) ^ 2) ≤ Real.exp (26 * s3Bound L) :=
    b6u.trans (Real.exp_le_exp.mpr (by linarith))
  have hER := energyRatio_le_exp_s3Bound hL hN hP
  have hER0 : 0 ≤ energyRatio N := by
    have := mean_sq_sub_one (N := N)
    have : 0 ≤ mean (fun z => (nconv (nu N) (nu N) z - 1) ^ 2) := by
      unfold mean; exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  set V := mean (fun s => (gnu N s ^ 3) ^ 2) - mean (fun s => gnu N s ^ 3) ^ 2
  have hV : V ≤ Real.exp (26 * s3Bound L) - 1 := by
    have : 1 ≤ mean (fun s => gnu N s ^ 3) ^ 2 := by nlinarith
    simp only [V]; linarith
  have hprod : energyRatio N * V ≤ Real.exp (s3Bound L) * (Real.exp (26 * s3Bound L) - 1) := by
    have hexp0 : 0 ≤ Real.exp (26 * s3Bound L) - 1 := by
      have : 0 ≤ s3Bound L := le_trans hS0 hS3
      have := Real.add_one_le_exp (26 * s3Bound L); linarith
    rcases le_or_gt V 0 with hV0 | hV0
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hER0 hV0)
        (mul_nonneg (Real.exp_pos _).le hexp0)
    · exact mul_le_mul hER hV hV0.le (Real.exp_pos _).le
  refine (lemmaV h0 h1).trans (add_le_add ?_ (Real.sqrt_le_sqrt hprod))
  exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

end RamseyGoldbach.Sparse
