/-
Lemma P on the major arcs from the Siegel–Walfisz theorem.

`SWBound` is the Siegel–Walfisz theorem with a logarithmic saving, word for word Tau Ceti's
`TauCeti.SiegelWalfiszBound` (with `psiRes` = Tau Ceti's `psiAP`).
-/
import RamseyGoldbach.LemmaPAbel

namespace RamseyGoldbach

open Finset Real ArithmeticFunction

/-- `ψ(x; q, a) = ∑_{n ≤ x, n ≡ a (mod q)} Λ(n)`. -/
noncomputable def psiRes (q : ℕ) (a : ZMod q) (x : ℝ) : ℝ :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊ with ((n : ℕ) : ZMod q) = a, vonMangoldt n

/-- **The Siegel–Walfisz theorem** (Davenport, *Multiplicative Number Theory*, ch. 22): for all
`A, B > 0` there is `C` with `|ψ(x; q, a) − x/φ(q)| ≤ C x/(log x)^A` for `x ≥ 2`, `1 ≤ q ≤ (log x)^B`
and every unit `a` mod `q`. -/
def SWBound : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ C : ℝ, ∀ (x : ℝ) (q : ℕ) (a : ZMod q),
    2 ≤ x → 1 ≤ q → (q : ℝ) ≤ Real.log x ^ B → IsUnit a →
      |psiRes q a x - x / q.totient| ≤ C * x / Real.log x ^ A

/-- The primes `Wm + b`, `m < k`, `m ≡ s (mod q)`, are the `n ≤ W(k−1) + b` with `n ≡ Ws + b (mod Wq)`. -/
theorem sum_res_eq_psiRes {W b q s k : ℕ} (hW : 0 < W) (hb1 : 1 ≤ b) (hbW : b < W) (hq : 0 < q)
    (hs : s < q) :
    ∑ m ∈ (range k).filter (fun m => m % q = s), vonMangoldt (W * m + b) =
      psiRes (W * q) ((W * s + b : ℕ) : ZMod (W * q)) ((W * k + b - W : ℕ) : ℝ) := by
  unfold psiRes
  rw [Nat.floor_natCast]
  refine sum_nbij' (fun m => W * m + b) (fun n => n / W) (fun m hm => ?_) (fun n hn => ?_)
    (fun m _ => ?_) (fun n hn => ?_) (fun m _ => rfl)
  · obtain ⟨hm1, hm2⟩ := mem_filter.mp hm
    have hmk := mem_range.mp hm1
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, ?_⟩, ?_⟩
    · have : W * (m + 1) ≤ W * k := Nat.mul_le_mul_left W hmk
      rw [Nat.mul_succ] at this; omega
    · rw [ZMod.natCast_eq_natCast_iff']
      have h : W * m + b = W * (m % q) + b + (W * q) * (m / q) := by
        conv_lhs => rw [← Nat.mod_add_div m q]
        ring
      rw [h, Nat.add_mul_mod_self_left, hm2]
  · obtain ⟨hn1, hn2⟩ := mem_filter.mp hn
    obtain ⟨hn0, hnk⟩ := mem_Ioc.mp hn1
    rw [ZMod.natCast_eq_natCast_iff'] at hn2
    have hmodW : n % W = b := by
      have h1 : n % (W * q) % W = n % W := Nat.mod_mul_right_mod n W q
      have h2 : (W * s + b) % (W * q) % W = (W * s + b) % W := Nat.mod_mul_right_mod _ W q
      rw [hn2] at h1
      rw [← h1, h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hbW]
    have hn_eq : W * (n / W) + b = n := by rw [← hmodW]; exact Nat.div_add_mod n W
    refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
    · by_contra hc
      push Not at hc
      have : W * k ≤ W * (n / W) := Nat.mul_le_mul_left W hc
      omega
    · have h3 : (W * (n / W) + b) % (W * q) = (W * s + b) % (W * q) := by rw [hn_eq]; exact hn2
      have h4 : W * (n / W) ≡ W * s [MOD W * q] := Nat.ModEq.add_right_cancel' b h3
      have h5 : n / W ≡ s [MOD q] := Nat.ModEq.mul_left_cancel' hW.ne' h4
      rw [h5, Nat.mod_eq_of_lt hs]
  · show (W * m + b) / W = m
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt hbW, zero_add]
  · obtain ⟨hn1, hn2⟩ := mem_filter.mp hn
    rw [ZMod.natCast_eq_natCast_iff'] at hn2
    have hmodW : n % W = b := by
      have h1 : n % (W * q) % W = n % W := Nat.mod_mul_right_mod n W q
      have h2 : (W * s + b) % (W * q) % W = (W * s + b) % W := Nat.mod_mul_right_mod _ W q
      rw [hn2] at h1
      rw [← h1, h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hbW]
    show W * (n / W) + b = n
    rw [← hmodW]; exact Nat.div_add_mod n W

/-- `(log X)^(A+1) ≤ K √X` for `X ≥ 1`. -/
theorem exists_log_pow_le_sqrt (A : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 1 ≤ X →
    Real.log X ^ (A + 1) ≤ K * Real.sqrt X := by
  set ε : ℝ := 1 / (2 * ((A : ℝ) + 1)) with hε
  have hε0 : 0 < ε := by positivity
  refine ⟨(1 / ε) ^ (A + 1), by positivity, fun X hX => ?_⟩
  have hX0 : 0 ≤ X := by linarith
  have hl0 : 0 ≤ Real.log X := Real.log_nonneg hX
  have h1 : Real.log X ≤ X ^ ε / ε := Real.log_le_rpow_div hX0 hε0
  calc Real.log X ^ (A + 1) ≤ (X ^ ε / ε) ^ (A + 1) := pow_le_pow_left₀ hl0 h1 _
    _ = (1 / ε) ^ (A + 1) * (X ^ ε) ^ (A + 1) := by rw [div_eq_mul_one_div, mul_pow, mul_comm]
    _ = (1 / ε) ^ (A + 1) * Real.sqrt X := by
        rw [← Real.rpow_natCast (X ^ ε), ← Real.rpow_mul hX0, Real.sqrt_eq_rpow]
        congr 2
        rw [hε]; push_cast; field_simp

/-- `0 ≤ ψ(x; q, a) ≤ Y log Y` for `x ≤ Y`, `Y ≥ 1`. -/
theorem psiRes_le {q : ℕ} (a : ZMod q) {x Y : ℝ} (hxY : x ≤ Y) (hY : 1 ≤ Y) :
    psiRes q a x ≤ Y * Real.log Y := by
  unfold psiRes
  have hY0 : 0 ≤ Real.log Y := Real.log_nonneg hY
  calc ∑ n ∈ Ioc 0 ⌊x⌋₊ with ((n : ℕ) : ZMod q) = a, vonMangoldt n
      ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, Real.log Y := by
        refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => vonMangoldt_nonneg).trans ?_
        refine sum_le_sum fun n hn => vonMangoldt_le_log.trans ?_
        obtain ⟨hn0, hnx⟩ := mem_Ioc.mp hn
        apply Real.log_le_log (by exact_mod_cast hn0)
        have : (n : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hnx
        have hfl : (⌊x⌋₊ : ℝ) ≤ Y := by
          rcases le_or_gt 0 x with h | h
          · exact (Nat.floor_le h).trans hxY
          · rw [Nat.floor_of_nonpos h.le]; simp; linarith
        linarith
    _ = (⌊x⌋₊ : ℝ) * Real.log Y := by rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]; simp
    _ ≤ Y * Real.log Y := by
        apply mul_le_mul_of_nonneg_right _ hY0
        rcases le_or_gt 0 x with h | h
        · exact (Nat.floor_le h).trans hxY
        · rw [Nat.floor_of_nonpos h.le]; simp; linarith

theorem psiRes_nonneg {q : ℕ} (a : ZMod q) (x : ℝ) : 0 ≤ psiRes q a x :=
  sum_nonneg fun _ _ => vonMangoldt_nonneg

/-- **Siegel–Walfisz at every scale `x ≤ X`**, with the error measured against `X`. -/
theorem SWBound.uniform (hSW : SWBound) (A B : ℕ) (hA : 0 < A) :
    ∃ C X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ Real.log X ^ B →
      ∀ c : ZMod Q, IsUnit c → ∀ x : ℝ, 0 ≤ x → x ≤ X →
        |psiRes Q c x - x / Q.totient| ≤ C * X / Real.log X ^ A := by
  obtain ⟨C₁, hC₁⟩ := hSW A ((B : ℝ) + 1) (by exact_mod_cast hA) (by positivity)
  obtain ⟨K, hK0, hK⟩ := exists_log_pow_le_sqrt A
  set C₂ := max C₁ 0 with hC₂
  refine ⟨C₂ * 2 ^ A + 2 * K, max (Real.exp (2 ^ (B + 1))) 4, fun X hX Q hQ hQB c hc x hx0 hxX => ?_⟩
  have hX4 : 4 ≤ X := (le_max_right _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hlogX : (2 : ℝ) ^ (B + 1) ≤ Real.log X := by
    rw [← Real.log_exp (2 ^ (B + 1))]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_left _ _).trans hX)
  have hlogX1 : 1 ≤ Real.log X := le_trans (one_le_pow₀ (by norm_num)) hlogX
  have hlogX0 : 0 < Real.log X := by linarith
  have hLA : 0 < Real.log X ^ A := by positivity
  have hsq2 : 2 ≤ Real.sqrt X := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hX4
  have hφ : (1 : ℝ) ≤ Q.totient := by exact_mod_cast Nat.totient_pos.mpr hQ
  rcases le_or_gt (Real.sqrt X) x with hxs | hxs
  · -- large `x`: Siegel–Walfisz at `x`
    have hx2 : 2 ≤ x := hsq2.trans hxs
    have hx0' : 0 < x := by linarith
    have hlogx : Real.log X / 2 ≤ Real.log x := by
      have : Real.log (Real.sqrt X) = Real.log X / 2 := by
        rw [Real.log_sqrt hX0.le]
      rw [← this]; exact Real.log_le_log (by positivity) hxs
    have hlogx0 : 0 < Real.log x := by linarith
    have hlogxB : (2 : ℝ) ^ B ≤ Real.log x := by
      have : (2 : ℝ) ^ (B + 1) / 2 = 2 ^ B := by rw [pow_succ]; field_simp
      linarith
    have hQx : (Q : ℝ) ≤ Real.log x ^ ((B : ℝ) + 1) := by
      rw [show ((B : ℝ) + 1) = ((B + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      calc (Q : ℝ) ≤ Real.log X ^ B := hQB
        _ ≤ (2 * Real.log x) ^ B := pow_le_pow_left₀ hlogX0.le (by linarith) _
        _ = 2 ^ B * Real.log x ^ B := mul_pow _ _ _
        _ ≤ Real.log x * Real.log x ^ B := mul_le_mul_of_nonneg_right hlogxB (by positivity)
        _ = Real.log x ^ (B + 1) := by ring
    have h := hC₁ x Q c hx2 hQ hQx hc
    rw [Real.rpow_natCast] at h
    calc |psiRes Q c x - x / Q.totient| ≤ C₁ * x / Real.log x ^ A := h
      _ ≤ C₂ * x / Real.log x ^ A := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) hx0
      _ ≤ C₂ * X / (Real.log X / 2) ^ A := by
          apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hxX (le_max_right _ _))
            (by positivity) (pow_le_pow_left₀ (by positivity) hlogx _)
      _ = C₂ * 2 ^ A * X / Real.log X ^ A := by rw [div_pow]; field_simp
      _ ≤ (C₂ * 2 ^ A + 2 * K) * X / Real.log X ^ A := by
          apply div_le_div_of_nonneg_right _ hLA.le
          apply mul_le_mul_of_nonneg_right _ hX0.le
          have := hK0; linarith
  · -- small `x`: trivial bound
    have hs1 : 1 ≤ Real.sqrt X := by linarith
    have hps := psiRes_le c hxs.le hs1
    have hps0 := psiRes_nonneg c x
    have hlogs : Real.log (Real.sqrt X) ≤ Real.log X := by
      rw [Real.log_sqrt hX0.le]; linarith
    have hxq : 0 ≤ x / Q.totient := by positivity
    have hxq' : x / Q.totient ≤ Real.sqrt X := (div_le_self hx0 hφ).trans hxs.le
    have hbound : |psiRes Q c x - x / Q.totient| ≤ 2 * Real.sqrt X * Real.log X := by
      rw [abs_le]; constructor
      · nlinarith
      · have : psiRes Q c x ≤ Real.sqrt X * Real.log X :=
          hps.trans (mul_le_mul_of_nonneg_left hlogs (by positivity))
        nlinarith
    have hKX := hK X (by linarith)
    have hsqX : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX0.le
    rw [le_div_iff₀ hLA]
    calc |psiRes Q c x - x / Q.totient| * Real.log X ^ A
        ≤ 2 * Real.sqrt X * Real.log X * Real.log X ^ A :=
          mul_le_mul_of_nonneg_right hbound hLA.le
      _ = 2 * Real.sqrt X * Real.log X ^ (A + 1) := by ring
      _ ≤ 2 * Real.sqrt X * (K * Real.sqrt X) :=
          mul_le_mul_of_nonneg_left hKX (by positivity)
      _ = 2 * K * (Real.sqrt X * Real.sqrt X) := by ring
      _ = 2 * K * X := by rw [hsqX]
      _ ≤ (C₂ * 2 ^ A + 2 * K) * X := by
          apply mul_le_mul_of_nonneg_right _ hX0.le
          have : 0 ≤ C₂ * 2 ^ A := mul_nonneg (le_max_right _ _) (by positivity)
          linarith

/-- The prime powers `≤ N` divisible by a prime `p` carry total weight `≤ log N`. -/
theorem sum_vonMangoldt_dvd_le {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∑ n ∈ (Ioc 0 N).filter (p ∣ ·), vonMangoldt n ≤ Real.log N := by
  classical
  set L := Nat.log p N
  set T := (Icc 1 L).image (p ^ ·)
  have hsub : ((Ioc 0 N).filter (p ∣ ·)).filter (fun n => vonMangoldt n ≠ 0) ⊆ T := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := mem_filter.mp hn
    obtain ⟨hn3, hpn⟩ := mem_filter.mp hn1
    obtain ⟨hn0, hnN⟩ := mem_Ioc.mp hn3
    obtain ⟨r, k, hr, hk, rfl⟩ := (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp hn2)
    have hpr : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hpn)
    subst hpr
    refine mem_image.mpr ⟨k, mem_Icc.mpr ⟨hk, ?_⟩, rfl⟩
    exact Nat.le_log_of_pow_le hp.one_lt hnN
  rw [← sum_filter_ne_zero]
  refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => vonMangoldt_nonneg).trans ?_
  rw [sum_image (fun a _ b _ h => Nat.pow_right_injective hp.two_le h)]
  rw [sum_congr rfl (fun k hk => by
    rw [vonMangoldt_apply_pow (by have := (mem_Icc.mp hk).1; omega), vonMangoldt_apply_prime hp])]
  rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · simp [L, h0]
  · have hpow : p ^ L ≤ N := Nat.pow_log_le_self p hN.ne'
    have : (L : ℝ) * Real.log p = Real.log ((p ^ L : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
    rw [this]
    exact Real.log_le_log (by exact_mod_cast pow_pos hp.pos L) (by exact_mod_cast hpow)

end RamseyGoldbach
