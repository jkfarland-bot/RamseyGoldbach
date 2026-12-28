/-
Lemma P on the major arcs from the Siegel–Walfisz theorem.

`SWBound` is the Siegel–Walfisz theorem with a logarithmic saving, word for word Tau Ceti's
`TauCeti.SiegelWalfiszBound` (with `psiRes` = Tau Ceti's `psiAP`).
-/
module

public import RamseyGoldbach.LemmaPAbel

@[expose] public section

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

/-- The weight of the residue class `s` in the model: `κ_s = Wq/φ(Wq)` if `(Ws + b, q) = 1`, else `0`. -/
noncomputable def kappaRes (W b q s : ℕ) : ℝ :=
  if Nat.Coprime (W * s + b) q then ((W * q : ℕ) : ℝ) / (W * q).totient else 0

theorem kappaRes_nonneg (W b q s : ℕ) : 0 ≤ kappaRes W b q s := by
  unfold kappaRes; split_ifs <;> positivity

theorem kappaRes_le {W b q s : ℕ} (hWq : 0 < W * q) : kappaRes W b q s ≤ W * q := by
  unfold kappaRes
  split_ifs
  · have h1 : (1 : ℝ) ≤ (W * q).totient := by exact_mod_cast Nat.totient_pos.mpr hWq
    push_cast
    exact div_le_self (by positivity) h1
  · positivity

/-- **One residue class against its model.** With `E` the Siegel–Walfisz error at scale `X`, the partial
sums of `1_{m ≡ s}(Λ(Wm + b) − κ_s)` up to `k ≤ n` are at most `E + 2Wq + log X`. -/
theorem abs_partial_res_le {W b q s n : ℕ} {X E : ℝ} (hW : 0 < W) (hb1 : 1 ≤ b) (hbW : b < W)
    (hbcop : Nat.Coprime b W) (hq : 0 < q) (hs : s < q) (hX : 1 ≤ X)
    (hnX : ((W * n + b - W : ℕ) : ℝ) ≤ X) (hE0 : 0 ≤ E)
    (hE : ∀ x : ℝ, 0 ≤ x → x ≤ X → Nat.Coprime (W * s + b) q →
      |psiRes (W * q) ((W * s + b : ℕ) : ZMod (W * q)) x - x / (W * q).totient| ≤ E) (k : ℕ) (hk : k ≤ n) :
    |∑ m ∈ (range k).filter (fun m => m % q = s), (vonMangoldt (W * m + b) - kappaRes W b q s)| ≤
      E + 2 * (W * q) + Real.log X := by
  have hWq : 0 < W * q := Nat.mul_pos hW hq
  rw [sum_sub_distrib, sum_res_eq_psiRes hW hb1 hbW hq hs, sum_const, nsmul_eq_mul]
  set x : ℝ := ((W * k + b - W : ℕ) : ℝ) with hxdef
  have hxX : x ≤ X := by
    rw [hxdef]
    refine le_trans ?_ hnX
    exact_mod_cast Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_left W hk) b) W
  have hx0 : 0 ≤ x := Nat.cast_nonneg _
  have hlog0 : 0 ≤ Real.log X := Real.log_nonneg hX
  set N := ((range k).filter (fun m => m % q = s)).card
  have hN := abs_card_mod_sub_le hq hs k
  by_cases hcop : Nat.Coprime (W * s + b) q
  · have hκ : kappaRes W b q s = ((W * q : ℕ) : ℝ) / (W * q).totient := by
      unfold kappaRes; rw [if_pos hcop]
    have hE' := hE x hx0 hxX hcop
    have hφ : (1 : ℝ) ≤ (W * q).totient := by exact_mod_cast Nat.totient_pos.mpr hWq
    have hφ0 : (0 : ℝ) < (W * q).totient := by linarith
    -- `|x − Wq N| ≤ Wq + W`
    have hxN : |x - ((W * q : ℕ) : ℝ) * N| ≤ 2 * (W * q) := by
      have hxk : x = (W : ℝ) * k + b - W ∨ x = 0 := by
        rcases Nat.eq_zero_or_pos k with h0 | hk0
        · right; rw [hxdef, h0]; simp; omega
        · left; rw [hxdef]
          have : W ≤ W * k + b := by nlinarith
          rw [Nat.cast_sub this]; push_cast; ring
      have hqr : (0 : ℝ) < q := by exact_mod_cast hq
      have hN' : |(N : ℝ) * q - k| ≤ q := by
        have : (N : ℝ) * q - k = q * ((N : ℝ) - k / q) := by field_simp
        rw [this, abs_mul, abs_of_pos hqr]
        exact mul_le_of_le_one_right hqr.le hN
      have hWr : (0 : ℝ) < W := by exact_mod_cast hW
      have hbr : (b : ℝ) < W := by exact_mod_cast hbW
      have hb0 : (0 : ℝ) ≤ b := by positivity
      have hWq1 : (W : ℝ) ≤ W * q := by
        have : (1 : ℝ) ≤ q := by exact_mod_cast hq
        nlinarith
      push_cast
      rcases hxk with hx | hx
      · rw [hx]
        have : (W : ℝ) * k + b - W - W * q * N = -(W * ((N : ℝ) * q - k)) + (b - W) := by ring
        rw [this]
        have h1 : |-(W * ((N : ℝ) * q - k))| ≤ W * q := by
          rw [abs_neg, abs_mul, abs_of_pos hWr]; exact mul_le_mul_of_nonneg_left hN' hWr.le
        have h2 : |(b : ℝ) - W| ≤ W := by rw [abs_le]; constructor <;> linarith
        calc _ ≤ |-(W * ((N : ℝ) * q - k))| + |(b : ℝ) - W| := abs_add_le _ _
          _ ≤ 2 * (W * q) := by linarith
      · rw [hx]
        -- here `k = 0` or `W k + b < W`, so `k = 0` and `N = 0`
        have hk0 : k = 0 := by
          by_contra hk0
          have hkp : 0 < k := Nat.pos_of_ne_zero hk0
          have h' : ((W * k + b - W : ℕ) : ℝ) = 0 := by rw [← hxdef]; exact hx
          have hWk : W ≤ W * k := Nat.le_mul_of_pos_right W hkp
          have h'' : W * k + b - W = 0 := by exact_mod_cast h'
          omega
        have : N = 0 := by simp [N, hk0]
        rw [this]; simp; positivity
    rw [hκ]
    have hsplit : psiRes (W * q) ((W * s + b : ℕ) : ZMod (W * q)) x - (N : ℝ) * (((W * q : ℕ) : ℝ) / (W * q).totient) =
        (psiRes (W * q) ((W * s + b : ℕ) : ZMod (W * q)) x - x / (W * q).totient) +
          (x - ((W * q : ℕ) : ℝ) * N) / (W * q).totient := by
      field_simp; ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    have h3 : |(x - ((W * q : ℕ) : ℝ) * N) / (W * q).totient| ≤ 2 * (W * q) := by
      rw [abs_div, abs_of_pos hφ0]
      exact (div_le_self (abs_nonneg _) hφ).trans hxN
    linarith
  · -- non-unit class: only powers of a prime `p ∣ (Ws + b, q)` contribute
    have hκ : kappaRes W b q s = 0 := by unfold kappaRes; rw [if_neg hcop]
    rw [hκ, mul_zero, sub_zero]
    obtain ⟨p, hp, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
    have hpsi0 := psiRes_nonneg ((W * s + b : ℕ) : ZMod (W * q)) x
    rw [abs_of_nonneg hpsi0]
    have hle : psiRes (W * q) ((W * s + b : ℕ) : ZMod (W * q)) x ≤ Real.log X := by
      unfold psiRes
      refine le_trans ?_ ((sum_vonMangoldt_dvd_le hp ⌊x⌋₊).trans ?_)
      · apply sum_le_sum_of_subset_of_nonneg _ fun _ _ _ => vonMangoldt_nonneg
        intro m hm
        obtain ⟨hm1, hm2⟩ := mem_filter.mp hm
        refine mem_filter.mpr ⟨hm1, ?_⟩
        rw [ZMod.natCast_eq_natCast_iff'] at hm2
        have h1 : (p : ℕ) ∣ W * q := dvd_mul_of_dvd_right hpd.2 W
        have h2 : m % p = (W * s + b) % p := by
          rw [← Nat.mod_mod_of_dvd m h1, hm2, Nat.mod_mod_of_dvd _ h1]
        exact Nat.dvd_of_mod_eq_zero (h2.trans (Nat.mod_eq_zero_of_dvd hpd.1))
      · rcases Nat.eq_zero_or_pos ⌊x⌋₊ with h0 | hpos
        · rw [h0]; simp; exact hlog0
        · exact Real.log_le_log (by exact_mod_cast hpos) ((Nat.floor_le hx0).trans hxX)
    have hWq0 : (0 : ℝ) ≤ W * q := by positivity
    linarith

end RamseyGoldbach
