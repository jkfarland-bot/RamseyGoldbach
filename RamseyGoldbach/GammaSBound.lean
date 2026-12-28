module

public import RamseyGoldbach.GammaSMain

@[expose] public section

/-!
# A certified numerical lower bound for `gammaS`

`gammaS = (9/10) min (Π(L₁)/32) (σ(L₁) c')` with `L₁ = 10¹⁶`. We prove `gammaS ≥ 1.017·10⁻⁶`
(`gammaS_ge`); the true value is about `3.4·10⁻⁶`.

* Primes up to `2¹⁷`: the products `∏ (1 − 1/l)`, `∏ (1 − 2/l)` are bounded below by the same
  products over the odd `l` with no odd divisor `3 ≤ d ≤ 363`, `d < l` (a superset of the primes).
  These are exact rationals `N₁/D`, `N₂/D` computed by `accQ`; the comparison with a decimal is
  checked by kernel evaluation (`decide +kernel`, no extra axioms).
* Primes in `(2¹⁷, L₁]`: Chebyshev's dyadic block bound `card_blk_le` (from `PiBound.lean`) gives
  `∑ 1/(l−1) ≤ 2 ∑_{k=17}^{53} 1/k` and `∑ 2/(l−2) ≤ 4.0001 ∑_{k=17}^{53} 1/k`.
-/

namespace RamseyGoldbach

open Finset

/-! ## The sieved products up to `2¹⁷` -/

/-- `n` has no divisor `d = K − 2f'` (`f' < f`) with `2 ≤ d < n`. -/
def nodivA (n K : ℕ) : ℕ → Bool
  | 0 => true
  | f + 1 => (Nat.ble (K - 2 * f) 1 || Nat.ble n (K - 2 * f) || n % (K - 2 * f) != 0) && nodivA n K f

theorem nodivA_of_prime {p : ℕ} (hp : p.Prime) (K f : ℕ) : nodivA p K f = true := by
  induction f with
  | zero => rfl
  | succ f ih =>
    rw [nodivA, ih, Bool.and_true]
    by_contra h
    simp only [Bool.or_eq_true, Nat.ble_eq, bne_iff_ne, ne_eq, not_or, not_le, not_not] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero h3) with e | e <;> omega

/-- Numerators `N₁ = ∏ (l−1)`, `N₂ = ∏ (l−2)` and denominator `D = ∏ l` over the odd
`3 ≤ l ≤ 2m+1` passing the test `nodivA l K f₀`. -/
def accQ (K f₀ o : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (1, 1, 1)
  | m + 1 => match accQ K f₀ o m with
    | (N₁, N₂, D) =>
      bif nodivA (2 * (o + m) + 3) K f₀ then
        (N₁ * (2 * (o + m) + 2), N₂ * (2 * (o + m) + 1), D * (2 * (o + m) + 3))
      else (N₁, N₂, D)

/-- `∏ (1 − a/l)` over the primes `2o+3 ≤ l ≤ 2(o+m)+2`. -/
noncomputable def PP (a : ℝ) (o m : ℕ) : ℝ :=
  ∏ l ∈ (Icc (2 * o + 3) (2 * (o + m) + 2)).filter Nat.Prime, (1 - a / (l : ℝ))

theorem PP_zero (a : ℝ) (o : ℕ) : PP a o 0 = 1 := by
  unfold PP
  rw [show (Icc (2 * o + 3) (2 * (o + 0) + 2)).filter Nat.Prime = ∅ from by
    ext l; simp only [mem_filter, mem_Icc, notMem_empty, iff_false]; omega]
  simp

theorem primes_key (o m l : ℕ) (hl : l.Prime) :
    (2 * o + 3 ≤ l ∧ l ≤ 2 * (o + (m + 1)) + 2) ↔
      l = 2 * (o + m) + 3 ∨ (2 * o + 3 ≤ l ∧ l ≤ 2 * (o + m) + 2) := by
  have : l ≠ 2 * (o + m) + 4 := fun e => by
    have := hl.even_iff.mp ⟨o + m + 2, by omega⟩
    omega
  omega

theorem PP_succ_prime (a : ℝ) {o m : ℕ} (hp : (2 * (o + m) + 3).Prime) :
    PP a o (m + 1) = (1 - a / ((2 * (o + m) + 3 : ℕ) : ℝ)) * PP a o m := by
  unfold PP
  rw [show (Icc (2 * o + 3) (2 * (o + (m + 1)) + 2)).filter Nat.Prime =
      insert (2 * (o + m) + 3) ((Icc (2 * o + 3) (2 * (o + m) + 2)).filter Nat.Prime) from by
    ext l
    simp only [mem_filter, mem_Icc, mem_insert]
    constructor
    · rintro ⟨h, hl⟩
      rcases (primes_key o m l hl).1 h with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, hl⟩
    · rintro (e | ⟨h, hl⟩)
      · subst e; exact ⟨by omega, hp⟩
      · exact ⟨by omega, hl⟩]
  rw [prod_insert (by simp only [mem_filter, mem_Icc]; omega)]

theorem PP_succ_not (a : ℝ) {o m : ℕ} (hp : ¬ (2 * (o + m) + 3).Prime) :
    PP a o (m + 1) = PP a o m := by
  unfold PP
  congr 1
  ext l
  simp only [mem_filter, mem_Icc]
  constructor
  · rintro ⟨h, hl⟩
    rcases (primes_key o m l hl).1 h with e | e
    · subst e; exact absurd hl hp
    · exact ⟨e, hl⟩
  · rintro ⟨h, hl⟩
    exact ⟨by omega, hl⟩

theorem PP_add (a : ℝ) (o m₁ m₂ : ℕ) : PP a o (m₁ + m₂) = PP a o m₁ * PP a (o + m₁) m₂ := by
  unfold PP
  rw [← prod_union]
  · congr 1
    ext l
    simp only [mem_filter, mem_Icc, mem_union]
    constructor
    · rintro ⟨h, hl⟩
      rcases le_or_gt l (2 * (o + m₁) + 2) with h' | h'
      · exact Or.inl ⟨⟨h.1, h'⟩, hl⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, hl⟩
    · rintro (⟨h, hl⟩ | ⟨h, hl⟩)
      · exact ⟨⟨h.1, by omega⟩, hl⟩
      · exact ⟨⟨by omega, by omega⟩, hl⟩
  · rw [disjoint_left]
    intro l h1 h2
    have := (mem_Icc.mp (mem_filter.mp h1).1).2
    have := (mem_Icc.mp (mem_filter.mp h2).1).1
    omega

theorem PP_chain {a : ℝ} {o m₁ m₂ : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h1 : x ≤ PP a o m₁)
    (h2 : y ≤ PP a (o + m₁) m₂) : x * y ≤ PP a o (m₁ + m₂) := by
  rw [PP_add]
  exact mul_le_mul h1 h2 hy (hx.trans h1)

theorem frac_step {N D n l : ℕ} {a P : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hn : (n : ℝ) / l = 1 - a / l) (h : (N : ℝ) / D ≤ P) :
    ((N * n : ℕ) : ℝ) / ((D * l : ℕ) : ℝ) ≤ (1 - a / (l : ℝ)) * P := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have e : ((N * n : ℕ) : ℝ) / ((D * l : ℕ) : ℝ) = (n : ℝ) / l * ((N : ℝ) / D) := by
    push_cast; field_simp
  rw [e, hn]
  exact mul_le_mul_of_nonneg_left h (by rw [← hn]; positivity)

theorem frac_step' {N D n l : ℕ} {P : ℝ} (hD : 0 < D) (hl : 0 < l) (hnl : n ≤ l)
    (h : (N : ℝ) / D ≤ P) : ((N * n : ℕ) : ℝ) / ((D * l : ℕ) : ℝ) ≤ P := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have e : ((N * n : ℕ) : ℝ) / ((D * l : ℕ) : ℝ) = (n : ℝ) / l * ((N : ℝ) / D) := by
    push_cast; field_simp
  have h1 : (n : ℝ) / l ≤ 1 := by rw [div_le_one hl']; exact_mod_cast hnl
  have h0 : (0 : ℝ) ≤ (N : ℝ) / D := by positivity
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right h1 h0]

/-- The sieved rational products are lower bounds for the prime products. -/
theorem accQ_le (K f₀ o m : ℕ) :
    0 < (accQ K f₀ o m).2.2 ∧
      ((accQ K f₀ o m).1 : ℝ) / (accQ K f₀ o m).2.2 ≤ PP 1 o m ∧
      ((accQ K f₀ o m).2.1 : ℝ) / (accQ K f₀ o m).2.2 ≤ PP 2 o m := by
  induction m with
  | zero => simp [accQ, PP_zero]
  | succ m ih =>
    obtain ⟨hD, h1, h2⟩ := ih
    revert hD h1 h2
    rw [accQ]
    generalize accQ K f₀ o m = r
    obtain ⟨N₁, N₂, D⟩ := r
    intro hD h1 h2
    dsimp only at hD h1 h2 ⊢
    have hl : 0 < 2 * (o + m) + 3 := by omega
    have e1 : ((2 * (o + m) + 2 : ℕ) : ℝ) / ((2 * (o + m) + 3 : ℕ) : ℝ) =
        1 - 1 / ((2 * (o + m) + 3 : ℕ) : ℝ) := by
      push_cast; field_simp; ring
    have e2 : ((2 * (o + m) + 1 : ℕ) : ℝ) / ((2 * (o + m) + 3 : ℕ) : ℝ) =
        1 - 2 / ((2 * (o + m) + 3 : ℕ) : ℝ) := by
      push_cast; field_simp; ring
    by_cases hp : (2 * (o + m) + 3).Prime
    · rw [nodivA_of_prime hp, Bool.cond_true, PP_succ_prime _ hp, PP_succ_prime _ hp]
      exact ⟨Nat.mul_pos hD hl, frac_step hD hl e1 h1, frac_step hD hl e2 h2⟩
    · rw [PP_succ_not _ hp, PP_succ_not _ hp]
      cases nodivA (2 * (o + m) + 3) K f₀
      · exact ⟨hD, h1, h2⟩
      · exact ⟨Nat.mul_pos hD hl, frac_step' hD hl (by omega) h1, frac_step' hD hl (by omega) h2⟩

/-- From a kernel-checked comparison to real lower bounds. -/
theorem PP_ge_of_cert {K f₀ o m s₁ s₂ T : ℕ} (hT : 0 < T)
    (h : (Nat.ble (s₁ * (accQ K f₀ o m).2.2) (T * (accQ K f₀ o m).1) &&
      Nat.ble (s₂ * (accQ K f₀ o m).2.2) (T * (accQ K f₀ o m).2.1)) = true) :
    (s₁ : ℝ) / T ≤ PP 1 o m ∧ (s₂ : ℝ) / T ≤ PP 2 o m := by
  obtain ⟨hD, h1, h2⟩ := accQ_le K f₀ o m
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h
  have hD' : (0 : ℝ) < (accQ K f₀ o m).2.2 := by exact_mod_cast hD
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hc1 : (s₁ : ℝ) * (accQ K f₀ o m).2.2 ≤ T * (accQ K f₀ o m).1 := by exact_mod_cast h.1
  have hc2 : (s₂ : ℝ) * (accQ K f₀ o m).2.2 ≤ T * (accQ K f₀ o m).2.1 := by exact_mod_cast h.2
  constructor
  · refine le_trans ?_ h1
    rw [div_le_div_iff₀ hT' hD']; linarith
  · refine le_trans ?_ h2
    rw [div_le_div_iff₀ hT' hD']; linarith

/-! Kernel computations (`decide +kernel`): the sieved products over consecutive ranges of odd `l`,
compared with 13-digit decimals. -/

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem accQ_cert0 :
    (Nat.ble (1156090563938 * (accQ 363 181 0 8192).2.2) (10000000000000 * (accQ 363 181 0 8192).1) &&
      Nat.ble (88234127782 * (accQ 363 181 0 8192).2.2) (10000000000000 * (accQ 363 181 0 8192).2.1)) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem accQ_cert1 :
    (Nat.ble (9338442977853 * (accQ 363 181 8192 8192).2.2) (10000000000000 * (accQ 363 181 8192 8192).1) &&
      Nat.ble (8720625355962 * (accQ 363 181 8192 8192).2.2) (10000000000000 * (accQ 363 181 8192 8192).2.1)) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem accQ_cert2 :
    (Nat.ble (9625396617867 * (accQ 363 181 16384 8192).2.2) (10000000000000 * (accQ 363 181 16384 8192).1) &&
      Nat.ble (9264817107712 * (accQ 363 181 16384 8192).2.2) (10000000000000 * (accQ 363 181 16384 8192).2.1)) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem accQ_cert3 :
    (Nat.ble (9740980430217 * (accQ 363 181 24576 8192).2.2) (10000000000000 * (accQ 363 181 24576 8192).1) &&
      Nat.ble (9488665564061 * (accQ 363 181 24576 8192).2.2) (10000000000000 * (accQ 363 181 24576 8192).2.1)) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem accQ_cert4 :
    (Nat.ble (9802266088490 * (accQ 363 181 32768 8192).2.2) (10000000000000 * (accQ 363 181 32768 8192).1) &&
      Nat.ble (9608439421785 * (accQ 363 181 32768 8192).2.2) (10000000000000 * (accQ 363 181 32768 8192).2.1)) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem accQ_cert5 :
    (Nat.ble (9842076792763 * (accQ 363 181 40960 8192).2.2) (10000000000000 * (accQ 363 181 40960 8192).1) &&
      Nat.ble (9686645838277 * (accQ 363 181 40960 8192).2.2) (10000000000000 * (accQ 363 181 40960 8192).2.1)) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem accQ_cert6 :
    (Nat.ble (9868320471491 * (accQ 363 181 49152 8192).2.2) (10000000000000 * (accQ 363 181 49152 8192).1) &&
      Nat.ble (9738373675105 * (accQ 363 181 49152 8192).2.2) (10000000000000 * (accQ 363 181 49152 8192).2.1)) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem accQ_cert7 :
    (Nat.ble (9886214658054 * (accQ 363 181 57344 8191).2.2) (10000000000000 * (accQ 363 181 57344 8191).1) &&
      Nat.ble (9773723113499 * (accQ 363 181 57344 8191).2.2) (10000000000000 * (accQ 363 181 57344 8191).2.1)) = true := by
  decide +kernel

theorem PP_one_ge : (952739 : ℝ) / 10000000 ≤ PP 1 0 65535 := by
  have b7 : ((9886214658054 : ℝ) / 10000000000000) ≤ PP 1 57344 8191 := (PP_ge_of_cert (by norm_num) accQ_cert7).1
  have b6 : ((9868320471491 : ℝ) / 10000000000000) * (((9886214658054 : ℝ) / 10000000000000)) ≤ PP 1 49152 16383 :=
    PP_chain (o := 49152) (m₁ := 8192) (m₂ := 8191) (by norm_num) (by norm_num)
      (PP_ge_of_cert (by norm_num) accQ_cert6).1 b7
  have b5 : ((9842076792763 : ℝ) / 10000000000000) * (((9868320471491 : ℝ) / 10000000000000) * (((9886214658054 : ℝ) / 10000000000000))) ≤ PP 1 40960 24575 :=
    PP_chain (o := 40960) (m₁ := 8192) (m₂ := 16383) (by norm_num) (by norm_num)
      (PP_ge_of_cert (by norm_num) accQ_cert5).1 b6
  have b4 : ((9802266088490 : ℝ) / 10000000000000) * (((9842076792763 : ℝ) / 10000000000000) * (((9868320471491 : ℝ) / 10000000000000) * (((9886214658054 : ℝ) / 10000000000000)))) ≤ PP 1 32768 32767 :=
    PP_chain (o := 32768) (m₁ := 8192) (m₂ := 24575) (by norm_num) (by norm_num)
      (PP_ge_of_cert (by norm_num) accQ_cert4).1 b5
  have b3 : ((9740980430217 : ℝ) / 10000000000000) * (((9802266088490 : ℝ) / 10000000000000) * (((9842076792763 : ℝ) / 10000000000000) * (((9868320471491 : ℝ) / 10000000000000) * (((9886214658054 : ℝ) / 10000000000000))))) ≤ PP 1 24576 40959 :=
    PP_chain (o := 24576) (m₁ := 8192) (m₂ := 32767) (by norm_num) (by norm_num)
      (PP_ge_of_cert (by norm_num) accQ_cert3).1 b4
  have b2 : ((9625396617867 : ℝ) / 10000000000000) * (((9740980430217 : ℝ) / 10000000000000) * (((9802266088490 : ℝ) / 10000000000000) * (((9842076792763 : ℝ) / 10000000000000) * (((9868320471491 : ℝ) / 10000000000000) * (((9886214658054 : ℝ) / 10000000000000)))))) ≤ PP 1 16384 49151 :=
    PP_chain (o := 16384) (m₁ := 8192) (m₂ := 40959) (by norm_num) (by norm_num)
      (PP_ge_of_cert (by norm_num) accQ_cert2).1 b3
  have b1 : ((9338442977853 : ℝ) / 10000000000000) * (((9625396617867 : ℝ) / 10000000000000) * (((9740980430217 : ℝ) / 10000000000000) * (((9802266088490 : ℝ) / 10000000000000) * (((9842076792763 : ℝ) / 10000000000000) * (((9868320471491 : ℝ) / 10000000000000) * (((9886214658054 : ℝ) / 10000000000000))))))) ≤ PP 1 8192 57343 :=
    PP_chain (o := 8192) (m₁ := 8192) (m₂ := 49151) (by norm_num) (by norm_num)
      (PP_ge_of_cert (by norm_num) accQ_cert1).1 b2
  have b0 : ((1156090563938 : ℝ) / 10000000000000) * (((9338442977853 : ℝ) / 10000000000000) * (((9625396617867 : ℝ) / 10000000000000) * (((9740980430217 : ℝ) / 10000000000000) * (((9802266088490 : ℝ) / 10000000000000) * (((9842076792763 : ℝ) / 10000000000000) * (((9868320471491 : ℝ) / 10000000000000) * (((9886214658054 : ℝ) / 10000000000000)))))))) ≤ PP 1 0 65535 :=
    PP_chain (o := 0) (m₁ := 8192) (m₂ := 57343) (by norm_num) (by norm_num)
      (PP_ge_of_cert (by norm_num) accQ_cert0).1 b1
  exact le_trans (by norm_num) b0

theorem PP_two_ge : (599237 : ℝ) / 100000000 ≤ PP 2 0 65535 := by
  have b7 : ((9773723113499 : ℝ) / 10000000000000) ≤ PP 2 57344 8191 := (PP_ge_of_cert (by norm_num) accQ_cert7).2
  have b6 : ((9738373675105 : ℝ) / 10000000000000) * (((9773723113499 : ℝ) / 10000000000000)) ≤ PP 2 49152 16383 :=
    PP_chain (o := 49152) (m₁ := 8192) (m₂ := 8191) (by norm_num) (by norm_num)
      (PP_ge_of_cert (by norm_num) accQ_cert6).2 b7
  have b5 : ((9686645838277 : ℝ) / 10000000000000) * (((9738373675105 : ℝ) / 10000000000000) * (((9773723113499 : ℝ) / 10000000000000))) ≤ PP 2 40960 24575 :=
    PP_chain (o := 40960) (m₁ := 8192) (m₂ := 16383) (by norm_num) (by norm_num)
      (PP_ge_of_cert (by norm_num) accQ_cert5).2 b6
  have b4 : ((9608439421785 : ℝ) / 10000000000000) * (((9686645838277 : ℝ) / 10000000000000) * (((9738373675105 : ℝ) / 10000000000000) * (((9773723113499 : ℝ) / 10000000000000)))) ≤ PP 2 32768 32767 :=
    PP_chain (o := 32768) (m₁ := 8192) (m₂ := 24575) (by norm_num) (by norm_num)
      (PP_ge_of_cert (by norm_num) accQ_cert4).2 b5
  have b3 : ((9488665564061 : ℝ) / 10000000000000) * (((9608439421785 : ℝ) / 10000000000000) * (((9686645838277 : ℝ) / 10000000000000) * (((9738373675105 : ℝ) / 10000000000000) * (((9773723113499 : ℝ) / 10000000000000))))) ≤ PP 2 24576 40959 :=
    PP_chain (o := 24576) (m₁ := 8192) (m₂ := 32767) (by norm_num) (by norm_num)
      (PP_ge_of_cert (by norm_num) accQ_cert3).2 b4
  have b2 : ((9264817107712 : ℝ) / 10000000000000) * (((9488665564061 : ℝ) / 10000000000000) * (((9608439421785 : ℝ) / 10000000000000) * (((9686645838277 : ℝ) / 10000000000000) * (((9738373675105 : ℝ) / 10000000000000) * (((9773723113499 : ℝ) / 10000000000000)))))) ≤ PP 2 16384 49151 :=
    PP_chain (o := 16384) (m₁ := 8192) (m₂ := 40959) (by norm_num) (by norm_num)
      (PP_ge_of_cert (by norm_num) accQ_cert2).2 b3
  have b1 : ((8720625355962 : ℝ) / 10000000000000) * (((9264817107712 : ℝ) / 10000000000000) * (((9488665564061 : ℝ) / 10000000000000) * (((9608439421785 : ℝ) / 10000000000000) * (((9686645838277 : ℝ) / 10000000000000) * (((9738373675105 : ℝ) / 10000000000000) * (((9773723113499 : ℝ) / 10000000000000))))))) ≤ PP 2 8192 57343 :=
    PP_chain (o := 8192) (m₁ := 8192) (m₂ := 49151) (by norm_num) (by norm_num)
      (PP_ge_of_cert (by norm_num) accQ_cert1).2 b2
  have b0 : ((88234127782 : ℝ) / 10000000000000) * (((8720625355962 : ℝ) / 10000000000000) * (((9264817107712 : ℝ) / 10000000000000) * (((9488665564061 : ℝ) / 10000000000000) * (((9608439421785 : ℝ) / 10000000000000) * (((9686645838277 : ℝ) / 10000000000000) * (((9738373675105 : ℝ) / 10000000000000) * (((9773723113499 : ℝ) / 10000000000000)))))))) ≤ PP 2 0 65535 :=
    PP_chain (o := 0) (m₁ := 8192) (m₂ := 57343) (by norm_num) (by norm_num)
      (PP_ge_of_cert (by norm_num) accQ_cert0).2 b1
  exact le_trans (by norm_num) b0

/-! ## The tail `(2¹⁷, L₁]` -/

theorem one_sub_ge_exp_gen {a l : ℝ} (ha : 0 ≤ a) (hl : a + 1 ≤ l) :
    Real.exp (-(a / (l - a))) ≤ 1 - a / l := by
  have h := Real.add_one_le_exp (a / (l - a))
  have hpos : 0 < l - a := by linarith
  have hl0 : 0 < l := by linarith
  have e : 1 - a / l = ((a / (l - a)) + 1)⁻¹ := by field_simp; ring
  rw [e, Real.exp_neg]
  exact inv_anti₀ (by positivity) h

/-- Dyadic decomposition of a sum over the primes in `(2^k₀, L]`, `L < 2⁵⁴`. -/
theorem tail_sum_le {L k₀ : ℕ} (hL : L < 2 ^ 54) (hk₀ : 1 ≤ k₀) {a c : ℝ} (ha0 : 0 ≤ a)
    (ha2 : a ≤ 2)
    (hblock : ∀ k, k₀ ≤ k → ∑ p ∈ blk (2 ^ k), a / ((p : ℝ) - a) ≤ c * (1 / (k : ℝ))) :
    ∑ l ∈ (Ioc (2 ^ k₀) L).filter Nat.Prime, a / ((l : ℝ) - a) ≤
      c * ∑ k ∈ (Icc k₀ 53 : Finset ℕ), 1 / (k : ℝ) := by
  have h2k : 2 ≤ 2 ^ k₀ := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k₀ := Nat.pow_le_pow_right (by norm_num) hk₀
  set S := (Ioc (2 ^ k₀) L).filter Nat.Prime
  have hmaps : ∀ p ∈ S, Nat.log 2 (p - 1) ∈ (Icc k₀ 53 : Finset ℕ) := fun p hp => by
    rw [mem_filter, mem_Ioc] at hp
    rw [mem_Icc]
    constructor
    · exact Nat.le_log_of_pow_le (by norm_num) (by omega)
    · have h1 : p - 1 < 2 ^ 54 := lt_of_le_of_lt (by omega) hL
      have := Nat.log_lt_of_lt_pow (by omega) h1
      omega
  rw [← sum_fiberwise_of_maps_to hmaps, mul_sum]
  calc _ ≤ ∑ k ∈ (Icc k₀ 53 : Finset ℕ), ∑ p ∈ blk (2 ^ k), a / ((p : ℝ) - a) := by
        refine sum_le_sum fun k hk => sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro p hp
          rw [mem_filter] at hp
          obtain ⟨hpS, rfl⟩ := hp
          rw [mem_filter, mem_Ioc] at hpS
          exact mem_blk_log (by omega) hpS.2
        · intro p hp _
          rw [blk, mem_filter, mem_Ioc] at hp
          rw [mem_Icc] at hk
          have : (2 : ℕ) ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          have : (3 : ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
          exact div_nonneg ha0 (by linarith)
    _ ≤ ∑ k ∈ (Icc k₀ 53 : Finset ℕ), c * (1 / (k : ℝ)) :=
        sum_le_sum fun k hk => hblock k (mem_Icc.mp hk).1

theorem card_blk_real {k : ℕ} (hk : 1 ≤ k) : ((blk (2 ^ k)).card : ℝ) ≤ 2 * 2 ^ k / k := by
  have hc' : (k : ℝ) * (blk (2 ^ k)).card ≤ 2 ^ (k + 1) := by exact_mod_cast card_blk_le k
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [le_div_iff₀ hkpos, mul_comm]; rw [pow_succ] at hc'; linarith

theorem block_one (k : ℕ) (hk : 1 ≤ k) :
    ∑ p ∈ blk (2 ^ k), 1 / ((p : ℝ) - 1) ≤ 2 * (1 / (k : ℝ)) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hx : (0 : ℝ) < 2 ^ k := by positivity
  have hs : ∑ p ∈ blk (2 ^ k), 1 / ((p : ℝ) - 1) ≤ (blk (2 ^ k)).card * (1 / 2 ^ k) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp => ?_
    rw [blk, mem_filter, mem_Ioc] at hp
    have : (2 : ℝ) ^ k + 1 ≤ p := by exact_mod_cast hp.1.1
    exact div_le_div_of_nonneg_left (by norm_num) hx (by linarith)
  calc _ ≤ _ := hs
    _ ≤ (2 * 2 ^ k / k) * (1 / 2 ^ k) :=
        mul_le_mul_of_nonneg_right (card_blk_real hk) (by positivity)
    _ = 2 * (1 / (k : ℝ)) := by field_simp

theorem block_two (k : ℕ) (hk : 17 ≤ k) :
    ∑ p ∈ blk (2 ^ k), 2 / ((p : ℝ) - 2) ≤ 40001 / 10000 * (1 / (k : ℝ)) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hx : (131072 : ℝ) ≤ 2 ^ k := by
    calc (131072 : ℝ) = 2 ^ 17 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hne : (2 : ℝ) ^ k - 1 ≠ 0 := by linarith
  calc _ ≤ _ := sum_blk_le k (by omega)
    _ ≤ (2 * 2 ^ k / k) * (2 / (2 ^ k - 1)) :=
        mul_le_mul_of_nonneg_right (card_blk_real (by omega)) (div_nonneg (by norm_num) (by linarith))
    _ = (4 * 2 ^ k / (2 ^ k - 1)) * (1 / (k : ℝ)) := by field_simp; ring
    _ ≤ 40001 / 10000 * (1 / (k : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [div_le_iff₀ (by linarith)]; linarith

theorem harmonic_tail17 : ∑ k ∈ Icc (17 : ℕ) 53, (1 : ℝ) / (k : ℝ) ≤ 117619 / 100000 := by
  have e : Icc (17 : ℕ) 53 = Ico 17 54 := by ext; simp; omega
  rw [e, sum_Ico_eq_sum_range]
  norm_num [sum_range_succ]

theorem exp_neg_ge_pow {x : ℝ} (n : ℕ) (hn : 0 < n) (hx : x ≤ n) :
    (1 - x / n) ^ n ≤ Real.exp (-x) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : 0 ≤ 1 - x / n := by rw [sub_nonneg, div_le_one hn']; exact hx
  have h1 : 1 - x / n ≤ Real.exp (-(x / n)) := by have := Real.add_one_le_exp (-(x / n)); linarith
  calc (1 - x / n) ^ n ≤ Real.exp (-(x / n)) ^ n := pow_le_pow_left₀ h0 h1 n
    _ = Real.exp (-x) := by rw [← Real.exp_natCast_mul]; congr 1; field_simp

theorem sq_step {a c y : ℝ} {n : ℕ} (ha : 0 ≤ a) (h : a ≤ y ^ n) (hc : c ≤ a * a) :
    c ≤ y ^ (2 * n) := by
  rw [two_mul, pow_add]
  exact hc.trans (mul_le_mul h h ha (ha.trans h))

theorem pow_cert_one : (18977 : ℝ) / 200000 ≤ ((51082381 : ℝ) / 51200000) ^ 1024 := by
  have h0 : ((51082381 : ℝ) / 51200000) ≤ ((51082381 : ℝ) / 51200000) ^ 1 := by rw [pow_one]
  have h1 : ((199082157030423 : ℝ) / 200000000000000) ≤ ((51082381 : ℝ) / 51200000) ^ 2 :=
    sq_step (n := 1) (a := ((51082381 : ℝ) / 51200000)) (by norm_num) h0 (by norm_num)
  have h2 : ((19816852623943 : ℝ) / 20000000000000) ≤ ((51082381 : ℝ) / 51200000) ^ 4 :=
    sq_step (n := 2) (a := ((199082157030423 : ℝ) / 200000000000000)) (by norm_num) h1 (by norm_num)
  have h3 : ((981769119797691 : ℝ) / 1000000000000000) ≤ ((51082381 : ℝ) / 51200000) ^ 8 :=
    sq_step (n := 4) (a := ((19816852623943 : ℝ) / 20000000000000)) (by norm_num) h2 (by norm_num)
  have h4 : ((240967651147083 : ℝ) / 250000000000000) ≤ ((51082381 : ℝ) / 51200000) ^ 16 :=
    sq_step (n := 8) (a := ((981769119797691 : ℝ) / 1000000000000000)) (by norm_num) h3 (by norm_num)
  have h5 : ((232261635597369 : ℝ) / 250000000000000) ≤ ((51082381 : ℝ) / 51200000) ^ 32 :=
    sq_step (n := 16) (a := ((240967651147083 : ℝ) / 250000000000000)) (by norm_num) h4 (by norm_num)
  have h6 : ((10789093474073 : ℝ) / 12500000000000) ≤ ((51082381 : ℝ) / 51200000) ^ 64 :=
    sq_step (n := 32) (a := ((232261635597369 : ℝ) / 250000000000000)) (by norm_num) h5 (by norm_num)
  have h7 : ((744989043150621 : ℝ) / 1000000000000000) ≤ ((51082381 : ℝ) / 51200000) ^ 128 :=
    sq_step (n := 64) (a := ((10789093474073 : ℝ) / 12500000000000)) (by norm_num) h6 (by norm_num)
  have h8 : ((555008674414477 : ℝ) / 1000000000000000) ≤ ((51082381 : ℝ) / 51200000) ^ 256 :=
    sq_step (n := 128) (a := ((744989043150621 : ℝ) / 1000000000000000)) (by norm_num) h7 (by norm_num)
  have h9 : ((154017314337657 : ℝ) / 500000000000000) ≤ ((51082381 : ℝ) / 51200000) ^ 512 :=
    sq_step (n := 256) (a := ((555008674414477 : ℝ) / 1000000000000000)) (by norm_num) h8 (by norm_num)
  have h10 : ((47442666231569 : ℝ) / 500000000000000) ≤ ((51082381 : ℝ) / 51200000) ^ 1024 :=
    sq_step (n := 512) (a := ((154017314337657 : ℝ) / 500000000000000)) (by norm_num) h9 (by norm_num)
  exact le_trans (by norm_num) h10

theorem pow_cert_two : (44767 : ℝ) / 5000000 ≤ ((1019295122381 : ℝ) / 1024000000000) ^ 1024 := by
  have h0 : ((1019295122381 : ℝ) / 1024000000000) ≤ ((1019295122381 : ℝ) / 1024000000000) ^ 1 := by rw [pow_one]
  have h1 : ((247707974078583 : ℝ) / 250000000000000) ≤ ((1019295122381 : ℝ) / 1024000000000) ^ 2 :=
    sq_step (n := 1) (a := ((1019295122381 : ℝ) / 1024000000000)) (by norm_num) h0 (by norm_num)
  have h2 : ((196349569350771 : ℝ) / 200000000000000) ≤ ((1019295122381 : ℝ) / 1024000000000) ^ 4 :=
    sq_step (n := 2) (a := ((247707974078583 : ℝ) / 250000000000000)) (by norm_num) h1 (by norm_num)
  have h3 : ((96382883460583 : ℝ) / 100000000000000) ≤ ((1019295122381 : ℝ) / 1024000000000) ^ 8 :=
    sq_step (n := 4) (a := ((196349569350771 : ℝ) / 200000000000000)) (by norm_num) h2 (by norm_num)
  have h4 : ((29030188200551 : ℝ) / 31250000000000) ≤ ((1019295122381 : ℝ) / 1024000000000) ^ 16 :=
    sq_step (n := 8) (a := ((96382883460583 : ℝ) / 100000000000000)) (by norm_num) h3 (by norm_num)
  have h5 : ((215744467701609 : ℝ) / 250000000000000) ≤ ((1019295122381 : ℝ) / 1024000000000) ^ 32 :=
    sq_step (n := 16) (a := ((29030188200551 : ℝ) / 31250000000000)) (by norm_num) h4 (by norm_num)
  have h6 : ((744730805501609 : ℝ) / 1000000000000000) ≤ ((1019295122381 : ℝ) / 1024000000000) ^ 64 :=
    sq_step (n := 32) (a := ((215744467701609 : ℝ) / 250000000000000)) (by norm_num) h5 (by norm_num)
  have h7 : ((22184958906523 : ℝ) / 40000000000000) ≤ ((1019295122381 : ℝ) / 1024000000000) ^ 128 :=
    sq_step (n := 64) (a := ((744730805501609 : ℝ) / 1000000000000000)) (by norm_num) h6 (by norm_num)
  have h8 : ((307607751052571 : ℝ) / 1000000000000000) ≤ ((1019295122381 : ℝ) / 1024000000000) ^ 256 :=
    sq_step (n := 128) (a := ((22184958906523 : ℝ) / 40000000000000)) (by norm_num) h7 (by norm_num)
  have h9 : ((4731126425381 : ℝ) / 50000000000000) ≤ ((1019295122381 : ℝ) / 1024000000000) ^ 512 :=
    sq_step (n := 256) (a := ((307607751052571 : ℝ) / 1000000000000000)) (by norm_num) h8 (by norm_num)
  have h10 : ((358136916047 : ℝ) / 40000000000000) ≤ ((1019295122381 : ℝ) / 1024000000000) ^ 1024 :=
    sq_step (n := 512) (a := ((4731126425381 : ℝ) / 50000000000000)) (by norm_num) h9 (by norm_num)
  exact le_trans (by norm_num) h10

theorem primes_split (L : ℕ) (hL : 2 ^ 17 ≤ L) :
    (Icc 3 L).filter Nat.Prime =
      (Icc 3 (2 * 65535 + 2)).filter Nat.Prime ∪ (Ioc (2 ^ 17) L).filter Nat.Prime ∧
    Disjoint ((Icc 3 (2 * 65535 + 2)).filter Nat.Prime) ((Ioc (2 ^ 17) L).filter Nat.Prime) := by
  have e : 2 * 65535 + 2 = 2 ^ 17 := by norm_num
  rw [e]
  constructor
  · ext l; simp only [mem_filter, mem_union, mem_Icc, mem_Ioc]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      rcases le_or_gt l (2 ^ 17) with h | h
      · exact Or.inl ⟨⟨h1, h⟩, hp⟩
      · exact Or.inr ⟨⟨h, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, by omega⟩, hp⟩
      · exact ⟨⟨by omega, h2⟩, hp⟩
  · rw [disjoint_left]
    intro l h1 h2
    have := (mem_Icc.mp (mem_filter.mp h1).1).2
    have := (mem_Ioc.mp (mem_filter.mp h2).1).1
    omega

/-- The tail product: `∏_{2¹⁷ < l ≤ L₁ prime} (1 − a/l) ≥ exp(−c·H)`. -/
theorem tail_prod_ge {a c : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2)
    (hblock : ∀ k : ℕ, 17 ≤ k → ∑ p ∈ blk (2 ^ k), a / ((p : ℝ) - a) ≤ c * (1 / (k : ℝ)))
    (hc : 0 ≤ c) :
    Real.exp (-(c * (117619 / 100000))) ≤
      ∏ l ∈ (Ioc (2 ^ 17) L1).filter Nat.Prime, (1 - a / (l : ℝ)) := by
  have hs := tail_sum_le (L := L1) (k₀ := 17) (by norm_num [L1]) (by norm_num) ha0 ha2 hblock
  have hh := mul_le_mul_of_nonneg_left harmonic_tail17 hc
  calc Real.exp (-(c * (117619 / 100000)))
      ≤ Real.exp (-(∑ l ∈ (Ioc (2 ^ 17) L1).filter Nat.Prime, a / ((l : ℝ) - a))) :=
        Real.exp_le_exp.mpr (by linarith)
    _ ≤ _ := by
        rw [← sum_neg_distrib, Real.exp_sum]
        refine prod_le_prod₀ (fun l _ => (Real.exp_pos _).le) fun l hl => ?_
        rw [mem_filter, mem_Ioc] at hl
        have h17 : 131073 ≤ l := by have := hl.1.1; norm_num at this; omega
        have h17' : (131073 : ℝ) ≤ l := by exact_mod_cast h17
        exact one_sub_ge_exp_gen ha0 (by linarith)

/-! ## The bounds -/

/-- **`σ(L₁) ≥ 0.00452`** (true value `0.01524`). -/
theorem SigL_L1_ge : (452 : ℝ) / 100000 ≤ SigL L1 := by
  obtain ⟨hU, hD⟩ := primes_split L1 (by norm_num [L1])
  unfold SigL
  rw [hU, prod_union hD]
  have h1 : (952739 : ℝ) / 10000000 ≤
      ∏ l ∈ (Icc 3 (2 * 65535 + 2)).filter Nat.Prime, (1 - 1 / (l : ℝ)) := PP_one_ge
  have h2 := tail_prod_ge (a := 1) (c := 2) (by norm_num) (by norm_num)
    (fun k hk => block_one k (by omega)) (by norm_num)
  have h3 := exp_neg_ge_pow (x := 2 * (117619 / 100000)) 1024 (by norm_num) (by norm_num)
  have h4 : (18977 : ℝ) / 200000 ≤ (1 - 2 * (117619 / 100000) / ((1024 : ℕ) : ℝ)) ^ 1024 := by
    rw [show (1 - 2 * (117619 / 100000) / ((1024 : ℕ) : ℝ)) = (51082381 : ℝ) / 51200000 by norm_num]
    exact pow_cert_one
  have h5 : (18977 : ℝ) / 200000 ≤
      ∏ l ∈ (Ioc (2 ^ 17) L1).filter Nat.Prime, (1 - 1 / (l : ℝ)) := h4.trans (h3.trans h2)
  have h6 := mul_le_mul h1 h5 (by norm_num) (le_trans (by norm_num) h1)
  calc (452 : ℝ) / 100000 ≤ 1 / 2 * (952739 / 10000000 * (18977 / 200000)) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by norm_num)

/-- **`Π(L₁) ≥ 5.365·10⁻⁵`** (true value `6.1·10⁻⁴`). -/
theorem PiL_L1_ge' : (5365 : ℝ) / 100000000 ≤ PiL L1 := by
  obtain ⟨hU, hD⟩ := primes_split L1 (by norm_num [L1])
  unfold PiL
  rw [hU, prod_union hD]
  have h1 : (599237 : ℝ) / 100000000 ≤
      ∏ l ∈ (Icc 3 (2 * 65535 + 2)).filter Nat.Prime, (1 - 2 / (l : ℝ)) := PP_two_ge
  have h2 := tail_prod_ge (a := 2) (c := 40001 / 10000) (by norm_num) (by norm_num)
    block_two (by norm_num)
  have h3 := exp_neg_ge_pow (x := 40001 / 10000 * (117619 / 100000)) 1024 (by norm_num)
    (by norm_num)
  have h4 : (44767 : ℝ) / 5000000 ≤
      (1 - 40001 / 10000 * (117619 / 100000) / ((1024 : ℕ) : ℝ)) ^ 1024 := by
    rw [show (1 - 40001 / 10000 * (117619 / 100000) / ((1024 : ℕ) : ℝ)) = (1019295122381 : ℝ) / 1024000000000 by norm_num]
    exact pow_cert_two
  have h5 : (44767 : ℝ) / 5000000 ≤
      ∏ l ∈ (Ioc (2 ^ 17) L1).filter Nat.Prime, (1 - 2 / (l : ℝ)) := h4.trans (h3.trans h2)
  have h6 := mul_le_mul h1 h5 (by norm_num) (le_trans (by norm_num) h1)
  calc (5365 : ℝ) / 100000000 ≤ 599237 / 100000000 * (44767 / 5000000) := by norm_num
    _ ≤ _ := h6

/-- **`G₀ ≥ 1.13·10⁻⁶`.** -/
theorem G0_ge' : (113 : ℝ) / 100000000 ≤ G0 := by
  have h1 := SigL_L1_ge
  have h2 := PiL_L1_ge'
  unfold G0 cPrime
  rw [le_min_iff]
  constructor <;> norm_num <;> linarith

/-- **The certified size of the gain: `gammaS ≥ 1.017·10⁻⁶`.** -/
theorem gammaS_ge : (1017 : ℝ) / 1000000000 ≤ gammaS := by
  have := G0_ge'
  unfold gammaS
  linarith

/-- `gammaS ≥ 10⁻⁶`. -/
theorem gammaS_ge_millionth : (1 : ℝ) / 1000000 ≤ gammaS := le_trans (by norm_num) gammaS_ge

/-- **The three-colour Ramsey–Goldbach theorem with an explicit numerical gain**:
`θ₃ ≥ 1/3 + 1.017·10⁻⁶`, unconditionally. -/
theorem mainTheorem_explicit : MainTheorem (1017 / 1000000000) :=
  TR.mainTheorem_mono gammaS_ge mainTheorem_gammaS

/-- `θ₃ ≥ 1/3 + 10⁻⁶`, unconditionally. -/
theorem mainTheorem_millionth : MainTheorem (1 / 1000000) :=
  TR.mainTheorem_mono gammaS_ge_millionth mainTheorem_gammaS

end RamseyGoldbach
