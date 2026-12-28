module

public import RamseyGoldbach.LemmaPTauCeti
public import RamseyGoldbach.LemmaPProof
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.PrimeNumberTheorem.Uniform
public import TauCeti.NumberTheory.Chebyshev.DeLaValleePoussin
public import TauCeti.NumberTheory.Chebyshev.CharacterExpansion

@[expose] public section

/-!
# The Siegel–Walfisz theorem

We prove `SWBound` (Davenport, *Multiplicative Number Theory*, ch. 22) from two results of
Tau Ceti:

* `TauCeti.character_psi_le`: for every nonprincipal Dirichlet character `χ` mod `q` and
  `x ≥ 3`, `‖∑_{n ≤ x} χ(n) Λ(n)‖ ≤ C x (log q)^4 exp(-c log x / (√(log x) + log q))`, with `c, C`
  independent of `χ` and `q`. This is the exception-free form of Iwaniec–Kowalski,
  Theorem 5.27: Tau Ceti's zero-free region has no exceptional zero, by its unconditional
  exclusion of Landau–Siegel zeros.
* `Chebyshev.exists_abs_psi_sub_le_mul_exp_neg_mul_sqrt_log`: the prime number theorem with
  de la Vallée Poussin's error term.

Orthogonality of characters (`Chebyshev.psiAP_eq_sum_char`) gives
`|ψ(x; q, a) - x/φ(q)| ≤ |ψ(x) - x| + ω(q) log x + max_{χ ≠ 1} |ψ(x, χ)|` for `a` a unit
(`abs_psiRes_sub_le`). For `q ≤ (log x)^B` we have `log q ≤ √(log x)` for large `x`, so each
term is `O(x exp(-c' √(log x)))`, which beats every power of `log x`.

## Main results

* `swBound : SWBound`.
* `lemmaP : LemmaP` and `targetR_unconditional : MainTheorem gammaR`.
-/

namespace RamseyGoldbach

open Finset Real ArithmeticFunction Filter
open scoped ComplexConjugate

/-- The principal character mod `q` sees the primes not dividing `q`: its twisted Chebyshev sum
differs from `ψ(x)` by at most `ω(q) log x`. -/
theorem norm_sum_one_sub_psi_le (q : ℕ) [NeZero q] (x : ℝ) :
    ‖(∑ n ∈ Ioc 0 ⌊x⌋₊, (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) - (Chebyshev.psi x : ℂ)‖ ≤
      #q.primeFactors * Real.log (max x 1) := by
  have h := DirichletCharacter.norm_sum_mul_vonMangoldt_changeLevel_sub_le
    (1 : DirichletCharacter ℂ 1) (one_dvd q) x
  rw [DirichletCharacter.changeLevel_one] at h
  have h1 : ∀ n : ℕ, (1 : DirichletCharacter ℂ 1) n = 1 := fun n =>
    MulChar.one_apply (isUnit_of_subsingleton _)
  simp only [h1, one_mul] at h
  simpa [Chebyshev.psi] using h

/-- **Orthogonality.** For a unit `a` mod `q`, the error in the prime number theorem for the
progression `a mod q` is at most the error for all integers, plus `ω(q) log x`, plus any bound `M`
for the twisted sums of the nonprincipal characters. -/
theorem abs_psiRes_sub_le {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) (x : ℝ) {M : ℝ}
    (hM0 : 0 ≤ M)
    (hM : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖∑ n ∈ Ioc 0 ⌊x⌋₊, χ n * (Λ n : ℂ)‖ ≤ M) :
    |psiRes q a x - x / q.totient| ≤
      |Chebyshev.psi x - x| + #q.primeFactors * Real.log (max x 1) + M := by
  classical
  set S : DirichletCharacter ℂ q → ℂ := fun χ => ∑ n ∈ Ioc 0 ⌊x⌋₊, χ n * (Λ n : ℂ) with hS
  have hφ1 : (1 : ℝ) ≤ q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hφ0 : (0 : ℝ) < q.totient := by linarith
  have hcard : (Fintype.card (DirichletCharacter ℂ q) : ℝ) = q.totient := by
    rw [← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
  have hexp : (psiRes q a x : ℂ) = (q.totient : ℂ)⁻¹ * ∑ χ, conj (χ a) * S χ := by
    have h := Chebyshev.psiAP_eq_sum_char ha x
    rw [Chebyshev.psiAP_def] at h
    exact h
  have h1a : conj ((1 : DirichletCharacter ℂ q) a) = 1 := by
    rw [MulChar.one_apply ha, map_one]
  set R : ℂ := ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), conj (χ a) * S χ with hR
  have hsplit : ∑ χ, conj (χ a) * S χ = S 1 + R := by
    rw [hR, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q)), h1a,
      one_mul]
  have hRle : ‖R‖ ≤ q.totient * M := by
    calc ‖R‖ ≤ ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), ‖conj (χ a) * S χ‖ :=
          norm_sum_le _ _
      _ ≤ ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), M := by
          refine Finset.sum_le_sum fun χ hχ => ?_
          rw [norm_mul, Complex.norm_conj]
          have hχ1 : χ ≠ 1 := Finset.ne_of_mem_erase hχ
          calc ‖χ a‖ * ‖S χ‖ ≤ 1 * M :=
                mul_le_mul (χ.norm_le_one a) (hM χ hχ1) (norm_nonneg _) zero_le_one
            _ = M := one_mul M
      _ = (#(univ.erase (1 : DirichletCharacter ℂ q)) : ℝ) * M := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card (DirichletCharacter ℂ q) : ℝ) * M := by
          gcongr
          exact_mod_cast (Finset.card_le_card (Finset.erase_subset _ _)).trans_eq
            Finset.card_univ
      _ = q.totient * M := by rw [hcard]
  have h1 : ‖S 1 - (x : ℂ)‖ ≤ |Chebyshev.psi x - x| + #q.primeFactors * Real.log (max x 1) := by
    have hp := norm_sum_one_sub_psi_le q x
    calc ‖S 1 - (x : ℂ)‖ = ‖(S 1 - (Chebyshev.psi x : ℂ)) + ((Chebyshev.psi x - x : ℝ) : ℂ)‖ := by
          push_cast; ring_nf
      _ ≤ ‖S 1 - (Chebyshev.psi x : ℂ)‖ + ‖((Chebyshev.psi x - x : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ #q.primeFactors * Real.log (max x 1) + |Chebyshev.psi x - x| := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact add_le_add hp le_rfl
      _ = _ := add_comm _ _
  have hkey : ((psiRes q a x - x / q.totient : ℝ) : ℂ) =
      (q.totient : ℂ)⁻¹ * ((S 1 - (x : ℂ)) + R) := by
    have hφc : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hφ0.ne'
    rw [Complex.ofReal_sub, hexp, hsplit, Complex.ofReal_div, Complex.ofReal_natCast]
    field_simp
    ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hkey, norm_mul, norm_inv, Complex.norm_natCast]
  set E : ℝ := |Chebyshev.psi x - x| + #q.primeFactors * Real.log (max x 1)
  have hE0 : 0 ≤ E := by
    have : 0 ≤ Real.log (max x 1) := Real.log_nonneg (le_max_right _ _)
    positivity
  calc (q.totient : ℝ)⁻¹ * ‖S 1 - (x : ℂ) + R‖
      ≤ (q.totient : ℝ)⁻¹ * (E + q.totient * M) := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add h1 hRle)
    _ = E / q.totient + M := by field_simp
    _ ≤ E + M := by
        gcongr
        exact div_le_self hE0 hφ1

set_option maxHeartbeats 1000000 in
/-- **Siegel–Walfisz**, natural exponents. -/
theorem swBound_nat (A B : ℕ) : ∃ C : ℝ, ∀ (x : ℝ) (q : ℕ) (a : ZMod q),
    2 ≤ x → 1 ≤ q → (q : ℝ) ≤ Real.log x ^ B → IsUnit a →
      |psiRes q a x - x / q.totient| ≤ C * x / Real.log x ^ A := by
  obtain ⟨c₁, hc₁, C₁, hC₁⟩ := Chebyshev.exists_abs_psi_sub_le_mul_exp_neg_mul_sqrt_log
  obtain ⟨c₂, hc₂, C₂, hC₂, hchar⟩ := TauCeti.character_psi_le
  set c : ℝ := min c₁ (c₂ / 2) with hc
  have hc0 : 0 < c := lt_min hc₁ (by positivity)
  set K : ℝ := |C₁| + C₂ with hK
  have hK0 : 0 < K := by positivity
  -- eventual facts in `u = √(log x)`, in `l = log x`, and in `x`
  have hU : ∀ᶠ u : ℝ in atTop, u ^ (2 * A + 4) ≤ 1 / (2 * K) * Real.exp (c * u) := by
    have := (isLittleO_pow_exp_pos_mul_atTop (2 * A + 4) hc0).bound
      (c := 1 / (2 * K)) (by positivity)
    filter_upwards [this, eventually_ge_atTop (0 : ℝ)] with u h hu
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hu _),
      abs_of_pos (Real.exp_pos _)] at h
  have hL : ∀ᶠ l : ℝ in atTop, (B : ℝ) * Real.log l ≤ √l ∧ 1 ≤ l := by
    have := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).bound
      (c := 1 / ((B : ℝ) + 1)) (by positivity)
    filter_upwards [this, eventually_ge_atTop (1 : ℝ)] with l h hl
    refine ⟨?_, hl⟩
    have hl0 : 0 ≤ Real.log l := Real.log_nonneg hl
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl0,
      abs_of_nonneg (by positivity), ← Real.sqrt_eq_rpow] at h
    have hsq : 0 ≤ √l := Real.sqrt_nonneg l
    have hB1 : (0 : ℝ) < (B : ℝ) + 1 := by positivity
    calc (B : ℝ) * Real.log l ≤ ((B : ℝ) + 1) * Real.log l := by nlinarith
      _ ≤ ((B : ℝ) + 1) * (1 / ((B : ℝ) + 1) * √l) := by gcongr
      _ = √l := by field_simp
  have hev : ∀ᶠ x : ℝ in atTop,
      (√(Real.log x) ^ (2 * A + 4) ≤ 1 / (2 * K) * Real.exp (c * √(Real.log x))) ∧
      ((B : ℝ) * Real.log (Real.log x) ≤ √(Real.log x) ∧ 1 ≤ Real.log x) ∧
      Real.log x ^ (B + 1 + A) ≤ 1 / 2 * x ∧ 3 ≤ x :=
    ((Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).eventually hU).and
      ((Real.tendsto_log_atTop.eventually hL).and
        ((ev_pow_log_le (B + 1 + A) (ε := 1 / 2) (by norm_num)).and
          (eventually_ge_atTop 3)))
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 hev
  set X₁ : ℝ := max X₀ 3 with hX₁
  have hX₁3 : (3 : ℝ) ≤ X₁ := le_max_right _ _
  have hlX₁ : 1 ≤ Real.log X₁ := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  set C : ℝ := max 1 ((Real.log X₁ + 1) * Real.log X₁ ^ A) with hCdef
  refine ⟨C, fun x q a hx hq hqB ha => ?_⟩
  have : NeZero q := ⟨by omega⟩
  have hx0 : 0 < x := by linarith
  have hlpos : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hxX : X₁ ≤ x
  · -- large `x`
    obtain ⟨hu, ⟨hBl, hl1⟩, hpow, hx3⟩ := hX₀ x ((le_max_left _ _).trans hxX)
    set l := Real.log x with hl
    set u := √l with hu_def
    have hu0 : 0 < u := Real.sqrt_pos.mpr hlpos
    have hul : u ^ 2 = l := Real.sq_sqrt hlpos.le
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hlogq0 : 0 ≤ Real.log q := Real.log_nonneg hq1
    have hlogq : Real.log q ≤ u := by
      calc Real.log q ≤ Real.log (l ^ B) := Real.log_le_log (by linarith) hqB
        _ = B * Real.log l := by rw [Real.log_pow]
        _ ≤ u := hBl
    -- the nonprincipal characters
    set M : ℝ := C₂ * x * l ^ 2 * Real.exp (-c * u) with hM
    have hM0 : 0 ≤ M := by positivity
    have hMb : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖∑ n ∈ Ioc 0 ⌊x⌋₊, χ n * (Λ n : ℂ)‖ ≤ M := by
      intro χ hχ
      have h := hchar χ hχ x hx3
      have hIcc : Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ := rfl
      rw [hIcc] at h
      refine h.trans ?_
      have h4 : Real.log q ^ 4 ≤ l ^ 2 := by
        calc Real.log q ^ 4 ≤ u ^ 4 := by gcongr
          _ = (u ^ 2) ^ 2 := by ring
          _ = l ^ 2 := by rw [hul]
      have hexp : Real.exp (-c₂ * (l / (√l + Real.log q))) ≤ Real.exp (-c * u) := by
        apply Real.exp_le_exp.mpr
        have hden : 0 < u + Real.log q := by linarith
        have h2 : u / 2 ≤ l / (u + Real.log q) := by
          rw [le_div_iff₀ hden]
          nlinarith
        have hcc : c ≤ c₂ / 2 := min_le_right _ _
        have hu2 : 0 ≤ u := hu0.le
        calc -c₂ * (l / (√l + Real.log q)) ≤ -c₂ * (u / 2) := by
              rw [← hu_def]; nlinarith
          _ = -(c₂ / 2) * u := by ring
          _ ≤ -c * u := by nlinarith
      calc C₂ * x * Real.log q ^ 4 * Real.exp (-c₂ * (l / (√l + Real.log q)))
          ≤ C₂ * x * l ^ 2 * Real.exp (-c * u) := by gcongr
        _ = M := rfl
    have hmain := abs_psiRes_sub_le ha x hM0 hMb
    -- the three terms
    have hψ : |Chebyshev.psi x - x| ≤ |C₁| * x * Real.exp (-c * u) := by
      refine (hC₁ x hx3).trans ?_
      have : Real.exp (-c₁ * √(Real.log x)) ≤ Real.exp (-c * u) := by
        apply Real.exp_le_exp.mpr
        have : c ≤ c₁ := min_le_left _ _
        nlinarith
      calc C₁ * x * Real.exp (-c₁ * √(Real.log x)) ≤ |C₁| * x * Real.exp (-c₁ * √(Real.log x)) := by
            gcongr; exact le_abs_self _
        _ ≤ |C₁| * x * Real.exp (-c * u) := by gcongr
    have hω : (#q.primeFactors : ℝ) * Real.log (max x 1) ≤ l ^ (B + 1) := by
      have hpf : #q.primeFactors ≤ q := by
        calc #q.primeFactors ≤ #(Ioc 0 q) := by
              refine Finset.card_le_card fun p hp => ?_
              rw [Nat.mem_primeFactors] at hp
              exact Finset.mem_Ioc.mpr ⟨hp.1.pos, Nat.le_of_dvd (by omega) hp.2.1⟩
          _ = q := by simp
      rw [max_eq_left (by linarith), pow_succ]
      gcongr
      calc (#q.primeFactors : ℝ) ≤ q := by exact_mod_cast hpf
        _ ≤ l ^ B := hqB
    have hlA : 0 < l ^ A := pow_pos hlpos A
    have hexpA : K * l ^ (A + 2) * Real.exp (-c * u) ≤ 1 / 2 := by
      have hlu : l ^ (A + 2) = u ^ (2 * A + 4) := by rw [← hul]; ring
      rw [hlu]
      have hE := Real.exp_pos (c * u)
      have : Real.exp (-c * u) * Real.exp (c * u) = 1 := by
        rw [← Real.exp_add]; simp
      calc K * u ^ (2 * A + 4) * Real.exp (-c * u)
          ≤ K * (1 / (2 * K) * Real.exp (c * u)) * Real.exp (-c * u) := by gcongr
        _ = 1 / 2 * (Real.exp (-c * u) * Real.exp (c * u)) := by field_simp
        _ = 1 / 2 := by rw [this, mul_one]
    have hC1 : 1 ≤ C := le_max_left _ _
    calc |psiRes q a x - x / q.totient|
        ≤ |Chebyshev.psi x - x| + #q.primeFactors * Real.log (max x 1) + M := hmain
      _ ≤ |C₁| * x * Real.exp (-c * u) + l ^ (B + 1) + M :=
          add_le_add (add_le_add hψ hω) le_rfl
      _ ≤ x / l ^ A := by
          rw [le_div_iff₀ hlA, hM]
          set e := Real.exp (-c * u) with he
          set P := l ^ A with hP
          have hl2 : 1 ≤ l ^ 2 := one_le_pow₀ hl1
          have hlA2 : l ^ (A + 2) = P * l ^ 2 := pow_add _ _ _
          have hpow' : l ^ (B + 1) * P = l ^ (B + 1 + A) := (pow_add _ _ _).symm
          have hexpx : x * (K * l ^ (A + 2) * e) ≤ x * (1 / 2) :=
            mul_le_mul_of_nonneg_left hexpA hx0.le
          have hE0 : 0 ≤ e := (Real.exp_pos _).le
          have hC₁0 : 0 ≤ |C₁| := abs_nonneg _
          have hxe : 0 ≤ x * e := mul_nonneg hx0.le hE0
          have h1 : |C₁| * P ≤ |C₁| * (P * l ^ 2) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hlA.le hl2) hC₁0
          have key : (|C₁| * x * e + C₂ * x * l ^ 2 * e) * P ≤ x * (K * l ^ (A + 2) * e) := by
            rw [hlA2, hK]
            calc (|C₁| * x * e + C₂ * x * l ^ 2 * e) * P
                = x * e * (|C₁| * P + C₂ * (P * l ^ 2)) := by ring
              _ ≤ x * e * (|C₁| * (P * l ^ 2) + C₂ * (P * l ^ 2)) := by
                  have := add_le_add h1 (le_refl (C₂ * (P * l ^ 2)))
                  exact mul_le_mul_of_nonneg_left this hxe
              _ = x * ((|C₁| + C₂) * (P * l ^ 2) * e) := by ring
          have hsplit : (|C₁| * x * e + l ^ (B + 1) + C₂ * x * l ^ 2 * e) * P =
              (|C₁| * x * e + C₂ * x * l ^ 2 * e) * P + l ^ (B + 1) * P := by ring
          rw [hsplit]
          linarith
      _ ≤ C * x / l ^ A := by
          rw [mul_div_assoc]
          exact le_mul_of_one_le_left (by positivity) hC1
  · -- small `x`: the trivial bound
    push Not at hxX
    have hpsi0 : 0 ≤ psiRes q a x :=
      Finset.sum_nonneg fun n _ => vonMangoldt_nonneg
    have hpsi : psiRes q a x ≤ x * Real.log x := psiRes_le a le_rfl (by linarith)
    have hφ1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hdiv0 : 0 ≤ x / q.totient := by positivity
    have hdiv : x / q.totient ≤ x := div_le_self hx0.le hφ1
    have hlx : Real.log x ≤ Real.log X₁ := Real.log_le_log hx0 hxX.le
    have hlA : 0 < Real.log x ^ A := pow_pos hlpos A
    have hlAX : Real.log x ^ A ≤ Real.log X₁ ^ A := pow_le_pow_left₀ hlpos.le hlx A
    calc |psiRes q a x - x / q.totient| ≤ psiRes q a x + x / q.totient := by
          rw [abs_le]; constructor <;> linarith
      _ ≤ x * (Real.log X₁ + 1) := by nlinarith
      _ = (Real.log X₁ + 1) * Real.log X₁ ^ A * x / Real.log X₁ ^ A := by
          have : 0 < Real.log X₁ ^ A := pow_pos (by linarith) A
          field_simp
      _ ≤ C * x / Real.log X₁ ^ A := by
          gcongr
          exact le_max_right _ _
      _ ≤ C * x / Real.log x ^ A := by
          have : 0 ≤ C := (zero_le_one).trans (le_max_left _ _)
          gcongr

/-- **The Siegel–Walfisz theorem**, unconditionally. -/
theorem swBound : SWBound := by
  intro A B hA hB
  obtain ⟨C, hC⟩ := swBound_nat ⌈A⌉₊ ⌈B⌉₊
  refine ⟨max C 0, fun x q a hx hq hqB ha => ?_⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hlpos : 0 < Real.log x := Real.log_pos (by linarith)
  -- `log x ≥ 1`, since otherwise `q ≤ (log x)^B < 1`
  have hl1 : 1 ≤ Real.log x := by
    by_contra h
    push Not at h
    have : Real.log x ^ B < 1 := Real.rpow_lt_one hlpos.le h hB
    linarith
  have hqB' : (q : ℝ) ≤ Real.log x ^ ⌈B⌉₊ := by
    refine hqB.trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hl1 (Nat.le_ceil B)
  have h := hC x q a hx hq hqB' ha
  have hAle : Real.log x ^ A ≤ Real.log x ^ ⌈A⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hl1 (Nat.le_ceil A)
  have hApos : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hlpos A
  have hx0 : 0 ≤ x := by linarith
  calc |psiRes q a x - x / q.totient| ≤ C * x / Real.log x ^ ⌈A⌉₊ := h
    _ ≤ max C 0 * x / Real.log x ^ ⌈A⌉₊ := by gcongr; exact le_max_left _ _
    _ ≤ max C 0 * x / Real.log x ^ A := by
        have : 0 ≤ max C 0 * x := mul_nonneg (le_max_right _ _) hx0
        exact div_le_div_of_nonneg_left this hApos hAle

/-- **Lemma P**, unconditionally. -/
theorem lemmaP : LemmaP := lemmaP_of_SW swBound

/-- **The Ramsey–Goldbach theorem** with the improved constant `gammaR`, unconditionally. -/
theorem targetR_unconditional : MainTheorem gammaR := targetR_of_SW swBound

end RamseyGoldbach
