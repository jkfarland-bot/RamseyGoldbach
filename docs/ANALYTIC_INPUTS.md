# The two analytic inputs: what is in reach

> **Status (27 Dec, Lemma P PR).** Lemma P is **proved from two named literature statements**:
> `lemmaP_of_SW_vino : SWBound → VinoBound → LemmaP` and `targetR_of_SW_vino : SWBound → VinoBound →
> MainTheorem gammaR` (`LemmaPProof.lean`, standard axioms). `SWBound` is the Siegel–Walfisz theorem
> (Davenport ch. 22) and `VinoBound` is Vinogradov's minor-arc estimate (Davenport ch. 25), each stated word for
> word as in the Tau Ceti project (`TauCeti.SiegelWalfiszBound`, a named proposition there too, and
> `TauCeti.norm_primeExpSum_le`, a theorem there with constant 896). Route:
> * **Major arcs** (`LemmaPArith`, `LemmaPAbel`, `LemmaPSW`, `LemmaPMajorSW`): for `ξ = a/q + η`, split `m` by its
>   class `s` mod `q`; the class is the progression `Ws + b` mod `Wq`, so Siegel–Walfisz at modulus `Wq ≤ (log X)¹¹`
>   (applied at every scale `x ≤ X`, `SWBound.uniform`) and Abel summation in `η` leave the model sum
>   `(1/q)(ϖ⁻¹ (Wq/φ(Wq)) G(a,q) − ∑_s e(sa/q)) ∑_m e(mη)`, `G(a,q) = ∑_{s<q, (Ws+b,q)=1} e(sa/q)`. This vanishes
>   for `q = 1` and for `q` sharing a prime with `W` (`gaussW_eq_zero`); for `q ≥ 2` coprime to `W`, `|G| ≤ 1`
>   (`norm_gaussW_le_one`, via `c_q(n) = μ(q)` for `(n, q) = 1`) and `φ(q) ≥ L`, so it is `≤ n/L`. Net:
>   `‖·‖ ≤ n/L + q(1 + 2π|η|n)(E + 3Wq + log X + 1)` (`norm_major_le`).
> * **Minor arcs** (`LemmaPVino`): `∑_{m<n} Λ(Wm + b) e(mξ) = W⁻¹∑_{j<W} e(−b(ξ+j)/W) S_X((ξ+j)/W)`
>   (`sum_prog_eq_chars`); if no rational of denominator `≤ K = (log X)¹⁰` is within `WK/X` of `ξ`, every
>   `(ξ+j)/W` has a Dirichlet approximation with denominator in `(K, X/K]`, so `VinoBound` gives
>   `≪ X (log X)⁻¹` (`norm_prog_le_of_minor`, `norm_sLam_minor`).
> * `Λ'` versus `Λ`: on a reduced class mod `W` they differ only at non-prime prime powers, `≤ ψ(X) − θ(X) ≤
>   2√X log X` (Mathlib's `Chebyshev.psi_sub_theta_le`).
>
> **`VinoBound` is proved** from Tau Ceti (now a dependency, compiled from source): `vinoBound : VinoBound`,
> `swBound_iff : SWBound ↔ TauCeti.SiegelWalfiszBound` (`Iff.rfl`), hence **`lemmaP_of_SW : SWBound → LemmaP`** and
> **`targetR_of_SW : SWBound → MainTheorem gammaR`** (`LemmaPTauCeti.lean`). The only assumption left is the
> Siegel–Walfisz theorem, a named proposition in Tau Ceti as well. The threshold `X_P` stays ineffective (Siegel).
>
> **Status (27 Dec, PR 23): unconditional.** `swBound : SWBound` is proved in `SiegelWalfisz.lean`, so
> **`targetR_unconditional : MainTheorem gammaR`** has no hypotheses (standard axioms only). The proof:
> * Orthogonality (`abs_psiRes_sub_le`, from Tau Ceti's `Chebyshev.psiAP_eq_sum_char`): for a unit `a`,
>   `|ψ(x; q, a) − x/φ(q)| ≤ |ψ(x) − x| + ω(q) log x + max_{χ≠1} |∑_{n≤x} χ(n)Λ(n)|`.
> * `TauCeti.character_psi_le`: `|∑_{n≤x} χ(n)Λ(n)| ≤ C x (log q)⁴ exp(−c log x/(√log x + log q))` for every
>   nonprincipal `χ` mod `q`, `x ≥ 3`, with `c, C` absolute. Tau Ceti proves this from its exception-free
>   zero-free region (`exists_pos_re_le_one_sub_div_log_of_LFunction_eq_zero`), which rests on its
>   unconditional exclusion of Landau–Siegel zeros (`LandauSiegel.lean`), not on Siegel's theorem.
> * `Chebyshev.exists_abs_psi_sub_le_mul_exp_neg_mul_sqrt_log` (Tau Ceti): `|ψ(x) − x| ≤ C x exp(−c√log x)`.
> * For `q ≤ (log x)^B`, `log q ≤ B log log x ≤ √log x` once `x` is large, so every term is
>   `≪ x (log x)² exp(−c′√log x) ≤ x/(log x)^A`; small `x` take the trivial bound `ψ(x; q, a) ≤ x log x`.

> **Status (26 Dec, end of PR 20).** (R) is proved (`restrictionR`, `SmallQ.lean`). The only open input is
> `LemmaPMinor`: for each `L ≥ 3`, off the major arcs with `L`-smooth `q ≤ Q₀`, the `W`-tricked prime sum is
> `≤ (2/L)Y`. Next steps, in order of size: (1) Vaughan's identity and Vinogradov's Type I/II bound for
> `q ≥ (log X)^B` (elementary; the Chebyshev bound `ψ(x) ≪ x` is in Mathlib); (2) the reduction
> `SiegelWalfisz → VinogradovMinor → LemmaPMinor` with both stated as named literature statements;
> (3) Siegel–Walfisz itself (zero-free region, explicit formula, Siegel's theorem), which is the large part.


The theorem is proved in Lean from two named hypotheses, (R) `RestrictionR` and Lemma P `LemmaP`
(`Statements.lean`). This note records what proving them would take, with the Mathlib pinned here.

## What Mathlib now has

* The prime number theorem in arithmetic progressions **for a fixed modulus**
  (`ArithmeticFunction.vonMangoldt.tendsto_sum_modEq_div_atTop`,
  `Chebyshev.tendsto_sum_log_prime_modEq_div_atTop`, in `NumberTheory/LSeries/WeakPNT.lean`, via
  Wiener–Ikehara). No error term, no uniformity in the modulus.
* Dirichlet's theorem, Chebyshev bounds, and the Λ² (Selberg) upper-bound sieve
  (`NumberTheory/SelbergSieve.lean`).
* Not present: Siegel–Walfisz, zero-free regions for Dirichlet `L`-functions, Siegel's theorem,
  Vaughan's identity, Vinogradov's minor-arc bound, the large sieve.

## (R): the more tractable input

The standard proof of restriction for the primes needs **no `L`-functions**. One proves the estimate
for a majorant built from truncated divisor sums and lets the primes inherit it.

* **Done (this PR):** `RestrictionSel.lean` defines the Selberg sieve majorant
  `β_R(n) = G(R)(∑_{d∣n, d≤R} λ_d)²` exactly as Green–Tao (2006, arXiv:math/0405581, (7.11), (8.2)), states
  `RestrictionSel` (their Proposition 4.2 at `p = 3`, `R = ⌊N^{1/20}⌋`, for `|f| ≤ β_R`), and proves
  `restrictionR_of_Sel : RestrictionSel → RestrictionR`: on primes `p > R`, `β_R(p) = G(R) ≥ (1/2)log(R+1)`
  (`selG_ge`), so `log p ≤ 40 β_R(p)`; primes `≤ R` are negligible.
* An earlier version used the Goldston–Yıldırım majorant (`RestrictionGY.lean`). Green–Tao remark (§8)
  that its restriction estimate is *not* established in their paper, so that hypothesis is not from the
  literature; it is kept only as an example of the reduction.
* **Left:** a proof of `RestrictionSel`, following Green–Tao (2006, §3–4 and §7):
  1. the Fourier expansion `β_R(n) = ∑_{q ≤ R²} ∑_{a ∈ (ℤ/q)*} w(a/q) e(−an/q)` with
     `|w(a/q)| ≤ 3^{ω(q)}/φ(q)`-type bounds and `w = 0` for non-squarefree `q` (their Proposition 3.1,
     proved in §7 following Ramaré–Ruzsa; Ramanujan sums are already in `Ramanujan.lean`): the exact
     expansion, `w(1) = 1` and the vanishing for non-squarefree `q` are **done** in `SelbergFourier.lean`
     (`selBeta_expand`, `selW_one`, `selW_eq_zero_of_not_squarefree`), and the coefficient bound
     `|w(q)| ≤ τ(q)³/φ(q)` is **done** in `SelbergCoeff.lean` (`abs_selW_le`; Green–Tao have `3^{ω(q)}`
     in place of `τ(q)³`, and either is `≪ q^{ε−1}`, which is all their §4 uses). **Step 1 is complete.**
  2. the mean `E β_R = O(1)` (their Lemma 4.1): **done** in `SelbergMean.lean` (`sum_selBeta_le`:
     `∑_{n ≤ N} β_R(n) ≤ N + R³`), together with `|λ_d| ≤ 1` and the diagonal form `y_m = μ(m)/(φ(m)G)`,
     which step 1 also uses;
  3. the Tomas–Stein / large-spectrum argument of §4 (Proposition 4.1, then duality for 4.2).
  Each step is elementary (no `L`-functions). Steps 1 and 2 are now in Lean; step 3 (the `L^p` bound from
  the Fourier information, Green–Tao §4) is what remains for `RestrictionSel`, plus the bookkeeping that turns
  their normalisation into ours.

## Lemma P: needs Siegel–Walfisz

Lemma P asks, for fixed `L` and `W = W_L`, that `∑_{m≤M} (λ_b(m) − 1) e(mξ)` be at most `(2/L)·X/W` for
**every** `ξ`, once `X` is large. The usual split by the size of the denominator `q` of a rational
approximation `ξ ≈ a/q`:

* **`q ≤ Q(L)` (bounded):** reduces to the prime number theorem in progressions modulo `qW`, a fixed
  modulus, plus partial summation in `ξ − a/q`. **Now available in Mathlib.** The case `ξ = 0` is
  proved: `LemmaPZero.lean`, `lemmaP_zero` (any `ε` in place of `2/L`) and `lemmaP_at_zero` (the body
  of `LemmaP` at `ξ = 0`, verbatim); `lemmaP_near_zero` extends it to `|ξ| ≤ D/Y` by partial summation;
  `LemmaPMajor.lean`, `lemmaP_major`, covers every arc `|ξ − a/q| ≤ D/Y` whose denominator `q` has all
  prime factors `≤ L` (split `m` mod `q`; each class is a progression mod `qW`). For `q ≤ L` the main term vanishes because every prime factor of
  `q` divides `W`; for `q` with a prime factor `> L` it is about `Y/L`, which is where the `2/L` in
  Lemma P comes from.
* **`q ≥ (log X)^B`:** Vinogradov's bound via Vaughan's identity and Type I/II sums. Elementary, not
  in Mathlib, long.
* **`Q(L) < q < (log X)^B`:** Vinogradov's bound `X (log X)⁴ / √q` is too weak here, and the
  fixed-modulus theorem does not reach growing `q`. This range needs Siegel–Walfisz (equidistribution
  of primes in progressions to moduli up to a power of `log X`), which rests on Siegel's theorem and is
  **ineffective**. We see no way around it; it is also why the threshold `X_P` of Lemma P, and hence
  `Z₀`, cannot be computed (`docs/THRESHOLD.md`).

`lemmaP_of_minor : LemmaPMinor → LemmaP` packages this: `LemmaPMinor` asks for the bound only off the
`L`-smooth major arcs, and `targetR_of_GY_minor : RestrictionGY → LemmaPMinor → MainTheorem gammaR`
states what is left of the whole theorem.

So Lemma P waits on Siegel–Walfisz (zero-free regions, the explicit formula, Siegel's theorem) in
Mathlib or a companion library. The parts not depending on it (bounded `q`; Vaughan's identity and the
Type I/II bounds) can be done first.

## Update: (R) is now a published statement, word for word

`SelbergGT.lean` states `GTProp42`, Green–Tao's Proposition 4.2 (4.8) at `p = 3` with `R = ⌊N^{1/20}⌋`,
multiplied out (`∫₀¹ |∑_{n≤N} a_n β_R(n) e(nθ)|³ ≤ C N² (E|a_n|²β_R(n))^{3/2}` for all complex `a_n`), and proves
`restrictionSel_of_GT : GTProp42 → RestrictionSel`. So the whole theorem now rests on
`targetR_of_GT_minor : GTProp42 → LemmaPMinor → MainTheorem gammaR`.

Of Green–Tao's proof of Proposition 4.2, the arithmetic inputs are now in Lean: `|λ_d| ≤ 1`, the mean
(Lemma 4.1), the crude bound (3.2) as `β_R(n) ≤ R τ(n)²`, the Fourier expansion (3.3), the vanishing (iv) and
the coefficient bound (3.4) as `|w(q)| ≤ τ(q)³/φ(q)`. What is not yet in Lean is the analytic argument of their
§4: the dyadic reduction (4.2) ⇒ (4.1), the smooth cutoff with nonnegative Fourier transform and Poisson
summation, the counting (4.4)–(4.5) with the divisor bound, and the duality from (4.1) to (4.7)–(4.8).

`gtProp42_of_47 : GTProp47 → GTProp42` does Green–Tao's own step from the discrete estimate (4.7) to (4.8)
(shift by `θ`, integrate, periodicity), so the remaining hypothesis can be taken to be (4.7):
`targetR_of_GT47_minor : GTProp47 → LemmaPMinor → MainTheorem gammaR`.

`gtProp47_of_41 : GTProp41 → GTProp47` is the duality step (their "duality principle for operator norms"),
done by hand at `p = 3`, `q = 3/2`. So the remaining hypothesis can be taken to be Green–Tao's Proposition 4.1,
(4.1) at `q = 3/2`: `targetR_of_GT41_minor : GTProp41 → LemmaPMinor → MainTheorem gammaR`. What is left of their
proof is the core of Proposition 4.1: the estimate (4.2) for sets `B` (smooth cutoff, Poisson summation, the
counting (4.4)–(4.5), divisor moments) and the dyadic step (4.2) ⇒ (4.1). The arithmetic it uses (expansion,
`|w(q)| ≪ q^{ε−1}`, `β_R ≪ N^ε` via `β_R(n) ≤ R τ(n)²`) is already proved.

**Update (SelbergDyadic.lean).** The dyadic step is proved: `gtProp41_of_42set : GTProp42set → GTProp41`, where
`GTProp42set` is (4.2) at `ε = 1/6`: for `‖f‖ ≤ 1`, `N⁻¹∑_{n≤N} ‖∑_{b<N} f(b)e(bn/N)‖² β_R(n) ≤ C |supp f|^{7/6}`.
The proof (`dyadic_step`, any weight `β ≥ 0`) normalises by `M = (∑‖f‖^{3/2})^{2/3}`, splits `f` into level
pieces `2^{-(j+1)} < ‖f(b)‖/M ≤ 2^{-j}` (each has support `≤ 2^{3(j+1)/2}`), and sums the pieces with the weighted
Minkowski inequality `√Q(∑F_j) ≤ ∑√Q(F_j)`; the series is geometric with ratio `2^{-1/8}`, giving constant
`C·(2^{7/8}/(1−2^{−1/8}))²`. So the theorem now rests on
`targetR_of_GT42set_minor : GTProp42set → LemmaPMinor → MainTheorem gammaR`: Green–Tao's set estimate (4.2) and
the minor-arc part of Lemma P. What is left of (R) is the analytic core of (4.2): smooth cutoff, Poisson
summation, the counting (4.4)–(4.5) and divisor moments.

**Update (SelbergLarge.lean).** The large-set case of (4.2) is proved, as at the start of Green–Tao's proof:
Parseval on `[1, N]` (`sum_norm_trN_sq`, from the orthogonality `sum_eAdd_Icc`) and `β_R(n) ≤ R τ(n)²` give
`Q(f) ≤ R T_N² ∑|f|²` with `T_N = max_{n≤N} τ(n)` (`qfN_le_of_le`), which is `≤ |B|^{7/6}` once `|B| > (R T_N²)⁶`.
So `gtProp42set_of_small : GTProp42small → GTProp42set`, where `GTProp42small` is (4.2) only for supports of size
`≤ (R T_N²)⁶`, and `targetR_of_GT42small_minor : GTProp42small → LemmaPMinor → MainTheorem gammaR`.
(Green–Tao use `β_R ≪ R^ε` here; we use the cruder `R τ²`, so the small-set range is `|B| ≤ N^{3/10+o(1)}`
rather than `|B| ≤ R^{ε}`. Their small-set argument (smooth cutoff, Poisson, the count (4.4)–(4.6) and moments
of the restricted divisor function `d_{|B|}`) uses the size of `B` only to bound the `n = 0` term `N⁻¹|B|³` by
`|B|`, i.e. it needs `|B|² ≤ N`. Our range meets this for large `N` because `τ(n) = N^{o(1)}`; that divisor
bound is not yet in Lean.)

**Update (SelbergRamanujan.lean).** Ramanujan sums as exponential sums, `ramC_eq_sum_eAdd`:
`c_q(n) = ∑_{a<q, (a,q)=1} e(an/q)` (from the Möbius form `ft_unitInd` of `Ramanujan.lean`), and hence Green–Tao's
form (3.3) of the expansion, `selBeta_expand_exp`: `β_R(n) = ∑_{q≤R²} w(q) ∑_{a∈(ℤ/q)^*} e(an/q)` for `n ≥ 1`.
This is the expansion their small-set argument starts from.

**Update (SelbergFractions.lean).** Green–Tao's spacing step in the proof of (4.2): for `N > 2R⁴`, every real `θ`
lies within `1/N` (mod 1) of at most one reduced fraction `a/q` with `q ≤ R²` (`card_near_fractions_le_one`, from
`frac_sep`). This is what bounds the large-`q` part of (4.4) by `|B|²·|B|^{ε/2−1}`. Still open for the small-set
case: the smooth cutoff and Poisson summation that turn the sum over `n ≤ N` into the count (4.4), and the moment
bound `E_{0<|n|≤N/2} d_{|B|}(n)^m ≪ |B|^ε` for the restricted divisor function.

**Update (SelbergCutoff.lean).** Green–Tao's smooth cutoff and Poisson summation are replaced by a discrete Fejér
cutoff, and their reduction of (4.2) to the count (4.4) is proved (`qfN_le_count`): for any `K` divisible by every
`q ≤ R²` (e.g. `K = (R²)!`), with `L = 6NK` and `F_K(x) = K⁻¹|∑_{j<K} e(jx)|²` (`fej`, `fej_ge`: `F_K(n/L) ≥ K/4`
on `n ≤ N`),

`Q(f) ≤ 24 ∑_{b,b'<N} |f(b)||f(b')| ∑_{q≤R²} |w(q)| #{a ∈ (ℤ/q)^* : ‖(b−b')/N + a/q‖ ≤ 1/(6N)}`.

The proof sums over `n ∈ [1, L]`, where every phase `(b−b')/N + a/q + (j−j')/L` is a multiple of `1/L`, so only
the orthogonality `sum_eAdd_Icc` is needed; `count_pairs` counts the Fejér frequencies. What is left of (4.2):
the count itself, i.e. (4.4)–(4.6): the large-`q` part (via `card_near_fractions_le_one` and `|w(q)| ≤ τ(q)³/φ(q)`)
and the small-`q` part, which needs the restricted-divisor moments `E d_{|B|}(n)^m ≪ |B|^ε`.

**Update (DivisorBound.lean).** The divisor bound `τ(n) ≤ C_δ n^δ` (`card_divisors_le_rpow`, by multiplicativity
over prime powers) and `max_{n≤N} τ(n) ≤ C_δ N^δ` (`tauMax_le_rpow`). So the small-set range of `GTProp42small`
is `|B| ≤ (R T_N²)⁶ ≪_δ N^{3/10+δ}`, inside the `|B|² ≤ N` that Green–Tao's small-set argument uses.
Also `totient_ge_rpow` (`φ(n) ≥ c_δ n^{1−δ}`) and so Green–Tao's (3.4), `abs_selW_le_rpow`: `|w(q)| ≤ C_δ q^{δ−1}`
uniformly in `R ≥ 1`.

**Update (large `q`).** `large_q_part`: for `N > 2R⁴`, the terms of the count with `q ≥ X` contribute at most
`C X^{δ−1} (∑_b |f(b)|)²` (each pair meets at most one fraction, `sum_near_le_one`, and `|w(q)| ≤ C q^{δ−1}`).
With `X = |B|` and `|f| ≤ 1` on `B` this is `C |B|^{1+δ}`, as in Green–Tao. **What is left of (R)** is now only the
small-`q` part of (4.4), i.e. (4.5): `∑_{q<|B|} q^{δ−1} #{(b, b', a) : ‖(b−b')/N + a/q‖ ≤ 1/(6N)} ≪ |B|^{7/6}`, which
Green–Tao prove by Hölder and the moments `E_{0<|n|≤N/2} d_{|B|}(n)^m ≪_m |B|^ε` of the restricted divisor function.

**Update (SelbergCount.lean).** The pieces are assembled: `gtProp42small_of_smallQ : GTSmallQ → GTProp42small`
(cutoff `qfN_le_count` with `K = (R²)!`, large `q` with `X = |B|` and `δ = 1/12`, and the small `q` from the
hypothesis), so

`targetR_of_smallQ_minor : GTSmallQ → LemmaPMinor → MainTheorem gammaR`.

`GTSmallQ` is Green–Tao's (4.5) in a purely combinatorial form: for `B ⊆ [0, N)` with `|B| ≤ (R T_N²)⁶`,
`∑_{b,b'∈B} ∑_{q≤R², q<|B|} q^{−11/12} #{a ∈ (ℤ/q)^* : ‖(b−b')/N + a/q‖ ≤ 1/(6N)} ≤ C|B|^{7/6}`. No analysis is left
on the (R) side: what remains is this count (Green–Tao: Poisson back to a sum over `n`, Hölder, and the moments of
`d_{|B|}`), and Lemma P's minor arcs.

**Route for `GTSmallQ` (not yet in Lean).** The count is elementary with the slack in `7/6`. (i) Majorise
`1[‖θ‖ ≤ 1/(6N)] ≤ (4/N) F_N(θ)` (`fej_ge`), expand `F_N` and sum over `a` with `ramC_eq_sum_eAdd`: the count is
`≤ (4/N²) ∑_{|t|<N} (N−|t|) |∑_{b∈B} e(tb/N)|² ∑_{q<X} q^{−11/12} c_q(t)`, `X = |B|`. (ii) `|c_q(t)| ≤ τ(q)·gcd(q, t)`
gives `∑_{q<X} q^{−11/12}|c_q(t)| ≪_η X^{1/12+η} d_X(t)`, `d_X(t) = #{q < X : q ∣ t}`. (iii) `t = 0` contributes
`≪ X^{1/12+η} |B|³/N`, fine for `|B| ≤ N^{1/2}`. (iv) For `t ≠ 0`, Hölder with `p` near 1, `∑_t |Σ_B(t)|^{2p} ≤
|B|^{2p−2}·2N|B|` (Parseval), and the moments `N⁻¹∑_{0<t<N} d_X(t)^m ≤ ∑_{q_1,…,q_m<X} 1/lcm(q_i) ≤
∑_{l<X^m} τ(l)^m/l ≪_η X^η` (divisor bound). Total `≪ |B|^{9/8+η}`, below `|B|^{7/6}`.

**Update (route pieces in Lean).** Step (ii)'s `|c_q(n)| ≤ τ(q) gcd(q, n)` (`abs_ramC_le`) and step (iv)'s moment
bound (`DivisorMoments.lean`): `dX_moment_le`: for every `m` and `η > 0`, `∑_{0<t≤N} d_X(t)^m ≤ C_{m,η} N X^η`, via
`∑ d_X^m ≤ N ∑_{q_i ≤ X} 1/lcm(q_i) ≤ N ∑_{l ≤ X^m} τ(l)^m/l` (`sum_dX_pow_le`, `sum_inv_lcm_le`). Left for
`GTSmallQ`: steps (i) (Fejér majorant of the count and the `t`-expansion), (ii) the `q`-sum bound, (iii) and the
Hölder step of (iv).
Step (ii)'s `q`-sum is also proved: `sum_gcd_rpow_le`: `∑_{q≤X} q^{δ−1} gcd(q, t) ≤ δ⁻¹ X^δ d_X(t)` for `0 < δ ≤ 1`
(with `sum_rpow_le`: `∑_{k≤K} k^{δ−1} ≤ K^δ/δ`, by Bernoulli). Left for `GTSmallQ`: step (i) (Fejér majorant and
the expansion in `t`), the `t = 0` term (iii), and the Hölder step joining Parseval to `dX_moment_le`.
Step (i) is proved too: `count_le_fourier`: for one `q`, `∑_{b,b'∈B} #{a ∈ (ℤ/q)^* : ‖(b−b')/N + a/q‖ ≤ 1/(6N)} ≤
(4/N²) ∑_{j,j'<N} |∑_{b∈B} e((j−j')b/N)|² |c_q(|j−j'|)|` (Fejér majorant `ind_le_fej`, identity `sum_fej_eq`). Left for
`GTSmallQ`: grouping `j − j'` into `t`, the `t = 0` term and the Hölder step (Parseval × `dX_moment_le`), with the
size bookkeeping `|B| ≤ N^{3/10+o(1)}`.
Grouping, Parseval for a set and Hölder are proved too (`SmallQ.lean`): `spec_absdiff` (the spectrum at `j − j'`
depends on `|j − j'|`), `sum_absdiff_le` (`∑_{j,j'<N} F(|j−j'|) ≤ 2N ∑_{t<N} F(t)` for `F ≥ 0`), `sum_specB`
(`∑_{1≤t≤N} H_B(t) = N|B|` for `B ⊆ [0,N)`), `sum_specB_rpow_le` (`∑ H_B^p ≤ |B|^{2(p−1)} N|B|`) and `holder_specB`
(`∑ H_B W ≤ (|B|^{2(p−1)} N|B|)^{1/p} (∑ W^q)^{1/q}`). Left for `GTSmallQ`: the assembly, i.e. summing step (i) over
`q` with the weight `q^{1/12−1}`, inserting (ii), splitting off `t = 0` (`specB_zero`), applying `holder_specB` with
`W = d_X` and `dX_moment_le`, and the exponent bookkeeping from `|B| ≤ (R·tauMax N²)^6` and `tauMax_le_rpow`.

**Update: `GTSmallQ` and (R) are proved** (`SmallQ.lean`, standard axioms, no `sorry`). `count_sum_t` sums step (i)
over `q` with weights and groups by `t`; `qsum_ramC_le`: `∑_{q≤X} q^{1/12−1}|c_q(t)| ≤ C X^{1/10} d_X(t)` (with
`τ(q) ≤ C q^{1/60}`); `spec_dX_le`: Hölder at `p = 25/24`, `q = 25` with `dX_moment_le` (`m = 25`, `η = 1/4`) gives
`∑_{1≤t≤N} H_B(t) d_{|B|}(t) ≤ C N |B|^{26/25+1/100}`; the `t = 0` term is `|B|³` (`specB_zero`, `dX_zero`).
`smallQ_core`: for `|B|² ≤ N` the small-`q` count is `≤ C(|B|^{11/10} + |B|^{23/20}) ≤ C|B|^{7/6}`; `smallQ_size`:
the size condition `|B| ≤ (R·tauMax N²)^6` forces `|B|² ≤ N` for `N ≥ ⌈C^{80}⌉ + 1` (`tauMax N ≤ C N^{1/240}`).
Hence `gtSmallQ : GTSmallQ`, `gtProp42 : GTProp42`, `restrictionSel : RestrictionSel` and
**`restrictionR : RestrictionR`**. The main theorem now rests on Lemma P alone: `targetR_of_lemmaP : LemmaP →
MainTheorem gammaR`, and in fact on its minor arcs: `targetR_of_minor : LemmaPMinor → MainTheorem gammaR`.

**Update (Lemma P minor arcs, step 1).** Vaughan's identity is proved (`Vaughan.lean`, `vaughan`, `vaughan_apply`):
`Λ_{>V} = μ_{≤U} * log − μ_{≤U} * Λ_{≤V} * ζ + μ_{>U} * Λ_{>V} * ζ`, a ring identity from `μ * ζ = 1` and
`Λ * ζ = log`. Next: the Type I bound for the first two terms and the Type II (bilinear, Cauchy–Schwarz) bound for
the third, then Vinogradov's `∑_{n≤X} Λ(n)e(nα) ≪ (X q^{-1/2} + X^{4/5} + (Xq)^{1/2}) log⁴ X`.
Step 2 is proved too (`TypeI.lean`): `‖∑_{m<M} e(mθ)‖ ≤ min(M, 1/(2‖θ‖))` (`norm_geom_eAdd_le_card`,
`norm_geom_eAdd_le_dist`, via `‖e(θ) − 1‖ = 2|sin πθ| ≥ 4‖θ‖`). Next: `∑_{d≤U} min(X/d, 1/‖dα‖) ≪ (X/q + U + q) log(qX)`
for `|α − a/q| ≤ 1/q²`, then the Type I and Type II sums.

## A third named input, optional: Green–Ruzsa Prop. 6.1 (30 Dec 2026)

The main theorems above need no hypothesis. The **larger gains** of `docs/GREEN_RUZSA.md` use one
published theorem not yet in Lean, as an explicit hypothesis `hGR : GreenRuzsa61` (`GreenRuzsa.lean`;
never an axiom): B. Green and I. Z. Ruzsa, *Sum-free sets in abelian groups*, Israel J. Math. 147
(2005), Prop. 6.1: for a finite abelian group `G`, `A, B ⊆ G`, `1 ≤ t ≤ min(|A|, |B|)`,
`∑_{i=1}^{t} |A +_i B| ≥ t·min(|G|, |A| + |B| − D − t)`, `D` the largest proper subgroup size.
With it: `mainTheorem_GR : GreenRuzsa61 → MainTheorem (47/10⁶)` (`θ₃ ≥ 1/3 + 4.7·10⁻⁵`) and
`mainTheoremK{4,…,12}_GR : GreenRuzsa61 → MainTheoremK k (1/k + c_k)` with
`c_4 = 3.70·10⁻⁵` (`mainTheoremK4_GR'`), `c_5 = 1.437·10⁻⁵`, `c_6 = 8.39·10⁻⁶`, `c_7 = 5.03·10⁻⁶`, `c_8 = 2.51·10⁻⁶`,
`c_9 = 2.03·10⁻⁶`, `c_10 = 1.35·10⁻⁶`, `c_11 = 1.01·10⁻⁶`, `c_12 = 6.7·10⁻⁷`; and
`thetaK_gt_GR : GreenRuzsa61 → ∀ k ≥ 4, ∃ γ > 0, MainTheoremK k (1/k + γ)`.
To make these unconditional one would formalize Prop. 6.1. Its proof rests on Kneser's theorem;
Mathlib has Cauchy–Davenport for arbitrary groups (`Combinatorics/Additive/CauchyDavenport.lean`)
but, as of this build, not Kneser's theorem, so this is a real but finite and elementary project.
