# The two analytic inputs: what is in reach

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

* **Done (this PR):** `RestrictionGY.lean` states `RestrictionGY`, the exponent-3 restriction estimate
  for functions bounded by the Goldston–Yıldırım majorant
  `ν_R(n) = (∑_{d∣n, d≤R} μ(d) log(R/d))² / log R`, `R = ⌊X^{1/4}⌋`, and proves
  `restrictionR_of_GY : RestrictionGY → RestrictionR` (primes `p > R` have `ν_R(p) = log R ≥ (log p)/8`;
  primes `≤ R` are negligible). Hence `targetR_of_GY : RestrictionGY → LemmaP → MainTheorem gammaR`.
* **Left:** a proof of `RestrictionGY`, following Green (Ann. Math. 2005, §4–6) or Green–Tao (2006):
  1. the mean `∑_{n≤N} ν_R(n) ≪ N` (an Euler-product computation; the Selberg sieve file has the
     main-term machinery);
  2. the Fourier transform of `ν_R` near `a/q`: `ν_R` is a combination of indicators of progressions
     `d₁d₂ ∣ n`, so `ν̂_R` is explicit; it is small unless `q` is small (Ramanujan sums are already in
     `Ramanujan.lean`);
  3. Bourgain's large-spectrum argument: for `|f| ≤ ν_R`, the number of `δ`-large Fourier coefficients
     is `≪ δ^{-2-ε}`, which gives the `L^p` bound for every `p > 2`, in particular `p = 3`.
  Each step is elementary. Our estimate is several weeks of Lean. The exact form of `RestrictionGY`
  (level `X^{1/4}`, no `W`-trick) should be checked against the papers before that work starts.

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
