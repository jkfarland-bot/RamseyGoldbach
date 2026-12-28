# The gain over 1/3

The formalization now proves the Main Theorem with

  γ_R = (9/20) · Π(L₁) · c',  L₁ = 10¹⁶,  c' = 2.5·10⁻⁴,

where Π(L) = ∏_{3 ≤ l ≤ L prime} (1 − 2/l). This gives **γ_R ≥ 6.889·10⁻⁸**, about 634 times the note's value γ = 1.086599·10⁻¹⁰. The note's theorem (`target : Target`) is still proved, now as a corollary (`gammaNote_le_gammaR`, `mainTheorem_mono`).

## Where the factor 634 comes from

| change | note (v1.1) | Lean now | factor |
|---|---|---|---|
| Theorem W gain `c' = K₀` | 1.5·10⁻⁶ | 2.5·10⁻⁴ | 167 |
| `L₁` | 1.86·10²³ | 10¹⁶ | Π: 2.11 |
| share of `Π c'` kept as γ | 1/4 | 9/20 | 1.8 |

1. **Theorem W** (`TheoremW.lean`). The note bounded the left side of the W-TK inequality, `m·μ(1−μ)(4μ−1)(52μ+1)/784`, by the product of each factor's worst case over the whole range (about 3.6·10⁻⁵). That forced `c' ≈ 10⁻⁶`. The Lean proof splits μ into four intervals (`theoremW_piece`). In each interval it uses the true size of the left side and of the right side `(1+m+m²)(mc'+c'+e) + m²c' + V^{1/2}`. The binding case is `m = 1/3`, where the left side is about 5.7·10⁻⁴ and the right side about 2.04c'. The largest value that works with the same smallness hypotheses (`e ≤ 10⁻⁶`, `V^{1/2} ≤ 5·10⁻⁶`) is about 2.6·10⁻⁴, so 2.5·10⁻⁴ is used.
2. **`L₁`**. In the note, `L₁` was forced by the fill error `e₅ = 64(2η)^{1/2}/K₀²`. The Lean Proposition 3.6 has no fill step (PR 17), and the remaining errors are `η^{1/2} + e₆ ≤ 10⁻¹⁴` once all primes of the cofactor exceed `10¹⁶` (`small_err`). The gain margin is checked against the Chebyshev bound `Π(10¹⁶) ≥ 5·10⁻⁹` (`PiL_L1_ge`), not the true value `6.12·10⁻⁴`. A sharper lower bound for Π in Lean would allow `L₁ ≈ 5·10¹¹` (the hypothesis `e ≤ 10⁻⁶` of Theorem W needs `(2L)^{-1/2} ≤ 10⁻⁶`), a further factor of about 1.9.
3. **Share kept.** Proposition 3.6 yields `Π c'(1/2 − 1/32 − 2001c'/128)` minus the errors. The note kept `1/4`; the Lean proof keeps `9/20` (`gain_arith`).

## The value

`Π(10¹⁶) ≥ 4C₂(e^{−γ_E}/log L)²(1 − 1/log²L)² ≥ 6.1240·10⁻⁴` (same Dusart-based bound as the note's s.5.2, `C₂ ≥ 0.6601612`; a direct product over the primes to 10⁷ with a Mertens tail gives 6.133·10⁻⁴). So `γ_R ≥ 6.8895·10⁻⁸`. As in the note, this decimal value is not checked in Lean: Lean proves `MainTheorem gammaR` with `gammaR` defined as the exact product.

## What would give more

- Theorem W itself: the method gives `m + c'`, against the expected `min(1, 2m) − o(1)`. The remaining loss is structural (CONJ FI in the note, s.8).
- A Mertens-quality lower bound for Π in Lean (factor about 1.9 through `L₁ ≈ 5·10¹¹`).
- Keeping more of `Π c'/2` by shrinking `Kpop` (the popularity level); at most another factor 1.1.

## The true density: a search for bad colourings

The proved range is `1/3 + 6.9·10⁻⁸ ≤ θ₃ ≤ 1/2`. To see where `θ₃` really lies we searched, by
simulated annealing, for 3-colourings of the primes up to `N = 6000` and `N = 20000` that leave as many
even numbers in `[N/2, N]` uncovered as possible (a finite proxy for the lower density; not a proof).

* The colouring by `p mod 12` covers 0.4997 (N = 6000) and 0.4999 (N = 20000) of those even numbers,
  and is a local minimum: annealing started from it recoloured no prime.
* Random starting colourings stayed at coverage 1.0.
* Nothing below 1/2 was found.

This is consistent with `θ₃ = 1/2`, so the proved gain is far from the truth. The gap is in the
method (Theorem W's constant and Π(L₁) in Lemma M), not in an example.
