# More colours: what is proved and what is missing

`θ_k` is the largest `δ` such that every `k`-colouring of the primes has `⋃ (Cᵢ + Cᵢ)` of lower even
density at least `δ`. The repository proves `θ₃ ≥ 1/3 + γ_R` under (R) and Lemma P, and `θ₃ ≤ 1/2`;
`θ₂ = 1/2` (`theta2_eq_half`, `TwoMain.lean`); and `θ_k ≥ 1/k` for every `k ≥ 1` (`thetaK_ge`,
`mainTheoremK k : MainTheoremK k (1 / k)`, `KMain.lean`).

## Ceilings (proved, `KColours.lean`, `KColoursR6.lean`, standard axioms)

| Colours | Colouring | Monochromatic sums of odd primes lie in | Ceiling |
|---|---|---|---|
| 2 | `p mod 4` | `N ≡ 2 (mod 4)` | `θ₂ ≤ 1/2` (and `θ₂ ≥ 1/2`: `mainTheoremTwo`, `TwoMain.lean`, so `θ₂ = 1/2`) |
| ≥ 4 | `p mod 4`, `[p ≡ 2 mod 3]` | `N ≡ 2, 10 (mod 12)` | `θ_k ≤ 1/3` |
| ≥ 6 | `p mod 4`, `p mod 3`, and `[p mod 5 ∈ {3,4}]` only when `p ≢ 2 mod 3` (rule R6, `col6`) | 9 classes mod 60: `N ≡ 2 (mod 4)` and `N ≡ 1 (mod 3)`, or `N ≡ 2 (mod 3)` and `5 ∤ N` | `θ_k ≤ 3/10` (`thetaK_le_three_tenths`) |
| ≥ 8 | adds `[p mod 5 ∈ {3,4}]` | 8 classes mod 60 | `θ_k ≤ 4/15` |
| ≥ 12 | `p mod 4`, `p mod 3`, `[p mod 5 ∈ {3,4}]`, and `[p mod 7 ∈ {4,5,6}]` only when `p ≢ 2 mod 3` (rule R12, `col12`) | 52 classes mod 420 | `θ_k ≤ 26/105` (`thetaK_le_twentysix_over_105`) |

The pattern continues: with the odd primes `3, 5, …, p_s` and `2^{s+1}` colours (a "half system"
mod each `p_i`, plus `p mod 4`), every monochromatic sum avoids `0 mod p_i` and half of the classes
mod 4, so `θ_{2^{s+1}} ≤ (1/2) ∏_{i ≤ s} (1 − 1/p_i) → 0`. Only `s ≤ 2` is formalized. Rules R6 and R12 couple
the primes: the two branches `p ≡ 1` and `p ≡ 2 (mod 3)` hit disjoint slices (`N ≡ 2` resp. `1 mod 3`), so
the extra half-system need only be spent on one branch, giving `(1/6)(1 + 4/5) = 3/10` with 6 colours and
`(1/6)(4/5)(1 + 6/7) = 26/105` with 12. (Residue optima found by SAT, 30 Dec: 3/10 is the exact optimum
for 6 colours mod 60, 120 and 420.) These are
upper bounds only; for `k = 3` the best colouring we know (mod 12) also gives `1/2`, and a simulated
annealing search on primes up to 20,000 found nothing below it (`docs/GAIN.md`).

## Lower bounds for every `k`: `θ_k ≥ 1/k` (proved, `KMain.lean`)

`mainTheoremK k : MainTheoremK k (1 / k)`: for every `δ' ∈ (0, 3/100]` there are `c > 0` and `Z₀`
such that for every `k`-colouring of the primes and every `Z ≥ Z₀`, at least `(1/k − δ')·Z/2` even
`N ≤ Z` have `r_mono(N) ≥ c N / log² N`. `thetaK_ge col`: the union `⋃ᵢ (Cᵢ + Cᵢ)` has lower even
density `≥ 1/k`. Standard axioms only (`verification/axioms.txt`).

* **Local step** (`KCore.lean`, `KCol.prop36_K`): Cauchy–Schwarz over the `k` colours on Lemma M's box
  mixture gives a share `1/k − 2ε − K − √(exp(s3Bound L₁) − 1)` of popular even classes, with no
  Kneser input. The box machinery of `RobustAssembly.lean` / `Prop36.lean` is copied for `Fin k`
  (`KLocal.lean`).
* **Transference** (`KSpectrum`, `KStep6`, `KStep5`, `KClaimU`, `KIter`, `KMaj2`, `KFixedA`–`KFixedD`,
  `KWindows`, `KFixedX`; `tr_fixedK`): mechanical copies of the `Fin 3` files with `Fin k` (all copied
  names carry the suffix `K`; `TRPar`, `TRParExists` and the generic files are reused unchanged). The
  colour count enters at five places, each absorbed into a parameter: the restriction constant per
  colour is `3C/k` (so the large-spectrum count and TR2 keep `TRPar`'s `192πC/κ⁴` and `24κC`); the
  pigeonhole threshold is `(1 − 2δ)ϖ/k`; the goodness threshold is `εG/k⁴` (margin
  `3ϖ²/(4k²)` instead of `ϖ²/12`); the core is asked for share `1 − k⁴ε₀`; and the core popularity
  threshold is `k²(k+1)/36 · τ_f` (the `k + 1` pays for TR2's error `k·c_*X`). `KMain.lean` feeds
  `TRParExists` with `C := kC/3`, `ε₀ := ε/k⁴`, `τ_f := 36/(k²(k+1))·τ_2`.

This is the baseline `1/k`. Whether `θ_k > 1/k` for `k ≥ 4` is open here: Theorem W's gain has the
factor `4μ − 1`, which vanishes at `μ = 1/4`, so for `k = 4` it gives nothing, and for `k ≥ 5` it does
not apply in the range that matters. A gain needs a Kneser-type inequality without that factor, or a
Green–Ruzsa-type structure theorem for sets with small doubling in `(ZMod M)ˣ`. The ceilings above give
`θ_k ≤ 1/3` for `k ≥ 4` and `θ_k ≤ 4/15` for `k ≥ 8`, so `1/k ≤ θ_k ≤ 1/3` for `4 ≤ k ≤ 7`.

## Single class (`SingleClassPos.lean`)

`single_class_false`: for the colouring by `p mod 3`, no class `Cᵢ + Cᵢ` has lower even density above
`1/3`. What does hold, by pigeonhole: if the union has lower density `δ`, some class has **upper**
even density at least `δ/3` (`exists_class_upper`); under (R) and Lemma P this is `1/9 + γ_R/3`
(`exists_class_upper_of_target`).
