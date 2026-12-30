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

## Above `1/k` for `4 ≤ k ≤ 12`, given Green–Ruzsa (30 Dec 2026)

With Green–Ruzsa Prop. 6.1 as a named hypothesis (`hGR : GreenRuzsa61`, an argument, not an axiom;
see `docs/GREEN_RUZSA.md`), the following are proved (standard axioms):

| `k` | Theorem | Gain over `1/k` | Level `L`, fibre threshold, fibre gain |
|---|---|---|---|
| 4 | `mainTheoremK4_GR' : GreenRuzsa61 → MainTheoremK 4 (1/4 + 370/10⁷)` (`KGain4b.lean`; first version `mainTheoremK4_GR`: `333/10⁷`) | `3.70·10⁻⁵` | `2²⁸`, `1/400000`, `1/450` |
| 5 | `mainTheoremK5_GR : … MainTheoremK 5 (1/5 + 1437/10⁸)` | `1.437·10⁻⁵` | `2³⁶`, `1/400000`, `1/700` |
| 6 | `mainTheoremK6_GR : … MainTheoremK 6 (1/6 + 839/10⁸)` | `8.39·10⁻⁶` | `2³⁶`, `1/400000`, `1/1200` |
| 7 | `mainTheoremK7_GR : … MainTheoremK 7 (1/7 + 503/10⁸)` | `5.03·10⁻⁶` | `2³⁶`, `1/400000`, `1/2000` |
| 8 | `mainTheoremK8_GR : … MainTheoremK 8 (1/8 + 251/10⁸)` | `2.51·10⁻⁶` | `2³⁶`, `1/400000`, `1/4000` |
| 9 | `mainTheoremK9_GR : … MainTheoremK 9 (1/9 + 203/10⁸)` | `2.03·10⁻⁶` | `2⁴⁰`, `1/4000000`, `1/4000` |
| 10 | `mainTheoremK10_GR : … MainTheoremK 10 (1/10 + 135/10⁸)` | `1.35·10⁻⁶` | `2⁴⁰`, `1/4000000`, `1/6000` |
| 11 | `mainTheoremK11_GR : … MainTheoremK 11 (1/11 + 101/10⁸)` | `1.01·10⁻⁶` | `2⁴⁰`, `1/4000000`, `1/8000` |
| 12 | `mainTheoremK12_GR : … MainTheoremK 12 (1/12 + 67/10⁸)` | `6.7·10⁻⁷` | `2⁴⁰`, `1/4000000`, `1/12000` |

The gain is `(49/50)·min(Π(L)/16, σ(L)·c_k) − (errors)`; `σ(L)c_k` binds in every row. The two new
local ingredients: Theorem W with Green–Ruzsa's bound for `P` (no factor `4μ − 1`, so fibres of
density `≈ 1/k` gain), and a Step 4(b) for `k ≥ 4` colours (`two_point_gainK`: a two-point box with
an almost monochromatic point gains `1/16`). Files `KGainLocal.lean`, `KGain4.lean`, `KGainMain.lean`
(including `TR.targetGK_uniform`), `KGainGen.lean` (generic in `k`), `KGain58.lean`, `KGain912.lean`,
`TheoremWG4.lean` … `TheoremWG12.lean`. Larger `k` needs a larger `L`: the fibre theorem compares
Green–Ruzsa's `≈ m·μ³` (`μ ≈ 1/k`) with the errors `t + e + V^{1/2}`, `e, V^{1/2} ≈ L^{-1/2}`.
**All `k`:** `thetaK_gt_GR : GreenRuzsa61 → ∀ k ≥ 4, ∃ γ > 0, MainTheoremK k (1/k + γ)` and the union
form `thetaK_gt_union_GR` (`KGainAll.lean`): a one-piece fibre theorem with symbolic constants and
`L = 16^j` chosen from `k`; `γ` is positive but not evaluated (see `docs/GREEN_RUZSA.md`).
So, given Green–Ruzsa, `1/k < θ_k` for every `k ≥ 3`.

Without the hypothesis, the following (written before 30 Dec) still describes the unconditional state.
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
