# Larger gains from Green–Ruzsa Prop. 6.1 (named hypothesis, 30 Dec 2026)

Everything in this file is proved in Lean with the standard axioms. The one published theorem that is
not yet formalized, **Green–Ruzsa Proposition 6.1**, appears as an explicit hypothesis
`hGR : GreenRuzsa61` in the statements. It is never an axiom (`verification/axioms.log`).

## Results

| Colours | Theorem | Statement | Size of the gain |
|---|---|---|---|
| 3 | `mainTheorem_GR` (`GammaGMain.lean`) | `GreenRuzsa61 → MainTheorem (47 / 10⁶)` | `θ₃ ≥ 1/3 + 4.7·10⁻⁵` (46 × `mainTheorem_explicit`) |
| 4 | `mainTheoremK4_GR'` (`KGain4b.lean`) | `GreenRuzsa61 → MainTheoremK 4 (1/4 + 370/10⁷)` | `θ₄ ≥ 1/4 + 3.70·10⁻⁵` (first version `mainTheoremK4_GR`, `KGainMain.lean`: `333/10⁷`) |
| 5 | `mainTheoremK5_GR` (`KGain58.lean`) | `GreenRuzsa61 → MainTheoremK 5 (1/5 + 1437/10⁸)` | `θ₅ ≥ 1/5 + 1.437·10⁻⁵` |
| 6 | `mainTheoremK6_GR` | `GreenRuzsa61 → MainTheoremK 6 (1/6 + 839/10⁸)` | `θ₆ ≥ 1/6 + 8.39·10⁻⁶` |
| 7 | `mainTheoremK7_GR` | `GreenRuzsa61 → MainTheoremK 7 (1/7 + 503/10⁸)` | `θ₇ ≥ 1/7 + 5.03·10⁻⁶` |
| 8 | `mainTheoremK8_GR` | `GreenRuzsa61 → MainTheoremK 8 (1/8 + 251/10⁸)` | `θ₈ ≥ 1/8 + 2.51·10⁻⁶` |
| 9 | `mainTheoremK9_GR` (`KGain912.lean`) | `GreenRuzsa61 → MainTheoremK 9 (1/9 + 203/10⁸)` | `θ₉ ≥ 1/9 + 2.03·10⁻⁶` |
| 10 | `mainTheoremK10_GR` | `GreenRuzsa61 → MainTheoremK 10 (1/10 + 135/10⁸)` | `θ₁₀ ≥ 1/10 + 1.35·10⁻⁶` |
| 11 | `mainTheoremK11_GR` | `GreenRuzsa61 → MainTheoremK 11 (1/11 + 101/10⁸)` | `θ₁₁ ≥ 1/11 + 1.01·10⁻⁶` |
| 12 | `mainTheoremK12_GR` | `GreenRuzsa61 → MainTheoremK 12 (1/12 + 67/10⁸)` | `θ₁₂ ≥ 1/12 + 6.7·10⁻⁷` |

**Every `k ≥ 4`** (`KGainAll.lean`): `thetaK_gt_GR : GreenRuzsa61 → ∀ k, 4 ≤ k → ∃ γ > 0,
MainTheoremK k (1/k + γ)`, and the union form `thetaK_gt_union_GR` (`∃ γ > 0, ∀ col : PrimeColouring k,
LowerEvenDensityGe (monoSums col) (1/k + γ)`). So, given Green–Ruzsa, `θ_k > 1/k` for every `k ≥ 3`
(`k = 3`: `mainTheorem_GR`); `θ₂ = 1/2` is sharp. The proof is uniform in `k`: a one-piece Theorem W
(`theoremWGgen`: gain `lo³/27648` for densities `≥ lo`, using `P ≥ μ³/288` at `θ = μ/3`), symbolic error
bounds at a level `L` with `s3Bound L ≤ δ⁸` (`small_he_gen`, `small_hv_gen`, `small_err_gen`), and
`Π(16^j) ≥ 0.005·e^{−j}`, `σ(16^j) ≥ 0.04·e^{−j/2}` (`PiL_pow_ge`, `SigL_pow_ge`, from the Chebyshev
blocks for every `k ≥ 17`); `L = 16^j` with `j = ⌈M(k)⌉ + 5`. The resulting `γ` is explicit but
astronomically small (`L` is doubly exponential in `k`); the table above gives the certified sizes.

`MainTheorem γ` (three colours) and `MainTheoremK k θ` are the statements of `Statements.lean` and
`KMain.lean`: for every `δ' ∈ (0, 3/100]` there are `c > 0` and `Z₀` such that for every colouring of
the primes and every `Z ≥ Z₀`, at least `(θ − δ')·Z/2` even `N ≤ Z` have `r_mono(N) ≥ c N/log² N`.
Before this work, `k = 3` had `γ = 1.017·10⁻⁶` (`mainTheorem_explicit`), and `k ≥ 4` had only `1/k`
(`mainTheoremK`).

## The hypothesis

`GreenRuzsa61` (`GreenRuzsa.lean`). B. Green and I. Z. Ruzsa, *Sum-free sets in abelian groups*,
Israel J. Math. 147 (2005), 157–188, Proposition 6.1 (a Kneser–Pollard-type inequality; also quoted as
Theorem D in D. Grynkiewicz, arXiv:0803.2601). For every finite abelian group `G`, finite `A, B ⊆ G`
and `1 ≤ t ≤ min(|A|, |B|)`:

    ∑_{i=1}^{t} |A +_i B|  ≥  t · min(|G|, |A| + |B| − D − t),

where `A +_i B = {z : z has at least i representations z = a + b, (a, b) ∈ A × B}` and `D` is the
size of the largest proper subgroup of `G` (`maxProperCard G`, `0` for the trivial group). In Lean
the inequality is stated in `ℤ`, so `|A| + |B| − D − t` may be negative (then it says nothing new).

**Wording against the source.** For a finite abelian group of order `n`, the largest proper subgroup
has index the smallest prime `p ∣ n`, so `D = n/p`, the form in which the paper writes it. Also
`∑_{i=1}^{t} |A +_i B| = ∑_z min(t, r_{A+B}(z))` (`sum_min_eq_sum_levels`, proved), the other common
form. The extra condition `1 ≤ t` loses nothing (at `t = 0` both sides are `0`). Seat VB
(30 Dec, `rg_push_1228/VB/REPORT.md`) checked the statement against the original through an automated
page reader: finite abelian `G`, `t ≤ min(|A|, |B|)`, `D` the largest proper subgroup, the same as
here. A verbatim check by a person is still advised before the result is cited.

**Not vacuous, not false on small cases.** `code/gr_test.py` (seat LG folder) checks the inequality
exactly on all of `ℤ/n` (`n ≤ 12`) and on `ℤ/2×ℤ/2`, `ℤ/2×ℤ/4`, `ℤ/3×ℤ/3`, `(ℤ/2)³`, `ℤ/2×ℤ/6`,
`ℤ/4×ℤ/4`, `ℤ/3×ℤ/6` with 400 random pairs `(A, B)` each and every admissible `t`: 23,909 instances,
no failure. For `ℤ/p` it is Pollard's theorem (`D = 1`). A false hypothesis would make the
theorems above vacuous; the tests and the literature say it is not false.

## How it is used

1. **Dense bound for Theorem W's `P`** (`chainP_ge`, `GreenRuzsa.lean`). For `ZMod N` with all prime
   factors `> L`, a set `C` of density `μ` and `1/L ≤ θ ≤ μ`:
   `P = Pr(c₁, c₂, c₃ ∈ C, c₁ − c₂ + c₃ ∉ C) ≥ μ(θ − 1/L)·min(1 − μ, μ − 1/L − θ)`. It replaces the
   Fourier bound `kneser_three`, whose factor `4μ − 1` vanishes at `μ = 1/4` (the reason `k ≥ 4` had
   no gain). Uses `D ≤ N/(L+1)` (`maxProperCard_le`) and `T = ⌊θN⌋`.
2. **Theorem W with Green–Ruzsa** (`TheoremWG.lean`, `TheoremWG4.lean` … `TheoremWG8.lean`): the
   chain bound `chain_bound_pop` with the new `P`, split into 3–5 exact pieces in `μ`. Gains:
   `k = 3`: `1/360` at threshold `1/4000`, `L = 2²³`, `m ∈ [0.333, 23/24]`; `k = 4`: `1/500` at
   `1/40000`, `L = 2²⁸`, `m ∈ [0.24975, 23/24]` (and `1/450` at `1/400000`, `theoremWG4b`); `k = 5, 6, 7, 8`: `1/700, 1/1200, 1/2000, 1/4000` at
   `1/400000`, `L = 2³⁶`, `m ≥ 0.999/k`; `k = 9, 10, 11, 12`: `1/4000, 1/6000, 1/8000, 1/12000` at
   `1/4000000`, `L = 2⁴⁰`. The error hypotheses `e`, `V^{1/2}` are discharged at `L`
   (`small_he*`, `small_hv*`), which is what forces `L` this large.
3. **Proposition 3.6.** `k = 3`: `prop36G` (as `prop36S`, keeping `σ = φ(W)/W`). `k ≥ 4`: `rcoreGK`
   (`KGainLocal.lean`): Steps 2–4 for `Fin k`, with a new Step 4(b): a two-point box containing a
   point with a colour of density `> 23/24` gains `1/16` in monochromatic mass over Cauchy–Schwarz
   for `k ≥ 4` (`two_point_gainK`, `box_boundGK`, `mono_boundGK`; exact minimum
   `(23k/24 − 2)²/(4k(k − 1))`). Share `1/k + min(Π(W)/16, σ(W)c_k) − 2002ε₀ − τ|W| − η^{1/2} − η − e₆`.
   Generic form `KCol.prop36GKgen` (`KGainGen.lean`); `k = 4` also directly as `KCol.prop36GK4`.
4. **Transference**: `TR.targetGK_uniform` (`KGainMain.lean`) is `targetK_uniform` with the prime-free
   core as a hypothesis; `mainTheoremK_GKgen` assembles it. `k = 3` uses `GammaGMain.lean` (copy of
   `GammaSMain.lean`).
5. **Numerics** (exact rationals, `norm_num`, `decide +kernel` products from `GammaSBound.lean`; no
   `native_decide`): `σ(2²³) ≥ 0.025616`, `Π(2²³) ≥ 0.001732`; `σ(2²⁸) ≥ 0.017143`,
   `Π(2²⁸) ≥ 0.0007752`; `σ(2³⁶) ≥ 0.010281`, `Π(2³⁶) ≥ 0.0002784`; `σ(2⁴⁰) ≥ 0.008301`,
   `Π(2⁴⁰) ≥ 0.0001813` (exact product over primes
   `≤ 2¹⁷`, Chebyshev dyadic blocks above, `exp` by `(1 − x/1024)^{1024}` squaring certificates).

## Why the gains are small (compared with the paper-level 3.6·10⁻³ and 3.9·10⁻³)

* The Lean error bounds for `e` and `V^{1/2}` are of size `L^{−1/2}` and must be below the fibre gain,
  so `L ≥ 2²³ … 2³⁶`, and `σ(L), Π(L)` (≈ `1/log L`, `1/log² L`) shrink.
* Step 4(b) keeps only the two-point boxes of Lemma M (`Π(W)/32` for `k = 3`, `/16` for `k ≥ 4`);
  for `k = 3` this is the binding term.
* The paper-level route (pair profiles, `F*`, `V*`, Theorem Q, restriction Claim 1) is not in Lean.

## Generators

All piece tables and certificates were produced by scripts in the seat folder
(`rg_push_1228/k4/LG/code/`: `gen_wg.py`, `gen_wg4.py`, `mk_wgk.py`, `mk_wgk40.py`, `powcert*.py`,
`mk_gen.py`, `mk_k58.py`, `mk_k912.py`); Lean re-checks every number.
