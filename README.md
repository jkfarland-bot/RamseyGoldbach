# RamseyGoldbach

A complete Lean 4 proof, with no hypotheses, of the **3-colour Ramsey–Goldbach theorem**:

> For every colouring of the primes with three colours `C₁, C₂, C₃`, the set `⋃ᵢ (Cᵢ + Cᵢ)` of even numbers that
> are a sum of two primes of the same colour has lower density at least `1/3 + γ_R` among the even numbers,
> uniformly in the colouring. Here `γ_R = (9/20) · Π(10¹⁶) · 2.5·10⁻⁴ > 0` with `Π(L) = ∏_{3 ≤ l ≤ L prime} (1 − 2/l)`;
> numerically `γ_R ≥ 6.889 · 10⁻⁸` (`docs/GAIN.md`; this decimal is not checked in Lean, while `Π(10¹⁶) ≥ 1/(2·10⁸)`, hence `γ_R ≥ 10⁻¹³`, is: `gammaR_lower`).

In fact a share `1/3 + γ_R − δ'` of the even `N ≤ Z` have at least `c N / log² N` monochromatic representations
(`MainTheorem gammaR`). Lean: **`targetR_unconditional : MainTheorem gammaR`** (`SiegelWalfisz.lean`) and its union
form `unionForm_of_mainTheorem`. Only the standard axioms are used (`propext`, `Classical.choice`, `Quot.sound`).

The baseline is `1/3`, the truth is at most `1/2` (`Ceiling.lean`), and the statement fails for a single colour class
(`SingleClass.lean`). Source: research note `NOTE_THETA3_v1_1` (Farland, 25 Dec 2026; produced with AI assistance,
not refereed). The Lean proof follows the note's route with a larger gain and a different treatment of some steps
(`docs/STATEMENT_AUDIT.md`, `docs/GAIN.md`).

**Dependencies.** Mathlib, and the [Tau Ceti](https://github.com/TauCetiProject/TauCeti) library for two analytic
inputs: Vinogradov's minor-arc estimate (`TauCeti.norm_primeExpSum_le`) and the uniform prime number theorem for
nonprincipal Dirichlet characters (`TauCeti.character_psi_le`), from which we prove Siegel–Walfisz. Tau Ceti proves
the latter from its exception-free zero-free region, which rests on its formal proof that Landau–Siegel zeros do not
exist. So the theorem here is unconditional as far as Lean's kernel is concerned, and it depends on that Tau Ceti
formalization, not on any statement we assume.

## Status

| Result | File | Status |
|---|---|---|
| Ceiling `θ₃ ≤ 1/2` (colouring by `p mod 4`) | `Ceiling.lean` | **proved** |
| The single-class form is false (colouring by `p mod 3`) | `SingleClass.lean` | **proved** |
| Residue model; monochromatic prime sums land in covered classes (`θ_k ≤ m_k(M)` direction) | `Residue.lean` | **proved** |
| `m₃(12) = 1/2` (exhaustive kernel check) | `SmallModuli.lean` | **proved** |
| Main Theorem ⇒ union form; non-vacuity bounds `γ ≤ 1/6`, `c ≤ 1/6` | `Statements.lean` | **proved** |
| Main Theorem, union form, Theorem T, the analytic inputs (R) and Lemma P | `Statements.lean` | **stated** |
| Fourier toolkit on `ZMod N` (convolution theorem, Parseval, additive energy) | `Fourier.lean` | **proved** |
| Lemma R-pop (reflection inequality, any finite abelian group) | `Reflection.lean` | **proved** |
| Ramanujan sums, Möbius form: `ft 1_U (k) = Σ_{d∣N} μ(d)(N/d)[dk = 0]` | `Ramanujan.lean` | **proved** |
| Energy of the units: `E(ZMod N) = Σ_z J(z)²` multiplicative (CRT), exact at prime powers | `SparseEnergy.lean` | **proved** |
| `𝔼(ν⋆ν)² = N·E/φ(N)⁴ = ∏_{p∣N}(1+(p-1)⁻³) = 1+η` and `1+η ≤ exp(S₃)` | `EnergyFormula.lean` | **proved** |
| (F1): `𝔼ν = 1`, `𝔼(ν⋆ν-1)² = η`, `μ{ν⋆ν>2} ≤ η`, `𝔼|ν⋆ν-1| ≤ √η` for `ν = 1_U·N/φ(N)` | `SparseWeight.lean` | **proved** |
| `S₃ = ∑_{l∈T}(l-1)⁻³ ≤ (1/8)(k₀⁻³+k₀⁻²/2)`, `k₀=⌈L/2⌉`, primes `> L ≥ 2`; so `1+η ≤ exp(that)` | `CubeSum.lean` | **proved** |
| (F2): for `0 ≤ d ≤ ν`: `‖d⋆d‖₂² ≤ 1+η`, `‖d⋆ν−𝔼d‖₂² ≤ ((1+η)η)^{1/2}` (≤ `(2η)^{1/2}` if `η ≤ 1`), `μ{d⋆ν > 𝔼d+s} ≤ ((1+η)η)^{1/2}/s²` | `SparseF2.lean` | **proved** |
| Lemma E-pop: for `0 ≤ d ≤ ν`, `m = 𝔼d`, `C = {d⋆d ≥ τ}`: `m² ≤ mμ(C) + τ + ((1+η)η)^{1/4}` | `EPop.lean` | **proved** |
| Lemma V (structural): `𝔼𝒮 = m`, `𝔼𝒮² = 𝔼 a(x)a(x')g(x−x')³`, `Var 𝒮 ≤ m²(𝔼w−1) + ((1+η)Var w)^{1/2}`, `w = g³` | `LemmaV.lean` | **proved** |
| Lemma V (explicit): `𝔼g^k = ∏_p (1+u)^{k-1}(u+(1-u)^k)`; for primes `> L ≥ 2`, `Var 𝒮 ≤ m²(e^{4s}−1) + (e^s(e^{26s}−1))^{1/2}`, `s = (1/8)(k₀⁻³+k₀⁻²/2)` | `Moments.lean` | **proved** |
| Theorem W steps (a)–(b): `Q = 𝔼 𝒮·I`, `Q ≥ mP − (Var 𝒮)^{1/2}`, R-pop normalised; for `C = C_τ`: `mP ≤ (1+m+m²)(mμ − m² + τ + e) + m²τ + (Var 𝒮)^{1/2}` | `WReflection.lean` | **proved** |
| Steps (c)–(d), new route: for `gcd(N,6)=1`, `0 ≤ f ≤ 1` of mean `μ`: `P ≥ μ(1−μ)(μ² − ((24μ+1)/28)²)` (three frequencies `k, 2k, 3k` + Parseval) | `KneserEnergy.lean` | **proved** |
| **Theorem W** (popular W-TK): `μ(C_{K₀}(a)) ≥ m + c'` for `m ∈ [0.333, 23/24]`, `gcd(N,6)=1`, `e ≤ 10⁻⁶`, `(Var 𝒮)^{1/2} ≤ 5·10⁻⁶` | `TheoremW.lean` | **proved** |
| Box mixtures: `∑ρ(x,y)F(x,y) = ∑_ω w_ω|B_ω|⁻²∑_{u,v∈B_ω}F(u,v)`; Step 4(b) of Prop 3.6: `∑ρ ∑_j α_jα_j ≥ 1/3 − (2/3)avg β + (Π'/32)h` | `BoxMixture.lean` | **proved** |
| **Lemma M** (box mixture for the smooth part): for every `W` with `4 ∣ W` a box system on `ZMod W` with (M1)–(M4), two-point boxes on an event of probability `Π' = ∏_{odd l∣W}(1−2/l)` | `BoxSys.lean`, `LocalGen.lean`, `LemmaM.lean` | **proved** |
| Step 1 (F1) `𝔼1_C ν⋆ν ≤ μ(C) + η^{1/2}`; Step 4(a): a fibre of density `> 23/24` has `μ(C_{K₀}) ≥ 1 − e₆` | `FibreBounds.lean` | **proved** |
| **Proposition 3.6 with `Γ = U`** (box level): on `R × ZMod N`, covered share of `E × ZMod N` `≥ 1/3 + Π'c'/2 − η^{1/2} − e₆` | `Assembly.lean` | **proved** |
| `Π(L₁) ≥ 1/(2·10⁸)` with `L₁ = 10¹⁶` (`PiL_L1_ge`; Chebyshev: primes in `(n, 2n]` divide `C(2n,n) ≤ 4ⁿ`; `1 − 2/l ≥ e^{−2/(l−2)}`) | `PiBound.lean` | **proved** |
| **Theorem T**: `theoremT : TheoremT gammaR` (every 3-colouring of the units mod `M`, `4 ∣ M`, covers `≥ (1/3 + γ_R)|E_M|` even classes; the note's weaker gain is `theoremT_note : TheoremT gammaNote`) | `TheoremT.lean` | **proved**, unconditional |
| **Proposition 3.6** (`T^{pop-rob}`): `prop36 : Prop36`. Units deleted up to share `ε₀`, popularity threshold `τ(D) r_Q(c)`, gain `γ_R = (9/20)Π(L₁)c'` | `RobustAssembly.lean`, `Prop36.lean` | **proved** (no fill step: Theorem W is used down to `m ≥ 0.333`) |
| **Lemma K** (kernels on `ZMod M`): `β = w⋆w/(∑w)²` with `w(t) = exp(-|t|/T - A∑_{θ∈S} sin²(πθt/M))`. (a) `β > 0`, even, `∑β = 1`; (b) `β̂ = ŵ²/(∑w)² ∈ [0,1]`, `∑_ξ β̂ = M β(0) ≤ M/∑w`, `∑w ≥ T n^{-|S|} e^{-1-A|S|π²/n²}`; (c) `e^{-ω(k)}β(t) ≤ β(t+k) ≤ e^{ω(k)}β(t)`; (d) mass off the Bohr set `≤ 2e^{-Aρ²}(2+4T)²/(∑w)²`, `1-β̂(θ) ≤ 2(πρ + mass off)`; (e) moments and tails | `Kernel.lean` | **proved** |
| **Lemma TR, Steps 1–2** (on `G = ZMod (W·M')`, fibres `ZMod M'`): (R) on a grid `∑_{k<N'} |S(k/N')|³ ≤ C N' X²` for `N' ≥ X²`; smoothing `sm β f(x) = ∑_t β(t) f(x − Wt)` with `(sm β f)^ = f̂·β̂`; majorant `sm β Λ' ≤ ϖ(1 + β(0)B)` and the matching lower bound from the Lemma P-shaped fibre bound; large spectrum: a maximal separated net has `≤ 192πC/κ⁴` points | `RestrictionGrid.lean`, `TRSetup.lean`, `TRMajorant.lean`, `TRSpectrum.lean` | **proved** |
| **Lemma TR, Steps 3–7 and the fixed scale**: energy increment on the iterated frequency sets, Dirichlet cofactor `k₀ ≤ Q₀` and Bohr set, stability (‡), good units, TR1 per window `[2P₀, 2P₀+Q)` (`Q = W k₀`), TR2 (Chebyshev); `tr_fixed`: many even `N < 2X` have `∑_j f_j⋆f_j(N) ≥ c* X`; the constants exist (`exists_TRPar`) | `TRCompare.lean` … `TRFixedX.lean`, `TRParExists.lean` | **proved** |
| **Assembly**: Prop 3.6 at `Q = W_L k₀` (smooth/rough split), colour parts `f_j = Λ'·1[col = j]`, `∑_j f_j⋆f_j(N) ≤ log²N · r_mono(N)`, Lemma P ⇒ fibre uniformity | `TRCore.lean`, `TRColour.lean`, `TRMain.lean` | **proved** |
| `Target`: (R) ∧ Lemma P ⇒ Main Theorem (`target : Target`) | `TRMain.lean` | **proved** (standard axioms) |
| **Larger gain** `targetR : TargetR`: the same with `γ_R = (9/20)Π(10¹⁶)·2.5·10⁻⁴ ≥ 6.889·10⁻⁸` (634 × the note's γ), via a piecewise Theorem W and `L₁ = 10¹⁶`; see `docs/GAIN.md` | `TheoremW.lean`, `PiBound.lean`, `Prop36.lean`, `TRMain.lean` | **proved** (standard axioms) |
| **More colours**: `θ₂ ≤ 1/2`, `θ_k ≤ 1/3` (k ≥ 4), `θ_k ≤ 3/10` (k ≥ 6), `θ_k ≤ 4/15` (k ≥ 8), `θ_k ≤ 26/105` (k ≥ 12) by residue colourings; lower bounds for `k ≥ 4` need a new core input, see `docs/K_COLOURS.md` | `KColours.lean`, `KColoursR6.lean` | **proved** (standard axioms) |
| **Larger three-colour gain** (28 Dec): `mainTheorem_explicit : MainTheorem (1017/10⁹)`, i.e. `θ₃ ≥ 1/3 + 1.017·10⁻⁶` (about 15 × `γ_R`). `gammaS = (9/10)·min(Π(L₁)/32, σ(L₁)c')` keeps the factor `σ = φ(W₀)/W₀` that Prop 3.6 Step 3 had bounded by `Π'/2` (`prop36S`); the numeric bound uses an exact product over primes `≤ 2¹⁷` (`decide +kernel`) and the dyadic Chebyshev tail. True value of `gammaS` ≈ 3.4·10⁻⁶ | `GammaSLocal.lean`, `GammaSMain.lean`, `GammaSBound.lean` | **proved** (standard axioms) |
| **Two colours, `θ₂ = 1/2`** (28 Dec): `mainTheoremTwo : MainTheoremTwo` (every 2-colouring of the primes: for each `δ' > 0`, at least `(1/2 − δ')·Z/2` even `N ≤ Z` have `r_mono(N) ≥ c N/log² N`) and `theta2_eq_half` (union form, sharp by `p mod 4`). Local input `prop36_two` (Cauchy–Schwarz over the two colours on Lemma M's box mixture; no Kneser step), transference `tr_fixed_two` (the three-colour transference with an unused colour); residue form `theoremT_two` | `TwoLocal.lean`, `TwoTR.lean`, `TwoMain.lean`, `TwoRes.lean` | **proved** (standard axioms) |
| **Every `k`, `θ_k ≥ 1/k`** (30 Dec): `mainTheoremK k : MainTheoremK k (1 / k)` (every `k`-colouring of the primes: for each `δ' > 0`, at least `(1/k − δ')·Z/2` even `N ≤ Z` have `r_mono(N) ≥ c N/log² N`) and `thetaK_ge` (union form). Local input `KCol.prop36_K` (Cauchy–Schwarz over the `k` colours on Lemma M's box mixture), transference `tr_fixedK` (the `Fin k` version of `tr_fixed`); see `docs/K_COLOURS.md` | `KLocal.lean`, `KCore.lean`, `KSpectrum.lean` … `KFixedX.lean`, `KColourParts.lean`, `KMain.lean` | **proved** (standard axioms) |
| **Larger gains from Green–Ruzsa** (30 Dec): with Green–Ruzsa Prop. 6.1 as a named hypothesis `hGR : GreenRuzsa61` (argument, not axiom): `mainTheorem_GR : MainTheorem (47/10⁶)` (`θ₃ ≥ 1/3 + 4.7·10⁻⁵`, 46 × the unconditional gain), `mainTheoremK4_GR' : MainTheoremK 4 (1/4 + 370/10⁷)`, and `mainTheoremK{5,…,12}_GR` with gains `1.437·10⁻⁵, 8.39·10⁻⁶, 5.03·10⁻⁶, 2.51·10⁻⁶, 2.03·10⁻⁶, 1.35·10⁻⁶, 1.01·10⁻⁶, 6.7·10⁻⁷` over `1/k` (so `θ_k > 1/k` for `3 ≤ k ≤ 12` with these constants); and for **every** `k ≥ 4`: `thetaK_gt_GR : GreenRuzsa61 → ∀ k ≥ 4, ∃ γ > 0, MainTheoremK k (1/k + γ)` with union form `thetaK_gt_union_GR`. Green–Ruzsa replaces the Fourier bound whose factor `4μ − 1` killed `k ≥ 4`; see `docs/GREEN_RUZSA.md` | `GreenRuzsa.lean`, `TheoremWG.lean`, `TheoremWG4.lean` … `TheoremWG8.lean`, `GammaGLocal.lean`, `GammaGBound.lean`, `GammaGMain.lean`, `KGainLocal.lean`, `KGain4.lean`, `KGainMain.lean`, `KGainGen.lean`, `KGain58.lean`, `TheoremWG9.lean` … `TheoremWG12.lean`, `KGain912.lean`, `KGainAll.lean`, `TheoremWG4b.lean`, `KGain4b.lean` | **proved modulo `GreenRuzsa61`** (standard axioms) |
| **Single class**: some class `Cᵢ + Cᵢ` has upper even density `≥ (1/3 + γ_R)/3` under (R) and Lemma P | `SingleClassPos.lean` | **proved** (standard axioms) |
| **(R) from the Selberg sieve majorant**: `RestrictionSel → RestrictionR`, where `RestrictionSel` is Green–Tao's restriction estimate for the Selberg majorant (proved there without `L`-functions); see `docs/ANALYTIC_INPUTS.md` | `RestrictionSel.lean` (and `RestrictionGY.lean`, superseded) | **proved** (standard axioms); `RestrictionSel` itself not yet in Lean |
| **Selberg weights**: `|λ_d| ≤ 1`, `y_m = μ(m)/(φ(m)G(R))`, `∑ λλ/[d₁,d₂] = 1/G(R)`, and the mean `∑_{n≤N} β_R(n) ≤ N + R³` (Green–Tao's Lemma 4.1): the first steps toward `RestrictionSel` | `SelbergMean.lean` | **proved** (standard axioms) |
| **Fourier expansion of `β_R`** (Green–Tao Prop. 3.1(iii)–(iv)): `β_R(n) = ∑_{q ≤ R²} w(q) c_q(n)` with Ramanujan sums `c_q`, `w(1) = 1`, `w(q) = 0` for non-squarefree `q` and for `q > R²` | `SelbergFourier.lean` | **proved** (standard axioms) |
| **Fourier coefficients of `β_R` are small**: `|w(q)| ≤ τ(q)³/φ(q)` for squarefree `q` (Green–Tao (7.12)/(3.4) in a slightly weaker form, still `≪ q^{ε−1}`) | `SelbergCoeff.lean` | **proved** (standard axioms) |
| **(R) from Green–Tao's Proposition 4.2 verbatim**: `restrictionSel_of_GT : GTProp42 → RestrictionSel` (with `a_n = f(n)/β_R(n)` and the mean bound), so `targetR_of_GT_minor : GTProp42 → LemmaPMinor → MainTheorem gammaR`; also `β_R(n) ≤ R τ(n)²` | `SelbergGT.lean` | **proved** (standard axioms); `GTProp42` is a published theorem not yet in Lean |
| **Lemma P on the major arcs** with `L`-smooth denominators (including `ξ = 0` and `|ξ| ≤ D/Y`), from Mathlib's prime number theorem in progressions | `LemmaPZero.lean`, `LemmaPMajor.lean` | **proved** (standard axioms) |
| **Lemma P from Siegel–Walfisz and Vinogradov**: `lemmaP_of_SW_vino : SWBound → VinoBound → LemmaP`, hence `targetR_of_SW_vino : SWBound → VinoBound → MainTheorem gammaR`. Major arcs from Siegel–Walfisz at moduli `Wq ≤ (log X)¹¹` (the Gauss-type sum `G(a,q)` vanishes unless `(q, W) = 1`, then `|G| ≤ 1` and `φ(q) ≥ L`); minor arcs from Vinogradov via the additive characters mod `W` and Dirichlet's theorem. `SWBound` and `VinoBound` are worded exactly as Tau Ceti's `SiegelWalfiszBound` and `norm_primeExpSum_le` | `LemmaPArith.lean`, `LemmaPAbel.lean`, `LemmaPSW.lean`, `LemmaPMajorSW.lean`, `LemmaPVino.lean`, `LemmaPProof.lean` | **proved** (standard axioms); two named literature statements |
| **Vinogradov from Tau Ceti**: `vinoBound : VinoBound` (Tau Ceti `norm_primeExpSum_le`), `swBound_iff : SWBound ↔ TauCeti.SiegelWalfiszBound`; so **`targetR_of_SW : SWBound → MainTheorem gammaR`**: the main theorem rests on the Siegel–Walfisz theorem alone | `LemmaPTauCeti.lean` | **proved** (standard axioms); one named literature statement |
| **Siegel–Walfisz proved**: `swBound : SWBound`, by orthogonality of characters (`abs_psiRes_sub_le`) from Tau Ceti's uniform prime number theorem for nonprincipal characters (`TauCeti.character_psi_le`, exception-free Iwaniec–Kowalski Thm 5.27) and the prime number theorem with de la Vallée Poussin error; hence **`lemmaP : LemmaP`** and **`targetR_unconditional : MainTheorem gammaR`** | `SiegelWalfisz.lean` | **proved, unconditional** (standard axioms) |
| **Conditional forms kept** (nothing is left open): `targetR_of_lemmaP : LemmaP → MainTheorem gammaR` and `targetR_of_minor : LemmaPMinor → MainTheorem gammaR`. **(R) is proved**: `restrictionR : RestrictionR` (Green–Tao Prop 4.2 at `p = 3`, via `gtSmallQ`, the small-`q` count (4.5), proved by an elementary route: Fejér majorant, `|c_q(t)| ≤ τ(q) gcd(q,t)`, Parseval for a set, Hölder with `p = 25/24`, moments of `d_X`). `lemmaP : LemmaP` is now proved (row above), so these conditional forms are no longer needed | `SmallQ.lean`, `SelbergCount.lean`, the `Selberg*.lean`, `Divisor*.lean`, `LemmaPMajor.lean` files | **proved** (standard axioms) |
| **New ceilings** (1 Jan): `θ_k ≤ 11/42` (k ≥ 10), `17/70` (k ≥ 14), `87/385` (k ≥ 20), `83/385` (k ≥ 28) by residue colourings mod 420 and of U_1155; see `docs/RESIDUE_THEOREMS.md` | `KColoursR10.lean`, `KColours4620.lean` | **proved** (standard axioms) |
| **Residue theorems** (1 Jan, residue form only, not statements about θ): Theorem A `oddHit_two` (g(q,2) = 1 − 1/p_min, every odd q); Lemma 1 `missed_no_clique`; Theorem B (m₄ ≥ 1/3) for 2^a p^e and 4 p^e r^f; R3 (m₃ = 1/2) for 2^a p^e and for 2^a N with 2N ≤ 3φ(N), so every 2^a 3^b; see `docs/RESIDUE_THEOREMS.md` | `OddResidue*.lean`, `LemmaSProof.lean`, `Clique*.lean`, `R3*.lean` | **proved** (standard axioms) |

All proved results use only the standard axioms (`verification/axioms.log`). See `docs/STATEMENT_AUDIT.md`.

### What is assumed

Nothing for the main results. The two analytic inputs first stated as named hypotheses are proved:

* `RestrictionR`, the `L³` restriction estimate for the primes (Bourgain; Green; Green–Tao Prop 4.2):
  `restrictionR` (`SmallQ.lean`), by an elementary route.
* `LemmaP`, Fourier uniformity of `Λ` in reduced classes mod `W`: `lemmaP` (`SiegelWalfisz.lean`), from Siegel–Walfisz
  (`swBound`) and Vinogradov (`vinoBound`), both via Tau Ceti as described above.

The larger gains of `docs/GREEN_RUZSA.md` (`mainTheorem_GR`, `mainTheoremK4_GR` … `mainTheoremK12_GR`) take
Green–Ruzsa Prop. 6.1 (`GreenRuzsa61`, a published theorem not yet in Lean) as an explicit hypothesis.

## Build

```
lake exe cache get
lake build
./scripts/print-axioms.sh        # axioms of every listed theorem (list: verification/axioms.txt)
./scripts/verify-comparator.sh   # Palomar's check: Challenge.lean vs Solution.lean, Lean kernel + con-ron (run as non-root)
```

Toolchain `leanprover/lean4:v4.38.0-rc2`, Mathlib `3b556f8`, Tau Ceti `28c6021`. Tau Ceti is built from source
(about 16,000 modules with its Mathlib share; the whole build is about 24,000 jobs). On Linux, raise the memory-map
limit first (`sudo sysctl -w vm.max_map_count=1048576`): the default 65,530 is too small for the import tree.

## Palomar

`Challenge.lean` (with `Challenge/Basic.lean`) states the theorem using Mathlib alone, with `sorry`; `Solution.lean`
proves the same statements from the library; `comparator.json` and `formalization.yaml` describe the entry. Every
`.lean` file uses the `module` header, as Palomar requires. `lake comparator` accepts the solution locally with the
Lean kernel and con-ron (`scripts/verify-comparator.sh`).

## How to cite

See `CITATION.cff`. Farland, Joseph S., *RamseyGoldbach: a Lean 4 proof of the 3-colour Ramsey–Goldbach theorem*,
software, version v1.0.0, 2026 (Zenodo DOI to be added on release).

## AI-assistance disclosure

The mathematics of the source note, the Lean code and the documentation were developed with the AI assistant Claude
(Anthropic) under the direction of Joseph S. Farland (ORCID 0009-0007-6809-804X), who is responsible for the content.
Correctness of the proofs rests on Lean's kernel; the statements were audited by AI models
(`docs/STATEMENT_AUDIT.md`), and no external human reviewer has checked the statements or the source note.
