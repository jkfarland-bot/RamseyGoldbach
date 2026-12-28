# RamseyGoldbach

Lean 4 / Mathlib formalization of the **3-colour Ramsey–Goldbach theorem**:

> For every colouring of the primes with three colours `C₁, C₂, C₃`, the set `⋃ᵢ (Cᵢ + Cᵢ)` of even numbers that
> are a sum of two primes of the same colour has lower density at least `1/3 + γ` among the even numbers, with
> `γ = Π(L₁) c'/4 > 0` (certified in the source note as `γ ≥ 1.086599 · 10⁻¹⁰`), uniformly in the colouring.

Source: research note `NOTE_THETA3_v1_1` (Farland, 25 Dec 2026; produced with AI assistance, not yet refereed).
The baseline is `1/3`, the truth is at most `1/2`, and the statement fails for a single colour class.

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
| `Π(L₁) ≥ 10⁻¹⁴` (Chebyshev: primes in `(n, 2n]` divide `C(2n,n) ≤ 4ⁿ`; `1 − 2/l ≥ e^{−2/(l−2)}`) | `PiBound.lean` | **proved** |
| **Theorem T**: `theoremT : TheoremT gammaNote` (every 3-colouring of the units mod `M`, `4 ∣ M`, covers `≥ (1/3 + Π(L₁)c'/4)|E_M|` even classes) | `TheoremT.lean` | **proved**, unconditional |
| **Proposition 3.6** (`T^{pop-rob}`): `prop36 : Prop36`. Units deleted up to share `ε₀`, popularity threshold `τ(D) r_Q(c)`, gain `γ = Π(L₁)c'/4` | `RobustAssembly.lean`, `Prop36.lean` | **proved** (no fill step: Theorem W is used down to `m ≥ 0.333`) |
| **Lemma K** (kernels on `ZMod M`): `β = w⋆w/(∑w)²` with `w(t) = exp(-|t|/T - A∑_{θ∈S} sin²(πθt/M))`. (a) `β > 0`, even, `∑β = 1`; (b) `β̂ = ŵ²/(∑w)² ∈ [0,1]`, `∑_ξ β̂ = M β(0) ≤ M/∑w`, `∑w ≥ T n^{-|S|} e^{-1-A|S|π²/n²}`; (c) `e^{-ω(k)}β(t) ≤ β(t+k) ≤ e^{ω(k)}β(t)`; (d) mass off the Bohr set `≤ 2e^{-Aρ²}(2+4T)²/(∑w)²`, `1-β̂(θ) ≤ 2(πρ + mass off)`; (e) moments and tails | `Kernel.lean` | **proved** |
| **Lemma TR, Steps 1–2** (on `G = ZMod (W·M')`, fibres `ZMod M'`): (R) on a grid `∑_{k<N'} |S(k/N')|³ ≤ C N' X²` for `N' ≥ X²`; smoothing `sm β f(x) = ∑_t β(t) f(x − Wt)` with `(sm β f)^ = f̂·β̂`; majorant `sm β Λ' ≤ ϖ(1 + β(0)B)` and the matching lower bound from the Lemma P-shaped fibre bound; large spectrum: a maximal separated net has `≤ 192πC/κ⁴` points | `RestrictionGrid.lean`, `TRSetup.lean`, `TRMajorant.lean`, `TRSpectrum.lean` | **proved** |
| **Lemma TR, Steps 3–7 and the fixed scale**: energy increment on the iterated frequency sets, Dirichlet cofactor `k₀ ≤ Q₀` and Bohr set, stability (‡), good units, TR1 per window `[2P₀, 2P₀+Q)` (`Q = W k₀`), TR2 (Chebyshev); `tr_fixed`: many even `N < 2X` have `∑_j f_j⋆f_j(N) ≥ c* X`; the constants exist (`exists_TRPar`) | `TRCompare.lean` … `TRFixedX.lean`, `TRParExists.lean` | **proved** |
| **Assembly**: Prop 3.6 at `Q = W_L k₀` (smooth/rough split), colour parts `f_j = Λ'·1[col = j]`, `∑_j f_j⋆f_j(N) ≤ log²N · r_mono(N)`, Lemma P ⇒ fibre uniformity | `TRCore.lean`, `TRColour.lean`, `TRMain.lean` | **proved** |
| `Target`: (R) ∧ Lemma P ⇒ Main Theorem (`target : Target`) | `TRMain.lean` | **proved** (standard axioms) |
| **Larger gain** `targetR : TargetR`: the same with `γ_R = (9/20)Π(10¹⁶)·2.5·10⁻⁴ ≥ 6.889·10⁻⁸` (634 × the note's γ), via a piecewise Theorem W and `L₁ = 10¹⁶`; see `docs/GAIN.md` | `TheoremW.lean`, `PiBound.lean`, `Prop36.lean`, `TRMain.lean` | **proved** (standard axioms) |
| **More colours**: `θ₂ ≤ 1/2`, `θ_k ≤ 1/3` (k ≥ 4), `θ_k ≤ 4/15` (k ≥ 8) by residue colourings; lower bounds for `k ≥ 4` need a new core input, see `docs/K_COLOURS.md` | `KColours.lean` | **proved** (standard axioms) |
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
| **What is left**: `targetR_of_lemmaP : LemmaP → MainTheorem gammaR` (and `targetR_of_minor : LemmaPMinor → MainTheorem gammaR`). **(R) is proved**: `restrictionR : RestrictionR` (Green–Tao Prop 4.2 at `p = 3`, via `gtSmallQ`, the small-`q` count (4.5), proved by an elementary route: Fejér majorant, `|c_q(t)| ≤ τ(q) gcd(q,t)`, Parseval for a set, Hölder with `p = 25/24`, moments of `d_X`). Only `LemmaPMinor`, the minor-arc part of Lemma P (Vinogradov + Siegel–Walfisz), stays open | `SmallQ.lean`, `SelbergCount.lean`, the `Selberg*.lean`, `Divisor*.lean`, `LemmaPMajor.lean` files | **proved** (standard axioms); one hypothesis open |

All proved results use only the standard axioms (`verification/axioms.log`). See `docs/STATEMENT_AUDIT.md`.

### What is assumed

Originally two inputs from analytic number theory were stated as named hypotheses. Since 26 Dec the first is
**proved in Lean** (`restrictionR`, `SmallQ.lean`); only the second remains assumed:

* `RestrictionR`: the `L³` restriction estimate for the primes (Bourgain; Green, *Roth's theorem in the primes*,
  Thm 2.1; Green–Tao, Prop 4.2). **Proved**: `restrictionR : RestrictionR`, standard axioms.
* `LemmaP`: Fourier uniformity of `Λ` in reduced classes mod a fixed `W` (Siegel–Walfisz and Vinogradov's minor-arc
  bound; proved in the note, §4.2). **Reduced** (27 Dec) to two textbook theorems: `lemmaP_of_SW_vino :
  SWBound → VinoBound → LemmaP` (Siegel–Walfisz, Davenport ch. 22; Vinogradov's estimate, Davenport ch. 25, proved
  in the Tau Ceti project, and now proved here from it: `targetR_of_SW : SWBound → MainTheorem gammaR`).

## Roadmap

**Phase 2: Theorem T (prime-free, no hypotheses).** In order:
1. Fourier analysis on `ZMod n`: Plancherel, convolution, additive energy (**done**); the fourth-moment facts (F1)–(F3).
2. The weight `ν = 1_U |G|/|U|` on a sparse group (all prime factors `> L`): Ramanujan sums (Möbius form **done**; closed form `c_N(k) = μ(q)φ(N)/φ(q)` next), then `η = ∏(1 + u_l³) - 1` and `η ≤ exp(S₃) - 1` (**done**); the explicit bound on `S₃` for primes `> L` remains.
3. Lemma E-pop and the reflection inequality Lemma R-pop (R-pop **done**).
4. Lemma V (variance of the three-weight average).
5. Theorem W, the weak sparse Kneser theorem `μ(C_{K₀}(A)) ≥ m + c'` for `L ≥ L₀`.
6. Lemma M (box mixture for the smooth part) and Proposition 3.6 (robust popular form).
7. Theorem T: first `∃ c > 0, TheoremT c`, then the explicit constant.

**Phase 3: transference.** Lemma K (positive-definite kernels), Lemma TR (transference–regularity), assembly:
`Target`.

## Build

```
lake exe cache get
lake build
lake env lean verification/Axioms.lean
```

Toolchain `leanprover/lean4:v4.38.0-rc2`, Mathlib `e7d43ba`.

## AI-assistance disclosure

The Lean code and documentation were written with AI assistance (Claude, Anthropic), directed by Joseph S. Farland
(ORCID 0009-0007-6809-804X).
