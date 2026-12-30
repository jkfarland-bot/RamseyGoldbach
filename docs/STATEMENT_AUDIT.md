# Statement audit (26 Dec 2026)

Every definition in `RamseyGoldbach/` compared line by line with `NOTE_THETA3_v1_1.md` (v17 run, 25 Dec 2026).

| Lean | Note | Verdict |
|---|---|---|
| `monoSums col` | `⋃ (Cᵢ + Cᵢ)`, ordered pairs, `p = q` allowed | matches |
| `rMono col N` | `r_mono(N)`, ordered pairs | matches |
| `LowerEvenDensityGe S δ` | lower density `≥ δ` among the even numbers (`Z/2` evens up to `Z`) | matches |
| `MainTheorem γ` | §1 Main Theorem | matches, with `Z` a natural number instead of a real (equivalent: changes the count by less than one even number, absorbed by `δ'`). At `N = 0, 1` Lean's `log 0 = 0` makes the condition trivially true; this adds at most one even number and is absorbed (see `evenCount_monoSums_ge`, which counts it). `c` depends on `δ'` only; `Z₀` comes before the colouring, so it is uniform in the colouring. |
| `UnionForm γ` | Corollary 1 | matches |
| `TheoremT c` | §3.5 Theorem T: `inf_{4∣M} m₃(M) ≥ 1/3 + c` | matches (`coverCount g = |E_M| - |D(g)|`; `x = y` allowed) |
| `evenClasses`, `IsCovered`, `missedSet`, `coverCount` | §2 residue model | matches |
| `PiL`, `cPrime`, `L1`, `gammaNote` | §1 constants | matches; the numerical bound `γ ≥ 1.086599·10⁻¹⁰` is **not** checked in Lean |
| `RestrictionR` | §4.2 (R) | matches |
| `LemmaP` | §4.2 Lemma P | matches for `L ≥ 3`. **Caught in audit:** without `3 ≤ L`, at `L = 0` Lean reads `2/L = 0`, so the hypothesis would be false and `Target` vacuous. Fixed. |
| `Target` | "(R) and Lemma P imply the Main Theorem with `γ = Π(L₁)c'/4`" | the formalization goal; **not proved yet** |

## Non-vacuity checks (proved)

* `le_sixth_of_unionForm`: `UnionForm γ → γ ≤ 1/6`, from the explicit colouring by `p mod 4` (`theta3_le_half`).
* `le_sixth_of_theoremT`: `TheoremT c → c ≤ 1/6`, from `m₃(12) = 1/2`.
* `unionForm_of_mainTheorem`: the Main Theorem implies the union form, so the two statements are linked as in the note.
* `single_class_false`: the single-class strengthening is false, so the union wording is necessary.

## Axioms

`verification/axioms.log`: every proved theorem uses only `propext`, `Classical.choice`, `Quot.sound`.
No `sorry`, `admit`, `axiom` or `native_decide` in the sources.

## SparseWeight.lean (fact F1)

| Lean | Paper | Check |
|---|---|---|
| `nu N x = if IsUnit x then N/φ(N) else 0` | `ν = 1_U · N/φ(N)` on `ZMod N` | matches; `NeZero N` so `N ≥ 1` |
| `nconv f g z = N⁻¹ ∑ₓ f x g(z-x)` | normalised convolution `(f⋆g)(z) = 𝔼ₓ f(x)g(z-x)` | matches |
| `mean_nu : 𝔼ν = 1` | mean of `ν` is 1 | non-vacuous: holds for every `N ≥ 1` |
| `mean_sq_sub_one : 𝔼(ν⋆ν-1)² = energyRatio N - 1` | (F1) `𝔼(ν⋆ν-1)² = η` | `energyRatio N = ∏(1+(p-1)⁻³)` by `energyRatio_eq_prod`; `N=2`: `η = 1` (`ν⋆ν` = 0 or 2 on `ZMod 2`) |
| `measure_nconv_gt_two_le` | `μ{ν⋆ν > 2} ≤ η` | Chebyshev, strict `>` as in the note |
| `mean_abs_sub_one_le` | `𝔼|ν⋆ν-1| ≤ √η` | Cauchy–Schwarz |

## CubeSum.lean (explicit S₃ bound)

| Lean | Paper | Check |
|---|---|---|
| `s3Bound L = (1/8)(1/k₀³ + 1/(2k₀²))`, `k₀ = (L+1)/2` (ℕ division) | `(1/8)(k₀⁻³ + k₀⁻²/2)`, `k₀ = ⌈L/2⌉` | `(L+1)/2 = ⌈L/2⌉` for natural `L` |
| `s3_le (hL : 2 ≤ L) T (hT : ∀ l ∈ T, l.Prime ∧ L < l)` | `S₃ ≤ …` for `T` a set of primes `> L` | hypothesis `L ≥ 2` is needed and implicit in the note: at `L = 1`, `T = {2}` gives `S₃ = 1 > 3/16`. Non-vacuous: `L = 2`, `T = {3,5,7}` gives `0.1453 ≤ 0.1875` |
| `energyRatio_le_exp_s3Bound` | `1 + η ≤ exp(S₃) ≤ exp((1/8)(k₀⁻³+k₀⁻²/2))` | `energyRatio N = 1 + η` (PR 5, PR 6); hypothesis = every prime factor of `N` exceeds `L`, exponents arbitrary |

## SparseF2.lean (fact F2)

| Lean | Paper | Check |
|---|---|---|
| hypotheses `∀ x, 0 ≤ d x` and `∀ x, d x ≤ nu N x` | `0 ≤ d ≤ ν` | matches |
| `mean_nconv_sq_le : 𝔼(d⋆d)² ≤ energyRatio N` | `∑_χ |d̂|⁴ = ‖d⋆d‖₂² ≤ ‖ν⋆ν‖₂² = 1+η` | physical-space form (Parseval not needed) |
| `mean_sq_nconv_sub_le : 𝔼(d⋆ν − 𝔼d)² ≤ √((1+η)η)` | `‖d⋆ν − 𝔼d‖₂² ≤ (2η)^{1/2}` | sharper; equals the note's form when `η ≤ 1` (`mean_sq_nconv_sub_le_sqrt_two`, hypothesis `η ≤ 1` explicit; the note's `η = O(L⁻²)` is tiny) |
| `measure_nconv_gt_le (hs : 0 < s)` | `μ{d⋆ν > 𝔼d + s} ≤ (2η)^{1/2}/s²` | strict `>`, as in the note. Non-vacuous: `d = ν` gives the F1 situation |
| proof route | Fourier (`∑_{χ≠0}|d̂|²|ν̂|²`) | replaced by `‖d⋆h‖² = ⟨d⋆d̃, h⋆h̃⟩` (`sum_sq_sconv`), `h⋆h̃ = N(ν⋆ν−1)` for `h = ν−1` (`sconv_nu_sub_one`, uses `ν(−x) = ν(x)`) and Cauchy–Schwarz |

## EPop.lean (Lemma E-pop)

| Lean | Paper | Check |
|---|---|---|
| `C = {z : τ ≤ nconv d d z}` | `C_τ(A) = {z : a⋆a(z) ≥ τ}` | non-strict `≥`, as in the note |
| `epop (h0 h1) (hτ : 0 ≤ τ) : m² ≤ m·μ(C) + τ + ((1+η)η)^{1/4}` | `m² ≤ mμ + (2η)^{1/4} + τ` | general `0 ≤ d ≤ ν` (the note's `a = 1_A ν` is a special case); error term `≤ (2η)^{1/4}` when `η ≤ 1` |
| `epop_div (hm : 0 < m)` | `μ ≥ m − τ/m − (2η)^{1/4}/m` | `m > 0` needed for the division; the note uses `m ≥ 1/3`. Non-vacuous: `d = ν`, `τ = 0` gives `μ = 1 ≥ 1 − ((1+η)η)^{1/4}` |

## LemmaV.lean (Lemma V, structural part)

| Lean | Paper | Check |
|---|---|---|
| `triS a c₁ t c₄ = N⁻¹ ∑ₓ a x ν(c₁−x) ν(x+t) ν(c₄−x)` | `𝒮(c₁,t,c₄) = 𝔼ₓ a(x)ν(c₁−x)ν(x+t)ν(c₄−x)` | matches, signs included |
| `gnu N s = N⁻¹ ∑ᵤ ν(u) ν(u+s)` | `g(s) = 𝔼ᵤ ν(u)ν(u+s)` | matches |
| `mean3_triS : 𝔼𝒮 = 𝔼a` | `𝔼𝒮 = m` | holds for every `a` (no hypothesis) |
| `mean3_triS_sq` | `𝔼𝒮² = 𝔼_{x,x'} a(x)a(x')g(x−x')³` | holds for every `a` |
| `lemmaV (0 ≤ a ≤ ν)` | `Var 𝒮 ≤ m²A_V + B_V` | Lean gives the exact intermediate `m²(𝔼w−1) + ((1+η)·Var w)^{1/2}` with `w = g³`; `𝔼w = ŵ(0)` and `Var w = ∑_{χ≠0} ŵ(χ)² = Σ`. The bounds `𝔼w − 1 ≤ A_V` and `Σ ≤ …` by local factors `w_l`, `ω_l` are the next step |
| proof route | Fourier, `∑|â|²ŵ ≤ (∑|â|⁴)^{1/2} Σ^{1/2}` | physical space: `∑ a a' (w−𝔼w)(x−x') = ⟨a⋆ã, w−𝔼w⟩` (`sum_pair`), Cauchy–Schwarz, `‖a⋆ã‖² ≤ N³(1+η)` (`sum_sq_sconv_refl_le`). Does not use `ŵ ≥ 0` |

## Moments.lean (Lemma V, local factors)

| Lean | Paper | Check |
|---|---|---|
| `momentLocal j p = p^j((p−1)^{j+1} + (p−1)(p−2)^{j+1})/(p−1)^{2(j+1)}` | local factor of `𝔼g^{j+1}` | equals `(1+u)^j(u + (1−u)^{j+1})`, `u = 1/(p−1)`; for `j = 2`: `1 + 3u³ + u⁴ − u⁵` = the note's `w_l` (`momentLocal_two_eq`) |
| `momentRatio_eq_prod (hN : N ≠ 0)` | `ŵ(0) = ∏ w_l` (and `∑_χ ŵ² = ∏(w_l² + (l−1)ω_l²)`) | Lean uses `𝔼g⁶ = ∏ f₆(l)` directly, which is the same number by Parseval; prime powers allowed (`b ≥ 1` arbitrary, value independent of `b`) |
| `momentLocal_two_bounds (3 ≤ p)` | `ŵ(0) − 1 ≤ A_V = exp(3S₃ + S₃/L) − 1` | Lean: `f₃ − 1 ≤ 4u³`, so `𝔼w − 1 ≤ exp(4S₃) − 1`. Slightly weaker constant than the note's `3 + 1/L`; harmless (L₀ is not binding) |
| `momentLocal_five_bounds (3 ≤ p)` | `Σ ≤ exp(6S₃+2S₃/L)(exp(9(1+1/L)⁴S₃) − 1)` | Lean: `f₆ − 1 ≤ 26u³` (true maximum of `(f₆−1)/u³` on `u ≤ 1/2` is `23.32`), so `Var w ≤ 𝔼w² − 1 ≤ exp(26S₃) − 1`. Different shape, same order `O(S₃)` |
| `lemmaV_explicit (2 ≤ L) (all prime factors > L) (0 ≤ a ≤ ν)` | `Var 𝒮 ≤ m²A_V + B_V = O(1/L)` | explicit, uniform in `N` and exponents; non-vacuous: right side → 0 as `L → ∞` since `s3Bound L → 0` |

## WReflection.lean (Theorem W, steps (a)–(b))

| Lean | Paper | Check |
|---|---|---|
| `chainW c d c₁ t c₄ = c(c₁)c(c₁+t)c(c₄+t)d(c₄)` | event `c₁, c₂, c₃ ∈ C`, `c₁−c₂+c₃ ∉ C` with `t = c₂−c₁`, `c₄ = c₁−c₂+c₃` | `c₂ = c₁+t`, `c₃ = c₄+t`: matches |
| `quad_change` | "the inner x-average of Q is 𝒮(c₁,t,c₄) and (c₁,t,c₄) is uniform on G³" | exact identity; substitution `y₁ = c₁−x`, `y₂ = x+t`, `y₃ = c₄−x` |
| `mean3_mul_ge (0 ≤ I ≤ 1)` | `Q ≥ mP − (Var 𝒮)^{1/2}` | Cauchy–Schwarz on `G³`, uses `𝔼I² ≤ 1` |
| `qChain_le` | Lemma R-pop `Q ≤ (1+m+m²)β_C + m²τ` | normalised from PR 2's `reflection_ineq`; the `m²τ` term appears as `m²·T`, `T = 𝔼 1_D a⋆a` |
| `chain_bound_pop (0 ≤ a ≤ ν) (0 ≤ τ)` | (a): `β_C ≤ mμ − m² + τ + (2η)^{1/4}`, then (b) | the note writes (a) under `μ ≤ m + c'` as `β_C ≤ mc' + τ + (2η)^{1/4}`; Lean keeps `μ` symbolic, so this follows by substituting. `T ≤ τ` because `a⋆a < τ` on `D` |

## KneserEnergy.lean and TheoremW.lean (Theorem W)

| Lean | Paper | Check |
|---|---|---|
| `kneser_three (hN6 : N.Coprime 6) (0 ≤ f ≤ 1)` | steps (c)–(d): energy of `C` and a character of order `n > L` | **Different route.** The note bounds the measure of an arc's preimage, which needs `n > L`. Lean uses the frequencies `k, 2k, 3k`: `1 − Re z^s ≤ s²(1 − Re z)` for `|z| = 1` gives `|f̂(sk)| ≥ N(μ − s²(μ−M))`, and Parseval on `{0,k,2k,3k}` (distinct since `gcd(N,6)=1`) gives `M ≤ (24μ+1)/28`. Only orders 2 and 3 must be excluded. Statement holds for every `f`, `μ` (the bound is `≤ 0` when `μ ≤ 1/4`) |
| `P` in `kneser_three` | `Pr(c₁,c₂,c₃ ∈ C, c₁−c₂+c₃ ∉ C)` | `mean3 (chainW f (1−f))`, the same `P` as in `chain_bound_pop` (PR 12) |
| `theoremW_ineq` | (a)–(d) combined | general inequality, no numerics |
| `cW = 15/10⁷` | `K₀ = c' = 1.5·10⁻⁶` | matches |
| `theoremW (hm1 : 1/3 ≤ m) (hm2 : m ≤ 23/24) (he : e ≤ 10⁻⁶) (hv : V^{1/2} ≤ 5·10⁻⁶)` | Theorem W: `L ≥ L₀` with `ε_L = sup (3(2η)^{1/4} + V^{1/2})/m ≤ 5·10⁻⁶` | the `L ≥ L₀` hypothesis is replaced by the two explicit smallness conditions it is used for. Conclusion `m + c' ≤ μ(C_{K₀})` matches. Non-vacuous: both conditions hold for all large `L` by `energyRatio_le_exp_s3Bound` and `lemmaV_explicit` (`s3Bound L → 0`) |

### PR 14: box mixtures (`BoxMixture.lean`)

| Lean | Paper | Check |
|---|---|---|
| `rho w B x y = ∑_ω w ω · 1[x∈B ω]1[y∈B ω]/|B ω|²` | law `ρ` of `(x,y)` in Lemma M: pick a box `B`, then `x, y` i.i.d. uniform on `B` | matches; the boxes are an abstract finite family here, Lemma M (next PR) supplies them |
| `sum_rho_mul` | `𝔼_c P_c = 𝔼_B mono(B)` (Step 1, via (M1)) | exact identity, any `F` |
| `margin`, `sum_rho_right` | (M2): one point of `ρ` is uniform | `margin` is the marginal; uniformity enters `mono_bound` as the hypothesis `hmarg` |
| `two_point_gain (0 ≤ a, b; ∑a, ∑b ≤ 1; a k > 23/24)` | Step 4(b): `4 mono(B) ≥ Tt²/3 + (3/2)(s₁ − Tt/3)²` and `s₁ − Tt/3 > 7/24` | Lean proves `∑ s_j² ≥ Tt²/3 + 1/8`; the note's bound gives `(3/2)(7/24)² = 49/384 ≥ 1/8`, so the same. `k` arbitrary (not only colour 1) |
| `box_bound` | `mono(B) ≥ 1/3 − (2/3) avg_B β`, and `≥ Tt²/12 + 1/32` on two-point boxes with a big point | gain written as `(1/64)·#(B ∩ big) ≤ 1/32`, which is what is averaged |
| `mono_bound (hmarg) (Ω₀) (h2 : |B ω| = 2 on Ω₀) (hev)` | `(**)`: `𝔼_c P_c ≥ 1/3 − (2/3)ε₀ + Π'h/32` | `hev` = "on the event of (M4) (probability `Π'`) each point is uniform on `U`", stated as `∑_{ω∈Ω₀} w ω 1[x∈B ω]/2 = Π'/|U|`. `h = #{x ∈ U : ∃ j, α_j x > 23/24}/|U|`, matching "share `h` of `U_W` with `m_b > 23/24`". `avg β` is over `U` exactly. Hypotheses are satisfiable (Lemma M) |

### PR 15: Lemma M (`BoxSys.lean`, `LocalGen.lean`, `LemmaM.lean`)

| Lean | Paper | Check |
|---|---|---|
| `BoxSys R`: weights `w ≥ 0`, `∑ w = 1`, nonempty boxes of units | random box `B ⊂ U_{W'}` | boxes are finsets in any finite commutative ring `R`, so the CRT step is a ring product |
| `marg`: `margin w B x = 1/|U|` for units `x` | (M2) `x`, `y` uniform on `U_{W'}` | matches (one point; `y` by symmetry of `ρ`) |
| `sumE`: `∑_x ρ(x, c−x) = 1/|E|` for `c ∈ E = 2R` | (M1) `x+y` uniform on `E_{W'}` | matches; `evensF R` = image of doubling, which is `E_{W'}` for even `W'` |
| `offdiag`: `x + y = 2b`, `b` a unit, `x ≠ y` ⇒ `ρ(x,y) = 0`; `diag`: `ρ(b,b) = 1/|R|` | (M3) `x+y ∈ 2U` iff `x = y`, conditional law uniform on the two diagonal pairs | Lean gives the pointwise values. Uniform on the diagonal pairs follows from `ρ(b,b)` being constant; "two pairs" follows from (M1) with `|E| = |R|/2`. The converse "`x = y` ⇒ `x+y ∈ 2U`" is trivial |
| `card₀`, `ev`, `pp`: event `Ω₀`, `|B| = k₀` on it, `∑_{Ω₀} w 1[x∈B]/k₀ = pp/|U|` | (M4) probability `∏(1−2/l)`; on it `B` has two points, each uniform | `lemmaM` gives `k₀ = 2` and `pp = ∏_{l ∈ W.primeFactors.erase 2}(1 − 2/l)`, exactly the odd primes of `W`. Summing `ev` over `x` shows the event has weight `pp` |
| `oddSys p e` (`p` odd prime, `e ≥ 1`) | odd `l^e`: point branch `1−2/l`, pair branch `2/l` with `c ∈ lℤ/l^e` | matches. `c` is uniform on the residues `≡ 0 mod p`, and `t` is uniform on the units |
| `twoSys a` (`a ≥ 2`) | `2^a`: `t` odd, `c` uniform on `4ℤ/2^a`, `B₂ = {t, c−t}` | matches |
| `BoxSys.prod`, `BoxSys.transport`, `ZMod.chineseRemainder` | "product over CRT coordinates, independently" | the weights multiply and the boxes are products. Every property is proved multiplicative, and is carried along the ring isomorphism |
| `lemmaM (W) [NeZero W] (hW : 4 ∣ W)` | Lemma M with `a ≥ 2` | `W = 2^k m`, `m` odd, `k ≥ 2` derived from `4 ∣ W`. `lemmaM_odd` is by induction over coprime factorisations (`Nat.recOnPosPrimePosCoprime`; the case `m = 1` is a one-box system on `ZMod 1`) |


### PR 16: Theorem T (`FibreBounds.lean`, `Assembly.lean`, `TheoremT.lean`)

| Lean | Paper | Check |
|---|---|---|
| `fib col j b x = 1[col b x = j]·ν(x)` on `R × ZMod N` | `a_j^b = 1_{A_j^b}ν` | matches; `∑_j fib = ν` for every `b`, so `β^b = 0` (the case `Γ = U`) |
| `CovR col c z`: `∃ b x`, `b, c−b, x, z−x` units, `col b x = col (c−b) (z−x)` | `(c,z)` has a monochromatic pair | with `Γ = U` a class is counted as soon as it has one monochromatic pair (threshold `> 0`, no `τ(D)`), which is what Theorem T needs |
| `step1 (hc : c ∈ E)`: `P_c − η^{1/2} ≤ μ(Cov_c)` | Step 1: `μ(Pop_c) ≥ P_c − √η − K/2` | the `K/2` term is absent because the threshold is `> 0` |
| `step12`: `P_c − η^{1/2} + (|E|/|R|)∑_{x∈U, 2x=c}(T_x − S_x) ≤ μ(Cov_c)`, `T_x = μ(diagSet x)` | Step 2 `(*)` | Lean proves it per class; on a diagonal class the `η^{1/2}` loss is not even needed (`|{x : 2x = c}|·|E| = |R|` from (M1),(M3)). Summing over `c` gives `σ·avg_U(T − S)` with `σ = |U|/|R|` |
| `diagSet x = {z : ∃ j, a_j^x⋆a_j^x(z) > 0}` | `C_K(A^b_max)` | Lean's set contains `C_{K₀}(A^b_max)` for the largest colour; only that inclusion is used |
| `fibre_bound`: `T_x − S_x ≥ c'` if every `α_j ≤ 23/24`, `≥ −e₆` otherwise | Steps 3, 4(a) | `m_b ≥ 1/3` holds automatically (`∑α = 1`), so Theorem W applies on `[1/3, 23/24]` with no fill step. `e₆ = 4η + 64(η(1+η))^{1/2}` (note: `4η + 576(2η)^{1/2}`; Lean's constant is smaller because F2 is applied with `s = 1/8`) |
| `core (hk : k₀ = 2)` | Step 5 | `1/3 + Π'c'/2 − η^{1/2} − e₆`: the note's bracket `Π'h/32 + (Π'/2)(1−h)c' ≥ Π'c'/2` (uses `c' ≤ 1/16`), `σ ≥ Π'/2` from `BoxSys.pp_div_le`, `σ ≤ 1` for the error. No `ε₀`, `K` terms (`Γ = U`) |
| `smooth_split`, `theoremT_split` | Theorem T proof: `M = W·Q`, CRT | `W` = `L₁`-smooth part, `Q` has primes `> L₁`; `4 ∣ W` and `gcd(Q,6) = 1` are derived. `|E_M| = |E_W|·Q` and the covered classes are counted through `ZMod M ≃+* ZMod W × ZMod Q`. `Q = 1` is allowed (then `η = 0`) |
| `PiL_le_pp` | `Π' ≥ Π(L₁)` | odd primes of `W` lie in `[3, L₁]` and each factor is in `[0,1]` |
| `small_he`, `small_hv`, `small_err` | choice of `L₁`: `√η + e₇/2 ≤ Π(L₁)c'/8` | from `s3Bound L₁ ≤ 10⁻⁴⁷`: `η ≤ 2·10⁻⁴⁷`, Theorem W's two conditions hold, and `η^{1/2} + e₆ ≤ 10⁻²¹` |
| `theoremT_of_PiL (h : 10⁻¹⁴ ≤ Π(L₁)) : TheoremT gammaNote`; `theoremT := theoremT_of_PiL PiL_L1_ge` | Theorem T: `inf_{4∣M} m₃(M) ≥ 1/3 + Π(L₁)c'/4` | the conclusion is exactly the PR 1 statement `TheoremT gammaNote` (`γ = Π(L₁)c'/4`). Lean even gets `1/3 + Π(L₁)c'/2 − 10⁻²¹`. **Hypothesis `h`**: an elementary lower bound for `Π(L₁)` is still owed. The crude bound `Π(L) ≥ 1/L` is too weak (it gives `Π(L₁)c'/4 ≈ 2·10⁻³⁰`, below the error `≈ 3.5·10⁻²²`); Mertens gives `Π(L₁) ≈ 2.9·10⁻⁴`. A Chebyshev-type bound (`Σ_{p ≤ x} 1/p ≤ log log x + O(1)`) suffices |
| `card_blk_le k : k·#(primes in (2^k, 2^{k+1}]) ≤ 2^{k+1}` | Chebyshev | from `∏ p ∣ C(2n,n) ≤ 4ⁿ` (`Nat.centralBinom_le_four_pow`) and `n^{#} ≤ ∏ p`, all in `ℕ` |
| `PiL_L1_ge : 10⁻¹⁴ ≤ PiL L1` | `Π(L₁) > 0` with an explicit value (the note certifies `γ ≥ 1.0866·10⁻¹⁰` with Mertens) | `1 − 2/l ≥ exp(−2/(l−2))`. The dyadic blocks give `∑_{3≤l≤L₁} 2/(l−2) ≤ 2 + 8/3 + (32/7)∑_{k=3}^{77}1/k ≤ 21`, using `L₁ < 2⁷⁸`. Then `exp(−21) ≥ 3⁻²¹ ≥ 10⁻¹⁴`. Lean does not check the decimal value `γ ≥ 1.0866·10⁻¹⁰`, only `γ = Π(L₁)c'/4 > 0`, and Lean's own bound gives `γ ≥ 3.75·10⁻²¹` |
| `theoremT : TheoremT gammaNote` | **Theorem T** | unconditional; it uses only `[propext, Classical.choice, Quot.sound]` |

### PR 17: Proposition 3.6 (`RobustAssembly.lean`, `Prop36.lean`; `TheoremW.lean` hypothesis weakened)

| Lean | Paper | Check |
|---|---|---|
| `theoremW (hm1 : 333/1000 ≤ m)` | Theorem W on `[1/3, 23/24]` | **weaker hypothesis than the note** (Lean's numerics have room: `μ ≥ 0.3329`, gain margin unchanged). Only strengthens the theorem; PR 16 callers pass `1/3 ≥ 0.333` |
| `rfib col del j b x = 1[b unit, ¬del b x, col b x = j]·ν(x)` | `a_j^b = 1_{A_j^b}ν`, `A_j^b ⊂ Γ` fibre of colour `j` | matches; `betaF del b` is the deleted share `β^b` |
| `sigmaF`, `rR`, `popSet τ c = {z : τ r_R(c) ν⋆ν(z) ≤ Σ(c,z)}` | (F3): `(c,z)` popular iff `Σ(c,z) ≥ τ r_W(c) ν⋆ν(z)` | matches; the link to pair counts is `sigmaF_eq` (`Σ = (N/φ(N)²)·monoCount`) and `rQ_eq` (`r_Q = r_W·r_N`), with `nconv_nu` |
| `rstep1`: `μ(Pop_c) ≥ P_c − η^{1/2} − τ r_R(c)` | Step 1: `≥ P_c − √η − K/2` | uses `|E|ρ(b,c−b) ≤ 1` (`I ≤ Σ`). Lean keeps `τ r_R(c) ≤ τ|R|`, and in `prop36` `τ|R| ≤ τ(D)W ≤ K/2` |
| `tSet x = C_{K₀}(A_j^x) \ {ν⋆ν > 2}`, `tSet_sub (h2τ : 2τ|R| ≤ c')` | Step 2: `Pop_c ⊃ C_K(A_j^b) \ {ν⋆ν > 2}` with `K = 2τD` | Lean uses `K₀ = c'` directly as the level, which needs `2τ|R| ≤ c'` (true: `2τ(D)W ≤ K ≤ c'`). The note's `C_K ⊃ C_{K₀}` step is the same inclusion |
| `rfibre_bound`: `T_x − S_x ≥ −e₆ − η` (some `α_j > 23/24`), `≥ c' − η` (`β_x ≤ 0.001`), `≥ −1 − η` otherwise | Steps 3, 4(a) | **deviation**: no fill step. If `β_x ≤ 0.001` then `m_x ≥ 0.999/3 ≥ 0.333` and Theorem W applies directly. Fibres with `β_x > 0.001` are at most `1000 ε₀|U|` (`hBd`), against the note's `8ε₀/K₀` with fill. The error `e₅ = 64(2η)^{1/2}/K₀²` disappears |
| `rcore`: `≥ 1/3 + pp c'/2 − 2001 ε₀ − τ|R| − η^{1/2} − η − e₆` | Step 5 | the `(2/3)ε₀` of `(**)` and `1000(1+c')ε₀` of bad fibres are bounded by `2001ε₀` |
| `Prop36`: `Q = W·Q₂`, `W.Coprime Q₂`, `4 ∣ W ≤ D`, primes of `W` `≤ L₁`, of `Q₂` `> L₁`; `Γ` units with `(1−ε₀)φ(Q) ≤ |Γ|`; `g : ZMod Q → Fin 3` | Proposition 3.6 | the note's "`W` = the `L₁`-smooth part" is replaced by the equivalent prime conditions. `g` is total but only read on `Γ`. Constants `eps0 = Π(L₁)c'K₀/128`, `Kpop = Π(L₁)c'/16`, `tauD D = K/(2D)` exactly as in the note. Conclusion: `(1/3 + γ)|E_Q| ≤ #{c ∈ E_Q : τ(D) r_Q(c) ≤ monoCount Γ g c}`, with `monoCount` = ordered pairs `(u,u') ∈ Γ²`, `u+u' = c`, `g u = g u'`, and `r_Q(c)` = ordered unit pairs. Matches |
| `prop36 : Prop36` | | needs only `Π(L₁) ≥ 10⁻¹⁴` (`PiL_L1_ge`): margin `0.2187 Π c' ≥ 3.3·10⁻²¹` against errors `≤ 1.1·10⁻²¹` (`gain_arith`) |

### PR 18: Lemma K (`Kernel.lean`)

| Lean | Note (s.4.1) | Check |
|---|---|---|
| `absZ t`, `nrm x = absZ x / M`, `ssq x = sin²(π·vma(x)/M)` on `ZMod M` | `|t|`, `‖θt‖`, `sin²(πθt)` on `ℤ` | **setting changed**: the transfer will run on a cyclic group `ZMod M` with `M` much larger than the support (no wrap-around), so all sums are finite. A frequency `θ ∈ ℝ/ℤ` becomes `θ/M` with `θ ∈ ZMod M`, and `‖θt‖ = nrm (θ * t)` |
| `wK S A T t = exp(-|t|/T - A ∑_{θ∈S} ssq(θt))` | `w(t)` | same formula |
| `betaK = (w ⋆ w)/(∑ w)²` | `β = w/∑w` | **deviation**: the convolution square. Then `β̂ = ŵ²/(∑w)² ≥ 0` (`ft_betaK`, `hatK_nonneg`) with no Jacobi–Anger / Bessel step, which was the one non-blind line of the note's proof |
| `betaK_pos`, `betaK_neg`, `sum_betaK` | (a) | matches |
| `ft_betaK`, `hatK_nonneg`, `hatK_le_one`, `sum_hatK`, `betaK_zero_le`, `Zw_ge` | (b), (K0) | `∑_ξ β̂(ξ) = M β(0)` is the discrete `∫β̂ = β(0)`. `β(0) ≤ 1/∑w`. `Zw_ge` is the Dirichlet box bound with a free box count `n` (the note fixes `n = ⌈2√d/ρ⌉`), stated for `1 ≤ T`, `2T ≤ M` |
| `betaK_shift`, `betaK_shift_ge` with `omegaK k = |k|/T + πA∑‖θk‖` | (c) | same `ω`; passes from `w` to `w⋆w` termwise |
| `sum_bad_betaK_le` | (d) | bound `2e^{-Aρ²}(2+4T)²/(∑w)²` for `S' ⊆ S`, `T' ≥ 2T` (the square costs `ρ → ρ/2` and a second factor `∑w`). Lemma TR will choose `A` so that this is `≤ ρ` |
| `one_sub_hatK_le`, `one_sub_hatK_add_le` | (d) "hence" and the Lipschitz step of TR Step 2 | `1-β̂(θ) ≤ 2(πρ + mass off the Bohr set)`; `1-β̂(ξ+η) ≤ 2(1-β̂(ξ)) + 4π(|η|/M)∑β|t|` |
| `sum_betaK_absZ_le`, `sum_betaK_exp_sub_one_le`, `sum_tail_betaK_le` | (e) and Step 3 (3) | explicit constants: `4T(2+4T)/∑w`, `8T(2+8T)(2+4T)/(T'(∑w)²)`, `2e^{-V/(4T)}(2+4T)/∑w` |

### PR 19: Lemma TR, Steps 1 and 2 (`RestrictionGrid.lean`, `TRSetup.lean`, `TRMajorant.lean`, `TRSpectrum.lean`)

| Lean | Note (s.4.2) | Check |
|---|---|---|
| `restriction_grid (hR : RestrictionR)`: `∑_{k<N'} ‖S_f(k/N')‖³ ≤ C N' X²` for `X² ≤ N'`, `C = 4 max C₃ 0 + 16384` | (R) used on a discrete set of frequencies | **new step** (the note works on `ℝ/ℤ`). Proof: `S_f` is `4πX²`-Lipschitz (`∑_{p≤X} log p ≤ 2X` from `primorial_le_four_pow`), so each grid value is controlled by the integral over its cell plus a Lipschitz error `≤ 4Λ³/N'²`. Only consumes the stated integral (R) |
| `iota t = W·t`, `proj : ZMod (W M') → ZMod M'`, `ch_iota_mul` | the progression `b + Wℤ` and the frequency `ξ/W` | `ch(ι t · ξ) = ch(t · proj ξ)` is the identity behind `(sm β f)^ = f̂ · β̂∘proj` (`ft_sm`) |
| `sm β f x = ∑_t β(t) f(x − ι t)` | `f ⋆ β_W` (smoothing along `Wℤ`) | matches; `sum_sm`, `sm_shift_le/ge` (log-Lipschitz with `ω` from Lemma K), `sum_mul_sm` (symmetry for even `β`) |
| `lamG L X n = Λ'(n.val)·1[n.val ≤ X]`, `varpi W = W/φ(W)` | `Λ'` on `[1, X]`, `ϖ` | matches; since `X < W M'` there is no wrap-around (`val_add_iota`) |
| `FibreUniform W L X B`: for `1 ≤ b < W` coprime and every real `ξ`, `‖∑_{m ≤ (X−b)/W} (ϖ⁻¹Λ'(Wm+b) − 1) e(mξ)‖ ≤ B` | Lemma P | **same shape as `LemmaP`** at `W = W_L`, `B = (2/L)(X/W)` (the bridge `LemmaP → FibreUniform` is one line and comes with the assembly). `ft_gb` shows the fibre transform on `ZMod M'` is this sum at `ξ = −ξ'.val/M'` |
| `sm_lamG_le`: `sm β Λ' ≤ ϖ(1 + β(0)B)` (hyps: primes of `W` are `≤ L`, `2 ≤ W ≤ X < W M'`, `B ≥ 0`) | Step 1, upper majorant | matches; non-coprime fibres are `0` because `Λ'` vanishes there |
| `sm_lamG_ge`: on a coprime fibre, away from the ends (`V ≤ n/W`, `n/W + V ≤ (X−b)/W`), `ϖ(1 − ∑_{|t|>V} β − β(0)B) ≤ sm β Λ'` | Step 1, lower bound | matches; the hypothesis `hVM` is not needed by the proof (harmless extra assumption, will be dropped) |
| `sum_norm_ft_cube_le`: `∑_ξ ‖f̂(ξ)‖³ ≤ C N X²` on `ZMod N` for `F` on primes `≤ X`, `|F| ≤ log`, `X² ≤ N`, `2 ≤ X` | (R) on the group | via `ft_liftG` (`f̂(ξ) = S_F((−ξ).val/N)`) and `restriction_grid` |
| `norm_ft_sub_le`: `‖f̂(ξ) − f̂(ξ')‖ ≤ 2πX(|ξ−ξ'|/N)∑|F|` | Step 2 Lipschitz | matches |
| `exists_net`, `net_card_le`: a maximal `2r`-separated subset of `Spec_κ` covers it at distance `2r`; with `r = ⌊κN/(8πX)⌋`, `∑|f_j| ≤ 2X`, (R) for each of the 3 functions: `|Net| ≤ 192πC/κ⁴` | Step 2: `|Spec net| ≪ C/κ⁴` | matches, explicit constant (the plan had `384π`; the disjoint-ball count gives `192π`). `0 < κ ≤ 1`, `1 ≤ X` |

### PR 20: Lemma TR Steps 3–7, the constants, and `target : Target`

The analytic inputs enter only through the two named hypotheses of `Target` (`RestrictionR`, `LemmaP`, audited in PR 1). `#check (target : Target)` and `#print axioms target` (propext, Classical.choice, Quot.sound) are in `verification/axioms.log`.

| Lean | Note (s.4.2–s.5) | Check |
|---|---|---|
| `energy_step`, `Zbound`, `Zbound_mu` | Step 3: `‖g − s‖² ≤ ‖g‖² − ‖s‖² + 2Z⟨s,f⟩` | matches; `Z` is bounded with the level constants of `TRLevel` (`μ ≤ Z_w/T`, `muL d A n = e^{-1-Adπ²/n²}/n^d`) |
| `claimU`, `claimU_level` | Claim U: `|f̂(ξ)|(1 − β̂'(ξ)) ≤ 2κX` | matches, explicit constant |
| `Sseq`, `exists_level` | the iteration `S_{i+1} = S_i ∪ proj(Net_i)` and the energy pigeonhole | some `i < I` has `∑_j‖s_{i+1,j} − s_{i,j}‖² ≤ (4/I + 8ζ)ϖX` |
| `dirichlet`, `bohr_card`, `exists_k₀_B` | Step 4: `k₀ ≤ n^{|S|}`, Bohr set `B`, `|B| ≥ (H+1)/n^{|S|}` | matches |
| `stab_shift` | (‡): `e^{-ε_S} s(x) ≤ s(x + Qm)` on the local Bohr set | `ε_S = 1/1000` fixed |
| `GoodAt`, `card_badP_small`, `card_good_ge` | Step 5: all but `δX` of the `P₀` have `≥ (1−ε₀)φ(Q)` good units | `ε_G = 10⁻⁶` fixed; uses `ϖ(W)φ(Wk₀) = Wk₀` when the primes of `k₀` divide `W` (`varpi_mul_totient`) |
| `tr1_level` | Step 6 (TR1): `τ r_Q(N) ≤ monoCount` ⇒ `τhX/(24Q₀) ≤ ∑_j s⋆s(N)` | colour of a unit `u` = first `j` with `s_j(p_u) ≥ (1−2δ)ϖ/3` (`colourOf`); margin `(e^{-ε_S}·0.98/3)² − 4√ε_G − ε_G ≥ 1/12` (`margin_ge`); `r_Q(2y)ϖ² ≥ Q/2` (`rQ_mul_varpi_sq_ge`) |
| `tr2_level` | Step 7 (TR2) | at most `δX` points with `|f⋆f − s⋆s| > c*X` |
| `tr_fixed` | Lemma TR at scale `X` | conclusion: `∃ i < I, θ((1−3δ)X − 1)(1 − 2/W) − δX ≤ #{N < 2X even : c*_i X ≤ ∑_j f_j⋆f_j(N)}`. The prime-free core enters as the hypothesis `hcore` (density `θ` of even classes mod `W k₀` with `τ_f(Q₀) r_Q ≤ monoCount`), discharged in `target` by `hcore_of_prop36`. All hypotheses on `X` are explicit size conditions |
| `TRPar`, `exists_TRPar` | the choice of constants | every inequality used is a field; `exists_TRPar` builds them level by level (`ldseq`), the only non-explicit choice being `(A, n_B)` from `exists_A_n` (`e^{-Aρ²}/μ² ≤ ε` via `x^k/k! ≤ e^x`) |
| `hcore_of_prop36` | Prop 3.6 applied at `Q = W_L k₀` | `Q = (W_{L₁} s)(R r)` with `k₀ = s r` split at `L₁` and `W_L = W_{L₁} R` (`WL_split`); `D = W_{L₁}(K+1)`, so `τ = tauD D` depends only on the level |
| `fcol`, `colourParts_fcol`, `sum_rconv_fcol_le` | `f_j = Λ'·1[col = j]` and `∑_j f_j⋆f_j(N) ≤ log²N · r_mono(N)` | on `ZMod (W M')` with `2X < W M'`, so `a + b ≡ N` forces `a + b = N` |
| `target : Target` | Main Theorem from (R) and Lemma P | `δ = δ'/10`, `M' = X²`, `X = ⌊Z/2⌋`, `L` large in terms of the constants and `4/δ'`, `c = min_{i<I} c*_i / 2`. `c` and `Z₀` do not depend on the colouring. Uses Lemma P at the single `L` chosen |

Note on elaboration: `attribute [local irreducible] PiL L1` in `TRMain.lean` stops Lean from trying to evaluate `Π(L₁)` (a product over the primes up to `1.86·10²³`) during some definitional checks on strict inequalities. It changes no statement.

### PR 20: larger gain (`targetR : TargetR`)

| Lean | Note | Check |
|---|---|---|
| `gammaNote := PiL 186000000000000000000000 * 1.5e-6 / 4` | γ of the note | **same value as before**, now written with the note's literal constants, because `L1` and `cPrime` changed. `Target` is unchanged as a statement |
| `cPrime := 2.5e-4`, `L1 := 10^16`, `gammaR := PiL L1 * cPrime * 9 / 20` | (new) | `Prop36`, `TheoremT`, `eps0`, `Kpop`, `tauD` now use these. `TargetR := RestrictionR → LemmaP → MainTheorem gammaR` has the same shape as `Target` |
| `theoremW` (`cW = 1/4000`), `theoremW_piece` | Theorem W with `K₀ = c' = 1.5·10⁻⁶` | **stronger constant**, same hypotheses (`0.333 ≤ m ≤ 23/24`, `e ≤ 10⁻⁶`, `V^{1/2} ≤ 5·10⁻⁶`). Four μ-intervals, each closed by `norm_num` on rationals |
| `PiL_L1_ge : 1/(2·10⁸) ≤ PiL L1` | | Chebyshev blocks up to `2⁵⁴`, `exp(−19)` |
| `small_err : η^{1/2} + e₆ ≤ 10⁻¹⁴`, `er_sub_one_le : η ≤ 6·10⁻³³` | | from `s3Bound 10¹⁶ ≤ 3·10⁻³³` |
| `gain_arith` | s.3.4 Step 5 | `(9/20)Πc' ≤ Πc'/2 − 2001ε₀ − K/2 − errors` given `Π ≥ 5·10⁻⁹` |
| `PiL_anti`, `gammaNote_le_gammaR`, `mainTheorem_mono`, `target` | | `Target` now follows from `TargetR` |
| `theoremT : TheoremT gammaR`, `theoremT_note : TheoremT gammaNote` | Theorem T | the residue theorem also gets the larger gain |
| `AAn`, `nAn`, `An_spec`; `Annext := (AAn …, nAn …)` | choice of `(A, n_B)` | replaces `Classical.epsilon`; the witness is the one the old existence proof built |
| `LemmaPAt L XP`, `targetR_uniform` | Z₀ of the Main Theorem | `LemmaPAt L XP` is the body of `LemmaP` at one `L` with threshold `XP`. Conclusion is the count of `MainTheorem gammaR` for every `Z ≥ 2(B + XP) + 2 + ⌈3/δ'⌉`, where `L, c, B` are chosen before `XP` and the colouring. `targetR` now follows from it |

### PR 20 (cont.): more colours and the single-class form

| Lean | Note | Check |
|---|---|---|
| `col2`, `col4`, `col8` (in `KColours.lean`) | residue colourings | `col4 p = 2·[p ≡ 3 (4)] + [p ≡ 2 (3)]`, `col8` adds `[p mod 5 ∈ {3,4}]`. Total functions on ℕ; only their values on primes matter |
| `res_col2`, `res_col4`, `res_col8` | | finite checks on all residue pairs mod 60 that primes can take (`OK60`), by `decide` (kernel, no `native_decide`) |
| `theta2_le_half`, `thetaK_le_third (hk : 4 ≤ k)`, `thetaK_le_four_fifteenths (hk : 8 ≤ k)` | ceilings for `θ_k` | each says `¬ LowerEvenDensityGe (monoSums col) δ` for every `δ` above the bound, for one explicit colouring; `liftCol` puts a `m`-colouring inside `Fin k` without changing `monoSums` (`monoSums_liftCol`). Exceptions `4, 6, 10` are counted |
| `col6`, `col12`, `res_col6`, `res_col12`, `thetaK_le_three_tenths (hk : 6 ≤ k)`, `thetaK_le_twentysix_over_105 (hk : 12 ≤ k)` (in `KColoursR6.lean`) | ceilings `3/10`, `26/105` | `col6 p = 3·[p ≡ 3 (4)] + (0 if p ≡ 2 (3), else 1 + [p mod 5 ∈ {3,4}])`; `col12 p = 6·[p ≡ 3 (4)] + 3·[p mod 5 ∈ {3,4}] + (0 if p ≡ 2 (3), else 1 + [p mod 7 ∈ {4,5,6}])`. `res_col6` checks all pairs mod 60 (`OK60`) by `decide`; `res_col12` all pairs mod 420 (`OK420`) by `decide +kernel` (no `native_decide`). Same statement form as above; exceptions `4, 6, 10` (and `14` for `col12`) are counted |
| `UpperEvenDensityGe`, `exists_class_upper` | Corollary 2 | union lower density `δ` ⇒ **some** class has **upper** even density `≥ δ/3`. Not a lower-density statement for a fixed class |
| `exists_class_upper_of_target` | | under (R) and Lemma P, with `δ = 1/3 + γ_R` |

### PR 20 (cont.): cleanup

| Lean | Change | Check |
|---|---|---|
| `sm_lamG_ge`, `sum_sm_f_ge`, `sum_sl_pu_ge`, `tr1_level`, `tr_fixed` | dropped `hVM : 2(X/W + V) < M'` (never used); `targetR` no longer proves it | statements only got weaker hypotheses; `target`, `targetR` unchanged |
| `sm_lamG_le`, `sm_lamG_ge` (`hT`, `hA`), `sum_sl_pu_ge` (`hk₀`), `claimU_level`, `tr2_level` (`hWX`, `hsupp`), `margin_ge`, `pair_bound`, `tr1_at`, `pattern_sum` (`hϖ`, `hδ0`), `sum_betaK_le_pair` (`hG`, `hH`), `tau_mul_le`, `theoremW_piece` (`he0`), `evenCount_mod_le` (`hm`) | unused hypotheses removed | same conclusions |
| all files | deprecated names (`if_pos` → `ite_eq_left`, `Set.mem_setOf_eq` → `Set.mem_ofPred_eq`, `push_neg` → `push Not`, …); `open Fourier` → `open RamseyGoldbach.Fourier` | no statement changes |

### PR 20 (cont.): (R) from a majorant

| Lean | Note | Check |
|---|---|---|
| `gyNu R n` | GY majorant `Λ_R(n)²/log R` | divisors `d ∣ n` with `d ≤ R`; `log 0 = 0` conventions harmless (`gyNu_nonneg`) |
| `RestrictionGY` | Green 2005 §4–6, Green–Tao 2006 | `∃ C, ∀ X ≥ 16, ∀ f` supported on `[1, X]` with `‖f‖ ≤ gyNu ⌊X^{1/4}⌋`, `∫₀¹ |f̂|³ ≤ C X²`. A hypothesis, **not proved**. Not vacuous (`f = 0` allowed; nonzero `f` exist). If it were false the reduction would be empty, so its form should be checked against the papers |
| `gyNu_prime (hR : 1 ≤ R)` | | `ν_R(p) = log R` for primes `p > R` |
| `restrictionR_of_GY`, `targetR_of_GY` | | `C₃ = max(32 + 2048C, 128)` |
| `sum_LambdaL_eq (hbX : b ≤ X)` | | `∑_{m ≤ (X−b)/W} Λ'(Wm+b) = ∑_{p ≤ X, p ≡ b} log p`; uses that primes `≤ L` divide `W` (`lt_of_prime_modEq`) |
| `lemmaP_zero L hε`, `lemmaP_at_zero L hL` | Lemma P at `ξ = 0` | the latter is the body of `LemmaP` with `ξ` fixed to `0` (same sum, same `eAdd`, same bound `(2/L) X/W`); from `Chebyshev.tendsto_sum_log_prime_modEq_div_atTop`, uniformly over the finitely many `b` |
| `sum_mul_eAdd_eq`, `norm_sum_mul_eAdd_le`, `lemmaP_near_zero L hε hD` | major arc at `0` | for `|ξ|·X/W ≤ D`: `‖∑ (λ_b − 1) e(mξ)‖ ≤ ε X/W` for `X ≥ X_P(L, ε, D)`, uniformly in `b` |
| `lemmaP_zero`, `lemmaP_near_zero` (general modulus `Q`, `2 ≤ Q`, primes `≤ L` divide `Q`) | | generalized from `W_L`; `lemmaP_at_zero` still states `LemmaP`'s body verbatim |
| `lemmaP_major L hL hε hD hq hqL` | major arcs | for `q ≥ 1` with all prime factors `≤ L`, integer `a`, `|β|·X/W ≤ D`: `‖∑ (λ_b − 1) e(m(a/q + β))‖ ≤ ε X/W` for `X ≥ X_P(L, ε, D, q)`, uniformly in `b`, `a`, `β`. Arcs with a prime factor `> L` in `q` and the minor arcs remain open |
| `LemmaPMinor` | minor-arc part of Lemma P | `∀ L ≥ 3, ∃ Q₀ D XP`, bound `(2/L) X/W` for `ξ` at distance `> D/Y` from every `a/q` with `q ≤ Q₀` `L`-smooth. A hypothesis, **not proved**. `LemmaP` implies it trivially (`Q₀ = 0`), so the two are equivalent; the content of `lemmaP_of_minor` is that a proof of `LemmaPMinor` may skip the `L`-smooth major arcs. `D` and `Q₀` are fixed before `X`, so the excluded set shrinks as `X → ∞` |
| `lemmaP_of_minor`, `targetR_of_GY_minor` | | `RestrictionGY → LemmaPMinor → MainTheorem gammaR` |
| `selG`, `selLam`, `selBeta` | Green–Tao (7.11), (8.2) with `F(n) = n` | `G(R) = ∑_{m≤R} μ²(m)/φ(m)`; `λ_d = dμ(d)/(φ(d)G(R)) ∑_{q≤R/d, (q,d)=1} μ²(q)/φ(q)` (the `μ²` is implicit in their `h(q)`); `β_R(n) = G(R)(∑_{d∣n,d≤R} λ_d)²`; `selLam_one : λ_1 = 1` |
| `RestrictionSel` | Green–Tao Prop. 4.2, `p = 3` | `∃ C N₀, ∀ N ≥ N₀, ∀ f` on `[1,N]` with `‖f‖ ≤ β_R`, `R = ⌊N^{1/20}⌋`: `∫₀¹|f̂|³ ≤ C N²`. From their (4.8) with `a_n = f(n)/β_R(n)`, `|a_n| ≤ 1`, and `E β_R = O(1)` (Lemma 4.1). A hypothesis, **not proved in Lean** |
| `selG_ge`, `rpow20_facts`, `restrictionR_of_Sel`, `targetR_of_Sel`, `targetR_of_Sel_minor` | | `log(R+1) ≤ 2G(R)`; `log p ≤ 40 β_R(p)` for primes `p > R`; `C₃ = max(32 + 4·40³C, 8 max(N₀,1))` |
| `RestrictionGY` | | **superseded**: Green–Tao §8 say the GY-majorant estimate is not established in their paper |
| `abs_selLam_le_one`, `selY_eq`, `sum_selLam_lcm`, `sum_selBeta_le` | Green–Tao §7, Lemma 4.1 | `|λ_d| ≤ 1` for all `d` (`R ≥ 1`); `∑_{m∣d≤R} λ_d/d = μ(m)/(φ(m)G(R))` for `1 ≤ m ≤ R`; `∑_{d₁,d₂∈[1,R]} λλ/lcm = 1/G(R)`; `∑_{n∈(0,N]} β_R(n) ≤ N + R³` for every `N` (so `E β_R ≤ 1 + R³/N`, which is `1 + o(1)` at `R = N^{1/20}`). Proved, no hypotheses |
| `ramC`, `sum_ramC_divisors` | Ramanujan | `c_q(n) = ∑_{e ∣ q, e ∣ n} μ(q/e) e` (equals `∑_{a ∈ (ℤ/q)^*} e(an/q)`; cf. `ft_unitInd`); `∑_{q ∣ l} c_q(n) = l·1_{l∣n}` for `l ≠ 0` |
| `selW`, `selBeta_expand`, `selW_one`, `selW_eq_zero_of_not_squarefree`, `selW_eq_zero_of_lt` | Green–Tao Prop. 3.1(iii)–(iv), 7.1 (`F(n) = n`, where `w(a/q)` depends only on `q`) | `w(q) = G ∑_{d₁,d₂ ≤ R, q ∣ [d₁,d₂]} λλ/[d₁,d₂]`; `β_R(n) = ∑_{q ∈ [1,R²]} w(q) c_q(n)` for `n ≥ 1`; `w(1) = 1` (`R ≥ 1`); `w(q) = 0` if `q` is not squarefree or `q > R²`. Proved |
| `sum_lcm_eq`, `selYC_eq`, `selW_eq_sum_k`, `abs_selE_le`, `sum_totient_gcd_le`, `abs_selW_le` | Green–Tao (7.12), (3.4) | `∑_{a,b≤R} c_a c_b/[a,b] = ∑_k φ(k)(∑_{k∣a} c_a/a)²` for any `c`; `Y(k,e) = μ(k)/(φ(k)G) ∑_{f∣e, kf≤R} μ²(f)/φ(f)` for `(k,e)=1`, `e` squarefree; `|E(k)| ≤ τ(q)²/φ(q/(q,k))`; `∑_{k≤R} μ²(k)φ((q,k))/φ(k) ≤ τ(q)G`; **`|w(q)| ≤ τ(q)³/φ(q)` for squarefree `q`, `R ≥ 1`** (Green–Tao: `3^{ω(q)}/φ(q)`; ours is weaker by `τ(q)³/3^{ω(q)} = (8/3)^{ω(q)}`, harmless for `≪ q^{ε−1}`). Proved |
| `GTProp42` | Green–Tao Prop. 4.2, (4.8) | `p = 3`; `R = ⌊N^{1/20}⌋` (their proof of Thm 1.1 uses `R = ⌊N^{1/20}⌋`; the proposition needs `R ≪ N^{1/10}`); `F(n) = n`, `k = 1`; both sides of (4.8) multiplied by `N` and cubed: `∫₀¹ ‖∑_{n∈[1,N]} a_n β_R(n) e(nθ)‖³ ≤ C N² (√(N⁻¹ ∑ |a_n|² β_R(n)))³`, for every `a : ℕ → ℂ` and `N ≥ N₀`. A hypothesis (published theorem), **not proved in Lean** |
| `restrictionSel_of_GT`, `targetR_of_GT_minor`, `selBeta_le` | | constant `3 max(C, 0)`, threshold `max(N₀, 1)`; uses `∑ β_R ≤ N + R³ ≤ 2N` and `√2³ ≤ 3`. `β_R(n) ≤ R τ(n)²` for `R ≥ 1`. Proved |
| `GTProp47`, `gtProp42_of_47`, `targetR_of_GT47_minor` | Green–Tao Prop. 4.2, (4.7), and their deduction of (4.8) | (4.7) at `p = 3`: `∑_{b∈[0,N)} ‖N⁻¹∑_{n∈[1,N]} a_n β_R(n) e(−bn/N)‖³ ≤ C (√(N⁻¹∑|a_n|²β_R(n)))³`. Proof as in the paper: apply to `a_n e(nθ)`, integrate over `θ ∈ [0,1]`, use 1-periodicity. Same constant `C`, threshold `max(N₀,1)`. Proved |
| `GTProp41`, `duality_core`, `gtProp47_of_41`, `targetR_of_GT41_minor` | Green–Tao Prop. 4.1, (4.1), and the duality step to (4.7) | (4.1) at `q = 3/2` (dual to `p = 3`): `N⁻¹∑_{n∈[1,N]} ‖∑_{b∈[0,N)} f(b) e(bn/N)‖² β_R(n) ≤ C (∑_b ‖f(b)‖^{3/2})^{4/3}` for all `f`. Duality by hand: test against `f(b) = conj(g(b))·|g(b)|`, weighted Cauchy–Schwarz, then `u = S^{1/3}`. Constant `√(max C 0)³`. `duality_core` holds for any weight `β ≥ 0`. Proved |
| `trN`, `qfN`, `sqrt_qfN_sum_le`, `card_level_le`, `dyadic_step`, `GTProp42set`, `gtProp41_of_42set`, `targetR_of_GT42set_minor` | Green–Tao (4.2) and the dyadic step (4.2) ⇒ (4.1) | `GTProp42set`: ∃ C N₀, ∀ N ≥ N₀, ∀ f with ‖f(b)‖ ≤ 1, `N⁻¹∑_{n∈[1,N]} ‖∑_{b∈[0,N)} f(b)e(bn/N)‖² β_R(n) ≤ C·#{b<N : f(b)≠0}^{7/6}`, R = ⌊N^{1/20}⌋ (their ε = 1/6, so `|B|^{1+ε}`). `dyadic_step` holds for any weight β ≥ 0; level pieces `2^{-(j+1)} < ‖f(b)‖/M ≤ 2^{-j}`, M = (∑‖f‖^{3/2})^{2/3}; weighted Minkowski; constant `max C 0 · (2^{7/8}/(1−2^{−1/8}))²`; N₀ raised to ≥ 1 so R ≥ 1 | Proved |
| `sum_eAdd_Icc`, `sum_norm_trN_sq`, `qfN_le_of_le`, `tauMax`, `GTProp42small`, `gtProp42set_of_small`, `targetR_of_GT42small_minor` | Green–Tao proof of (4.2), first paragraph (large `B`) | `sum_eAdd_Icc`: `∑_{n∈[1,N]} e(kn/N) = N·1_{N∣k}`. Parseval: `∑_{n∈[1,N]} ‖∑_{b<N} f(b)e(bn/N)‖² = N∑_{b<N}‖f(b)‖²`. `tauMax N = max_{1≤n≤N} τ(n)` (Finset.sup over ℕ). `GTProp42small` = `GTProp42set` restricted to `#supp ≤ (⌊N^{1/20}⌋·tauMax N²)⁶`. Constant `max C 1`, N₀ raised to ≥ 1 | Proved |
| `ramC_eq_ft`, `ramC_eq_sum_eAdd`, `selBeta_expand_exp` | Ramanujan sum identity; Green–Tao (3.3) | `ramC q n` (divisor form `∑_{e∣q, e∣n} μ(q/e)e`) equals `ft unitInd (−n)` on `ZMod q` and `∑_{a<q, gcd(a,q)=1} e(an/q)` for `q ≥ 1`. Expansion: `β_R(n) = ∑_{q∈[1,R²]} w(q)∑_{a<q, (a,q)=1} e(an/q)` for `n ≠ 0` (as complex numbers) | Proved |
| `frac_sep`, `card_near_fractions_le_one` | Green–Tao proof of (4.2), the separation of fractions | `frac_sep`: `1 ≤ q, q' ≤ R²`, `2R⁴ < N`, `|x − a/q| ≤ 1/N`, `|x − a'/q'| ≤ 1/N` ⇒ `a q' = a' q` (a, a' integers). `card_near_fractions_le_one`: for `2R⁴ < N` and real θ, the set of `(q, a)` with `q ∈ [1, R²]`, `a < q`, `gcd(a, q) = 1`, `∃ m ∈ ℤ, |θ − a/q − m| ≤ 1/N` has at most one element | Proved |
| `selBeta_periodic`, `fej`, `fej_expand`, `fej_ge`, `count_pairs`, `qfN_le_count` | Green–Tao proof of (4.2), cutoff + Poisson step (discrete replacement) | `fej K x = ‖∑_{j<K} e(jx)‖²/K`; `fej_ge`: `K|x| ≤ 1/6 ⇒ fej K x ≥ K/4`. `qfN_le_count`: `N ≥ 1`, `R ≥ 1`, `K ≥ 1`, `q ∣ K` for all `q ∈ [1,R²]`; for every `f`, `qfN N β_R f ≤ 24 ∑_{b,b'<N} ‖f b‖‖f b'‖ ∑_{q∈[1,R²]} |w(q)| ∑_{a<q, (a,q)=1} 1[∃ m ∈ ℤ, |(b−b')/N + a/q − m| ≤ 1/(6N)]`. `selBeta_periodic` (`β_R(n + kR!) = β_R(n)`, n ≥ 1) is a side fact, not used | Proved |
| `card_divisors_le_rpow`, `tauMax_le_rpow` | Divisor bound | `∀ δ > 0, ∃ C > 0, ∀ n, τ(n) ≤ C n^δ` (real powers; n = 0 gives 0 ≤ 0); same for `tauMax N = max_{1≤n≤N} τ(n)` with `N^δ` | Proved |
| `totient_ge_rpow`, `abs_selW_le_rpow` | Totient bound; Green–Tao (3.4) | `∀ δ > 0, ∃ c > 0, ∀ n ≥ 1, c n^{1−δ} ≤ φ(n)`. `∀ δ > 0, ∃ C > 0, ∀ R ≥ 1, ∀ q ≥ 1, |w_R(q)| ≤ C q^{δ−1}` (w = 0 off squarefree q) | Proved |
| `sum_near_le_one`, `large_q_part` | Green–Tao proof of (4.2), large q | For `2R⁴ < N`: `∑_{q∈[1,R²]} ∑_{a<q,(a,q)=1} 1[∃ m, |(b−b')/N + a/q − m| ≤ 1/(6N)] ≤ 1`. `large_q_part`: given `|w(q)| ≤ C q^{δ−1}` (q ≥ 1), `δ ≤ 1`, `X ≥ 1`, the count restricted to `q ≥ X` is `≤ C X^{δ−1} (∑_{b<N} ‖f b‖)²` | Proved |
| `GTSmallQ`, `two_R4_lt`, `gtProp42small_of_smallQ`, `targetR_of_smallQ_minor` | Green–Tao (4.5) and the assembly of their proof of (4.2) | `GTSmallQ`: ∃ C N₀, ∀ N ≥ N₀, ∀ B ⊆ range N with `#B ≤ (⌊N^{1/20}⌋·tauMax N²)⁶`: `∑_{b∈B}∑_{b'∈B}∑_{q∈[1,R²], q<#B} q^{1/12−1} ∑_{a<q,(a,q)=1} 1[∃ m, |(b−b')/N + a/q − m| ≤ 1/(6N)] ≤ C·#B^{7/6}`, R = ⌊N^{1/20}⌋. (Green–Tao's (4.5) has weight q^{−1} and |B|^{1+ε/2}; ours has q^{−11/12} and |B|^{7/6}, the form the assembly needs.) `two_R4_lt`: `2R⁴ < N` for N ≥ 3. Constant `24(C_w·max C 0 + C_w)`, N₀ raised to ≥ 3 | Proved |
| `abs_ramC_le` | Ramanujan sum bound (route to `GTSmallQ`, step (ii)) | `q ≥ 1 ⇒ |c_q(n)| ≤ τ(q)·gcd(q, n)` | Proved |
| `dX`, `sum_dX_pow_le`, `sum_inv_lcm_le`, `sum_inv_Icc_le`, `dX_moment_le` | Moments of the restricted divisor function (route to `GTSmallQ`, step (iv)) | `dX X t = #{q ∈ [1, X] : q ∣ t}`. `∑_{t∈(0,N]} dX^m ≤ N ∑_{f : Fin m → [1,X]} 1/lcm f ≤ N ∑_{l∈[1,X^m]} τ(l)^m/l`. `dX_moment_le`: `∀ m, ∀ η > 0, ∃ C > 0, ∀ X ≥ 1, ∀ N, ∑_{t∈(0,N]} dX(X,t)^m ≤ C N X^η` | Proved |
| `rpow_step`, `sum_rpow_le`, `sum_gcd_rpow_le` | Route to `GTSmallQ`, step (ii) | `0<δ≤1`, `k≥1`: `δk^{δ−1} ≤ k^δ − (k−1)^δ`; `∑_{k∈[1,K]} k^{δ−1} ≤ K^δ/δ`; `∑_{q∈[1,X]} q^{δ−1} gcd(q,t) ≤ (X^δ/δ)·dX X t` (all t, X) | Proved |
| `fej_int_shift`, `ind_le_fej`, `sum_cop_eAdd`, `sum_pairs_eAdd`, `sum_swap5`, `sum_fej_eq`, `count_le_fourier` | Route to `GTSmallQ`, step (i) | `1[∃m, |θ−m| ≤ 1/(6N)] ≤ (4/N)·fej N θ`; `∑_{a<q,(a,q)=1} e((j−j')a/q) = c_q(|j−j'|)`; for `q, N ≥ 1` and any finite `B`: `∑_{b,b'∈B}∑_{a<q,(a,q)=1} 1[∃m, |(b−b')/N + a/q − m| ≤ 1/(6N)] ≤ (4/N²)∑_{j,j'<N} ‖∑_{b∈B} e((j−j')b/N)‖²·|c_q(|j−j'|)|` | Proved |
| `specB`, `specB_le`, `specB_zero`, `spec_absdiff`, `sum_absdiff_le`, `sum_specB`, `sum_specB_rpow_le`, `holder_specB` | Route to `GTSmallQ`: grouping, Parseval for a set, Hölder | `H_B(t) = ‖∑_{b∈B} e(tb/N)‖²`; `H_B ≤ |B|²`, `H_B(0) = |B|²`; `‖∑_B e((j−j')b/N)‖² = H_B(|j−j'|)`; `∑_{j,j'<N} F(|j−j'|) ≤ 2N∑_{t<N}F(t)` (F ≥ 0); for `0 < N`, `B ⊆ range N`: `∑_{t∈[1,N]} H_B(t) = N|B|`, `∑ H_B^p ≤ (|B|²)^{p−1} N|B|` (p ≥ 1), and for Hölder-conjugate `p, q` and `W ≥ 0`: `∑ H_B W ≤ ((|B|²)^{p−1} N|B|)^{1/p}(∑ W^q)^{1/q}` | Proved |
| `count_sum_t`, `qsum_ramC_le`, `dX_zero`, `holderConj_25`, `spec_dX_le`, `smallQ_core`, `smallQ_size` | Assembly of `GTSmallQ` | weighted step (i) grouped by `t`; `∑_{q∈[1,X]} q^{1/12−1}|c_q(t)| ≤ C X^{1/10} d_X(t)`; `d_X(0) = X`; `(25/24, 25)` Hölder conjugate; `∑_{t∈[1,N]} H_B(t) d_{|B|}(t) ≤ C N |B|^{26/25+1/100}` for `1 ≤ |B|`, `B ⊆ range N`; the small-`q` sum of `GTSmallQ` (any `R`) `≤ C|B|^{7/6}` when `|B|² ≤ N`; `x ≤ (⌊N^{1/20}⌋·tauMax N²)^6 ⇒ x² ≤ N` for `N ≥ N₀` | Proved |
| `gtSmallQ`, `gtProp42small`, `gtProp42`, `restrictionSel`, **`restrictionR`** | (R) without hypotheses | `GTSmallQ`; `GTProp42small`; `GTProp42`; `RestrictionSel`; **`RestrictionR`** exactly as stated in `Statements.lean` (audited in PR 1) | **Proved** (standard axioms) |
| `targetR_of_lemmaP`, `targetR_of_minor` | What is left | `LemmaP → MainTheorem gammaR`; `LemmaPMinor → MainTheorem gammaR` | Proved |
| `target_of_lemmaP`, `targetR_uniform'`, `exists_class_upper_of_lemmaP` (`WithR.lean`) | Earlier results with (R) discharged | `LemmaP → MainTheorem gammaNote`; `targetR_uniform` without `hR`; `LemmaP → ∃ i, upper density of C_i + C_i ≥ (1/3 + γ_R)/3` | Proved |
| `truncLe`, `truncGt`, `truncLe_add_truncGt`, `vaughan`, `vaughan_apply` (`Vaughan.lean`) | Lemma P minor arcs, step 1: Vaughan's identity | `f_{≤U}(n) = f(n)1[n ≤ U]`, `f_{>U} = f − f_{≤U}`; `Λ_{>V} = μ_{≤U} * log − μ_{≤U} * Λ_{≤V} * ζ + μ_{>U} * Λ_{>V} * ζ` in `ArithmeticFunction ℝ`; pointwise for `n > V` | Proved |
| `norm_eAdd_sub_one`, `four_dist_le_norm_eAdd_sub_one`, `norm_geom_eAdd_le`, `norm_geom_eAdd_le_card`, `norm_geom_eAdd_le_dist` (`TypeI.lean`) | Lemma P minor arcs, step 2: geometric sums | `‖e(θ)−1‖ = 2|sin πθ|`; `4|θ − round θ| ≤ ‖e(θ)−1‖`; `‖∑_{m<M} e(mθ)‖ ≤ 2/‖e(θ)−1‖` (e(θ) ≠ 1), `≤ M`, and `≤ 1/(2|θ − round θ|)` when `θ ∉ ℤ` | Proved |
| `SWBound`, `psiRes` (`LemmaPSW.lean`) | Siegel–Walfisz (Davenport ch. 22, with a `(log x)^A` saving); Tau Ceti `SiegelWalfiszBound`, `psiAP` | `∀ A B > 0, ∃ C, ∀ x ≥ 2, 1 ≤ q ≤ (log x)^B, a ∈ (ZMod q)ˣ: |ψ(x; q, a) − x/φ(q)| ≤ C x/(log x)^A`, `ψ(x; q, a) = ∑_{0<n≤⌊x⌋, n ≡ a} Λ(n)`. Character for character Tau Ceti's definitions (`psiRes = psiAP`), so the two Props are interchangeable by `Iff.rfl` once Tau Ceti is a dependency. Not vacuous: for `q = 1` it is the prime number theorem with error `x/(log x)^A`; it is a theorem (ineffective in `C`) | **Hypothesis** (named literature statement) |
| `VinoBound` (`LemmaPVino.lean`) | Vinogradov's estimate (Davenport ch. 25; Vaughan's form); Tau Ceti `norm_primeExpSum_le` | `∃ C, ∀ N α, c ∈ ℤ, q ≥ 1, gcd(c, q) = 1, |α − c/q| ≤ q⁻²: ‖∑_{1≤n≤N} Λ(n) e(nα)‖ ≤ C (N/√q + N^{4/5} + √(Nq)) (log N)⁴`. Tau Ceti's `primeExpSum N α = ∑_{n∈Icc 1 N} Λ n · expTwoPiI (n α)` and `expTwoPiI α = exp(2πiα)`, which is our `eAdd`; Tau Ceti proves it with `C = 896` | **Proved** (`vinoBound`, from Tau Ceti) |
| `gaussW`, `gaussW_eq_zero`, `norm_gaussW_le_one`, `sum_mul_eAdd_split`, `norm_sum_mul_eAdd_le_of_partial`, `norm_model_sub_le`, `SWBound.uniform`, `abs_partial_res_le`, `norm_model_main_le`, **`norm_major_le`** | Major arcs of Lemma P | `G(a,q) = ∑_{s<q, (Ws+b,q)=1} e(sa/q)`; `G = 0` if a prime divides `q` and `W` but not `a`; `|G| ≤ 1` if `(W,q) = (a,q) = 1`; Abel: partial sums `≤ E` ⇒ `‖∑ c_m e(mη)‖ ≤ (1 + 2π|η|n)E`; SW for all `0 ≤ x ≤ X` with error `C X/(log X)^A` (split at `√X`); `norm_major_le`: for `ξ = a/q + η`, `(a,q) = 1`, errors `≤ E` in all reduced classes mod `Wq`: `‖∑_{m<n}(ϖ⁻¹Λ(Wm+b) − 1)e(mξ)‖ ≤ n/L + q(1+2π|η|n)(E + 3Wq + log X + 1)` | Proved |
| `sum_eAdd_int_div`, `sum_prog_eq_chars`, `sum_abs_LambdaL_sub_le`, **`norm_prog_le_of_minor`** | Minor arcs of Lemma P | `∑_{j<W} e(jt/W) = W·1[W∣t]`; `∑_{m≤(X−b)/W} Λ(Wm+b)e(mξ) = W⁻¹∑_{j<W} e(−b(ξ+j)/W)∑_{1≤k≤X} Λ(k)e(k(ξ+j)/W)`; `∑ |Λ'(Wm+b) − Λ(Wm+b)| ≤ 2√X log X`; if each `(ξ+j)/W` has `c/q` with `K < q ≤ X/K`: `≤ C(2X/√K + X^{4/5}) log⁴X` | Proved |
| `norm_sLam_major`, `norm_sLam_minor`, `ev_major_ineq`, `ev_minor_ineq`, **`lemmaP_of_SW_vino`**, **`targetR_of_SW_vino`** | Lemma P | `K = (log X)¹⁰`; major case: `ξ` within `WK/X` of a rational with denominator `≤ K`; otherwise minor. **`LemmaP` exactly as stated in `Statements.lean`** (audited in PR 1); `MainTheorem gammaR` | **Proved** from `SWBound`, `VinoBound` (standard axioms) |
| `vinoBound`, `swBound_iff`, **`lemmaP_of_SW`**, **`targetR_of_SW`** (`LemmaPTauCeti.lean`) | Tau Ceti `norm_primeExpSum_le`, `SiegelWalfiszBound` | `VinoBound` by unfolding `primeExpSum`, `expTwoPiI` to our `eAdd`; `SWBound ↔ TauCeti.SiegelWalfiszBound` by `Iff.rfl`; `SWBound → LemmaP`; `SWBound → MainTheorem gammaR` | **Proved** (standard axioms) |
| `norm_sum_one_sub_psi_le`, `abs_psiRes_sub_le`, `swBound_nat`, **`swBound`**, **`lemmaP`**, **`targetR_unconditional`** (`SiegelWalfisz.lean`) | Siegel–Walfisz; Tau Ceti `character_psi_le`, `exists_abs_psi_sub_le_mul_exp_neg_mul_sqrt_log`, `psiAP_eq_sum_char` | principal character vs `ψ`: `≤ ω(q) log max(x,1)`; orthogonality: `|ψ(x;q,a) − x/φ(q)| ≤ |ψ(x) − x| + ω(q) log max(x,1) + M` when every nonprincipal twisted sum is `≤ M`; `SWBound` with natural exponents, then real `A, B` via `⌈A⌉, ⌈B⌉` (`log x ≥ 1` is forced by `1 ≤ q ≤ (log x)^B`). `SWBound` is the statement audited in PR 21 (`= TauCeti.SiegelWalfiszBound`), `MainTheorem gammaR` as in PR 20. Checked in source: `character_psi_le` quantifies its constants `c, C` before `q` and `χ`, for every `q` with `NeZero q` and every `χ ≠ 1` | **Proved, unconditional** (standard axioms) |

### 30 Dec 2026: Green–Ruzsa gains (`GreenRuzsa.lean`, `TheoremWG*.lean`, `GammaG*.lean`, `KGain*.lean`)

| Lean | Source | Check |
|---|---|---|
| `maxProperCard G` | `D`, largest proper subgroup | `sSup` of the cardinalities of subgroups `≠ ⊤`; the set is bounded (by `|G|`), so `sSup` is the maximum; trivial `G`: `sSup ∅ = 0`, and then the hypothesis reads `t·min(1, |A|+|B|−t) ≤ #{z : r ≥ 1}` (true). `maxProperCard_le`: `(L+1)·D ≤ N` for `ZMod N` with all prime factors `> L` (a proper subgroup has index a nontrivial divisor of `N`, hence `> L`) |
| `repCount A B z` | `r_{A+B}(z)`, ordered pairs | matches |
| `GreenRuzsa61` | Green–Ruzsa (2005) Prop. 6.1 | quantifies over all finite abelian `G : Type` (universe 0, all that is used), all `A, B`, `1 ≤ t ≤ min(|A|,|B|)`; in `ℤ`. The paper's `D = n/p` (smallest prime `p ∣ n`) equals the largest proper subgroup size. Not false on 23,909 brute-force instances (`ℤ/n`, `n ≤ 12`, and 7 non-cyclic groups; seat LG `code/gr_test.py`); `ℤ/p` case is Pollard's theorem. It is an **argument** of every theorem that uses it, never an axiom |
| `chainP_ge` | dense bound for `P` | conclusion is about `mean3 (chainW f (1−f))`, the same `P` that `chain_bound_pop` (Theorem W) uses, with `f = 1_C` |
| `theoremWG`, `theoremWG4` … `theoremWG12` | Theorem W with gain `c` | hypotheses as `theoremW` (`0 ≤ a ≤ ν`, density range, `e`, `V^{1/2}` small), conclusion `μ(C_t(a)) ≥ m + c` with `C_t = {a⋆a ≥ t}`; the `_L` forms discharge `e`, `V^{1/2}` from "all prime factors `> L`" |
| `two_point_gainK` | new Step 4(b) for `k ≥ 4` | real inequality: `a, b : Fin k → ℝ`, `a, b ≥ 0`, `∑a ≤ 1`, `∑b ≤ 1`, some `a_j > 23/24`, `k ≥ 4` ⇒ `(∑(a+b))²/k + 1/4 ≤ ∑(a+b)²` (i.e. `1/16` after the box normalisation `1/4`); used only through `box_boundGK`, `mono_boundGK` |
| `KCol.prop36GK4`, `KCol.prop36GKgen` | Prop 3.6 (`T^{pop-rob}`) for `k` colours | same shape as `KCol.prop36_K` (deleted units share `ε₀`, popularity threshold `(K_p/D) r_Q(c)`, `W` smooth / `Q₂` rough), share `1/k + γ` |
| `mainTheorem_GR`, `mainTheoremK4_GR` … `mainTheoremK12_GR` | Main Theorem with a gain | conclusions are exactly `MainTheorem γ` (`Statements.lean`) and `MainTheoremK k θ` (`KMain.lean`), already audited; only hypothesis `hGR` |
| `thetaK_gt_GR`, `thetaK_gt_union_GR` | `θ_k > 1/k` for all `k ≥ 4` | `∃ γ > 0` comes **before** the colouring (and before `δ'`), so `γ` is uniform in the colouring; conclusion `MainTheoremK k (1/k + γ)`, resp. `LowerEvenDensityGe (monoSums col) (1/k + γ)` (`Statements.lean`), the latter derived as in `thetaK_ge` (`lowerEvenDensity_of_mainTheoremK`) |
| `theoremWGgen` | one-piece Theorem W | hypotheses `lo ≤ 1/4`, `c ≤ lo³/27648`, `1/L ≤ lo/12`, `4τ + 3e₀ + v₀ ≤ lo⁴/4608`; conclusion as `theoremW` |

Non-vacuity of the conclusions: `MainTheoremK k θ` with `θ ≤ 1/3` (`k ≥ 4`) is consistent with the
proved ceilings (`KColours.lean`); `MainTheorem γ` with `γ ≤ 1/6` with `le_sixth_of_unionForm`.
