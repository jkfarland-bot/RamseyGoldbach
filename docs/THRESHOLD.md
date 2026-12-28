# How large is the threshold Z₀?

## What Lean now shows (`targetR_uniform`, `An_spec`)

Fix δ' ∈ (0, 3/100] and the restriction constant C₃ of (R). The proof builds, **with no choice operator in any definition** (no `Classical.epsilon` or `Classical.choose`; the proofs still use the usual axioms, as all of Mathlib's real analysis does):

- the restriction constant on grids, `C = 4·max(C₃, 0) + 16384` (`restriction_grid`);
- all the Lemma TR constants, level by level (`ldseq`). The last non-explicit step was the Gaussian pair `(A, n_B)`, which was picked by `Classical.epsilon`. It is now the explicit pair `n = ⌈e⁴ k!/(c^k ε)⌉ + 1`, `A = n²/((d+1)π²)`, with `k = 2d + 1` and `c = ρ²/((d+1)π²)` (`AAn`, `nAn`, `An_spec`);
- the level `L = L₁ + R`, where `R = ⌈4/δ'⌉ + 4 + max_i (Q₀(i) + ⌈2/(δμ_iτ_i)⌉)`, and the modulus `W = W_L = 4∏_{3≤l≤L} l`;
- the constant `c = min_i c*_i / 2` and a number `B = max_i x₁(i) + W + 10`.

`targetR_uniform` states: **if Lemma P holds at this one level L beyond XP, then every Z ≥ 2(B + XP) + 2 + ⌈3/δ'⌉ satisfies the count of the Main Theorem.** So Z₀ is an explicit affine function of a single number, Lemma P's threshold XP(L) at one modulus. The old `targetR` follows by taking XP from Lemma P.

## Sizes

- **W alone.** L ≥ L₁ = 10¹⁶, so W_L ≥ ∏_{l ≤ 10¹⁶} l = e^{θ(10¹⁶)} ≈ e^{10¹⁶}. Since B ≥ W, Z₀ > e^{10¹⁶} whatever XP is.
- **The Lemma TR levels.** The number of levels is I = ⌈24/(δ ε_G ε₀)⌉ + 1, with δ = δ'/10, ε_G = 10⁻⁶ and ε₀ = Π(L₁)c'²/128 ≈ 3·10⁻¹³. That gives I ≈ 8·10²⁰/δ'. At each level the box size n is at least a factorial of the previous dimension, and the dimension grows by 192πC/κ⁴ with κ falling. So Q₀(I), and with it L, R, W and Z₀, is a tower of exponentials of height about I, roughly 10²² for δ' = 3/100.
- **XP(L).** Lemma P at the modulus W_L comes from the prime number theorem in progressions mod W_L. For one fixed modulus this is effective in principle, since the possible exceptional zero of one modulus is a definite number. No usable bound is known for a modulus of size e^{10¹⁶} or more, so XP has no numerical value. The note's "Z₀ is ineffective" refers to this.

## What this means

The threshold can now be written down, given XP(L), but it is far beyond any computation. Checking all Z below Z₀ by computer, which was the motivation for item 4, is not possible with this proof. Bringing Z₀ within reach would need a different transference argument, not better bookkeeping, for two reasons:

- Z₀ is at least W_L, and W_L > e^{10¹⁶}.
- Z₀ is at least a tower whose height comes from the energy-increment iteration.

**Update (26 Dec).** (R) is now proved in Lean (`restrictionR`), so `targetR_uniform'` (`WithR.lean`) states the
threshold with no restriction hypothesis. The constant `C₃` comes out of the proof's existential constants (divisor
bound, moments of `d_X`, Green–Tao's dyadic and duality steps); it is effective in principle but not extracted
numerically here. Lemma P's `XP` is likewise existential. **Update (28 Dec).** Lemma P is proved via Tau Ceti's uniform prime number theorem for characters, which rests on its formal exclusion of Landau–Siegel zeros rather than on Siegel's theorem, so `XP` is effective in principle; it is not extracted numerically.
