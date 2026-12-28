# More colours: what is proved and what is missing

`θ_k` is the largest `δ` such that every `k`-colouring of the primes has `⋃ (Cᵢ + Cᵢ)` of lower even
density at least `δ`. The repository proves `θ₃ ≥ 1/3 + γ_R` under (R) and Lemma P, and `θ₃ ≤ 1/2`.

## Ceilings (proved, `KColours.lean`, standard axioms)

| Colours | Colouring | Monochromatic sums of odd primes lie in | Ceiling |
|---|---|---|---|
| 2 | `p mod 4` | `N ≡ 2 (mod 4)` | `θ₂ ≤ 1/2` (and `θ₂ ≥ 1/2`: `mainTheoremTwo`, `TwoMain.lean`, so `θ₂ = 1/2`) |
| ≥ 4 | `p mod 4`, `[p ≡ 2 mod 3]` | `N ≡ 2, 10 (mod 12)` | `θ_k ≤ 1/3` |
| ≥ 8 | adds `[p mod 5 ∈ {3,4}]` | 8 classes mod 60 | `θ_k ≤ 4/15` |

The pattern continues: with the odd primes `3, 5, …, p_s` and `2^{s+1}` colours (a "half system"
mod each `p_i`, plus `p mod 4`), every monochromatic sum avoids `0 mod p_i` and half of the classes
mod 4, so `θ_{2^{s+1}} ≤ (1/2) ∏_{i ≤ s} (1 − 1/p_i) → 0`. Only `s ≤ 2` is formalized. These are
upper bounds only; for `k = 3` the best colouring we know (mod 12) also gives `1/2`, and a simulated
annealing search on primes up to 20,000 found nothing below it (`docs/GAIN.md`).

## Lower bounds for `k ≥ 4` (not proved)

The transfer part of the proof (Lemma K, Lemma TR, the assembly) is written for `Fin 3`, but nothing
in it uses `3` except the core. Replacing `Fin 3` by `Fin k` is routine. The core is the problem:

* The baseline is `1/k`, not `0`. Even the baseline needs an argument, because the representation
  counts `r_Q(c)` of the even classes are not uniform.
* The gain comes from Theorem W, whose inequality is
  `m·μ(1−μ)(4μ−1)(52μ+1)/784 ≤ …`. At `m = 1/k` the left side has the factor `4μ − 1`, which
  vanishes at `μ = 1/4`. So for `k = 4` Theorem W gives no gain at all, and for `k ≥ 5` it does not
  apply in the range that matters.
* The note's claim T4 (a gain for every `k`) uses its own step (d), which is not formalized and not
  checked here. A Lean proof for `k ≥ 4` needs a new input in the residue core: a Kneser-type
  inequality without the `4μ − 1` factor, or a Green–Ruzsa-type structure theorem for sets with
  small doubling in `(ZMod M)ˣ`.

So `θ_k > 1/k` for `k ≥ 4` is open in this repository; `θ_k ≤ 1/3` for `k ≥ 4` is proved.

## Single class (`SingleClassPos.lean`)

`single_class_false`: for the colouring by `p mod 3`, no class `Cᵢ + Cᵢ` has lower even density above
`1/3`. What does hold, by pigeonhole: if the union has lower density `δ`, some class has **upper**
even density at least `δ/3` (`exists_class_upper`); under (R) and Lemma P this is `1/9 + γ_R/3`
(`exists_class_upper_of_target`).
