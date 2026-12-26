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
