# Residue theorems of 1 January 2027

AI disclosure: written by Claude (Anthropic) agents and checked by a Claude agent. No human has reviewed it yet.

Every result here is a theorem about colourings of the units mod M (the residue model in `Residue.lean`) or mod an odd q (`OddResidue.lean`). The ceilings are the exception: they are statements about colourings of the primes, proved in the same way as `KColoursR6.lean`. Nothing here states θ₃ = 1/2 or θ₄ ≥ 1/3 for the primes. Those would need the residue bound for **every** M, plus a robust form of it for transference.

The proofs rest only on propext, Classical.choice and Quot.sound, with no `sorry` and no `native_decide` (see `verification/axioms.log`).

## Headline theorems

| Theorem | File | Statement |
|---|---|---|
| `oddHit_two` | LemmaSProof.lean | For every odd q > 1, g(q,2) = 1 − 1/minFac q. This is Theorem A, with g(q,j) = `oddHit q j`, the least share of classes mod q hit by same-colour unit sums. |
| `thetaK_le_eleven_over_42` | KColoursR10.lean | θ_k ≤ 11/42 for k ≥ 10 (an explicit colouring mod 420). |
| `thetaK_le_seventeen_over_70` | KColoursR10.lean | θ_k ≤ 17/70 for k ≥ 14. |
| `thetaK_le_eightyseven_over_385` | KColours4620.lean | θ_k ≤ 87/385 for k ≥ 20 (a colouring of U_1155). |
| `thetaK_le_eightythree_over_385` | KColours4620.lean | θ_k ≤ 83/385 for k ≥ 28. |
| `missed_no_clique` | CliqueRelax.lean | Lemma 1: the missed set of a k-colouring contains no k+1 units whose pairwise sums all lie in it. |
| `theoremB_one_prime` | CliqueRelax.lean | For M = 2^a p^e (a ≥ 2) and any number of colours, #D·4p ≤ M(p+1). This is exactly the count of the even classes outside 2U_M, so for one odd prime it is the forced-class bound. |
| `theoremB_prime_pow` | CliquePrimePow.lean | Theorem B for 4-colourings with M = 4 p^e r^f (p < r odd primes): #D·4p ≤ M(p+1), so m₄(M) ≥ (1 − 1/p)/2 ≥ 1/3. |
| `K4_one_prime` | CliqueK4.lean | R3 (m₃ = 1/2) for M = 2^a p^e: every 3-colouring misses at most M/4 even classes. |
| `r3_two_pow_mul` | R3Theorems.lean | R3 for M = 2^a N, with a ≥ 2, N odd and 2N ≤ 3φ(N). |
| `r3_two_pow_mul_three_pow` | R3Theorems.lean | R3 for every 2^a 3^b with a ≥ 2. |

Lean proofs that differ from the paper proofs:
- Lemma S is proved with explicit row families instead of random ones.
- For R3 on 2^a N, the weight lemma is replaced by a unit-invariance argument.
- The two-odd-prime Theorem B is proved by a direct total over the fibres mod p^e, not by the triple system.

Not formalized:
- Theorem B with 8 | M and two odd primes, or with three or more odd primes.
- R3 with two odd primes.
- T₂ at three primes.
- The claims of the pattern developer seat.

## Plain-word statements from the three Lean seats

### L1 statements in plain words (AI disclosure: written by Claude (Anthropic))
Branch lean-w1, worktree /home/user/rg_w1. All listed theorems: axioms [propext, Classical.choice, Quot.sound] only; no sorry, no native_decide.

## Definitions (RamseyGoldbach/OddResidue.lean)
- `hitCount f` (f : ResColouring j q = (ZMod q)ˣ → Fin j): the number of classes c in Z/q (all q classes) such that c = x + y with x, y units of the
  same colour (x = y allowed), i.e. |H(f)| with H(f) = ⋃_i (C_i + C_i). Uses Residue.lean's `IsCovered`.
- `oddHit q j` = (min over all j-colourings f of U_q of hitCount f) / q  (Lean: Nat.sInf of the range, cast to ℚ) = g(q,j) of att/A2, LC/LD.

## Theorem A (two colours, odd modulus)
- `oddHit_two_le`: for every odd q > 1, g(q,2) ≤ 1 - 1/p_min(q) (p_min = Nat.minFac q). Witness `halfCol q p`: u ↦ [u mod p > (p-1)/2];
  `hitCount_halfCol_le`: it hits at most q - q/p classes (no same-colour sum is ≡ 0 mod p).
- `totient_le_hitCount` / `oddHit_ge_totient`: for odd q and any j ≥ 1, every j-colouring hits all φ(q) units, so g(q,j) ≥ φ(q)/q.
- `oddHit_two_primePow`: for odd prime powers q = p^e (e ≥ 1), g(q,2) = 1 - 1/p_min(q).
- `missed_triangle`: for odd q and a 2-colouring, if A, B, C are missed classes then A+B-C, A-B+C, -A+B+C are not all units.
- `hitCount_two_twoPrimes`: for odd primes p < r, e, f ≥ 1, q = p^e r^f: every 2-colouring of U_q hits at least q - q/p classes.
- `oddHit_two_twoPrimes`: g(p^e r^f, 2) = 1 - 1/p_min(p^e r^f) (= 1 - 1/p) for odd primes p < r, e, f ≥ 1.
- `oddHit_two_of_card_primeFactors_le_two`: for every odd q > 1 with at most two distinct prime factors, g(q,2) = 1 - 1/p_min(q).
- (OddResidueGeneral.lean) `PairRel z a b`: not all of a+b-z, a-b+z, -a+b+z are units ((a,b,z) ∉ B(Q)). `TriFree M`: PairRel C A B for all A,B,C ∈ M.
  `LemmaS` (a Prop): for odd Q > 1, z ∈ Z/Q and X ⊆ Z/Q with PairRel z a b for all a,b ∈ X (a = b allowed), |X|·(p_min(Q) - 1) ≤ 2Q (= A2 Claim 2).
  `triFree_missed`: the missed set of a 2-colouring is TriFree. `card_triFree_le`: LemmaS → every TriFree M ⊆ Z/q (q odd > 1) has |M|·p_min(q) ≤ q.
  `oddHit_two_of_lemmaS`: LemmaS → g(q,2) = 1 - 1/p_min(q) for every odd q > 1.
- (LemmaSProof.lean) `KFam Q s z`: a nonempty finite family of rows Fin s → Z/Q, any two positions of a row in B(Q) w.r.t. z, every class equally
  often in every column. `katona_bound`: KFam Q s z and X with the pair property ⇒ |X|·s ≤ Q. `kfam_mul`: families multiply under CRT.
  `kfam_prime`: for a prime l and 2 ≤ s with 2s+1 ≤ l, a family exists for every z ∈ Z/l. `lemmaS : LemmaS` (Lemma S proved, unconditionally).
- **`oddHit_two`: for every odd q > 1, g(q,2) = 1 - 1/p_min(q). (Theorem A, all odd q, unconditional.)**

## Mod-4 reduction (LC Claim 1) (RamseyGoldbach/OddResidueMod4.lean), q odd
- `exists_hitCount_le_coverCount`: every k-colouring g of U_{4q} has a k-colouring F of U_q (its restriction to units ≡ 1 mod 4) with
  hitCount F ≤ coverCount g (coverCount = number of covered even classes mod 4q, Residue.lean).
- `oddHit_mul_le_coverCount`: q · g(q,k) ≤ coverCount g for every k-colouring g of U_{4q} (i.e. m_k(4q) ≥ g(q,k)/2 since |E_{4q}| = 2q).
- `coverCount_mod4Col_le` / `exists_coverCount_le_hitCount`: for every j-colouring F of U_q, the 2j-colouring u ↦ (u mod 4, F(u mod q)) of U_{4q}
  has coverCount ≤ hitCount F (i.e. m_{2j}(4q) ≤ g(q,j)/2).
- `two_colours_mod4q`: for odd q > 1 with at most two distinct prime factors, every 2-colouring of U_{4q} covers at least q(1 - 1/p_min(q))
  even classes, and some 4-colouring covers at most q - q/p_min(q). `two_colours_mod4q_all`: the same for every odd q > 1.

## Ceilings (same form as thetaK_le_three_tenths: for every k ≥ k0 and δ > c, the explicit lifted k-colouring of the primes
## has monoSums whose lower density among even numbers is not ≥ δ; hence θ_k ≤ c)
- `thetaK_le_eleven_over_42` (KColoursR10.lean): k ≥ 10, c = 11/42 (rule R10 of lb/LC, colours (p mod 4, p mod 3, half_5 or tri); 55 of 210 classes mod 420).
- `thetaK_le_seventeen_over_70` (KColoursR10.lean): k ≥ 14, c = 17/70 (rule R14; 51 of 210 classes mod 420).
- `thetaK_le_eightyseven_over_385` (KColours4620.lean): k ≥ 20, c = 87/385 (LC's 10-colouring of U_1155 lifted by p mod 4; 522 of 2310 classes mod 4620).
- `thetaK_le_eightythree_over_385` (KColours4620.lean): k ≥ 28, c = 83/385 (LC's 14-colouring of U_1155; 498 of 2310 classes mod 4620).
  Primes 3,5,7,11 get chosen colours (R14: 3 goes to the "not 1 mod 3" branch; 4620: 3,5,7,11 -> 4,5,7,1 resp. 6,6,2,3) so that s + p stays in H.

### L2 statements (plain words), for the statement audit
AI disclosure: written by Claude (Anthropic), Lean seat L2, round lean1, 1 Jan 2027.
All in namespace RamseyGoldbach; worktree /home/user/rg_w2, branch lean-w2. Definitions from Residue.lean:
ResColouring k M = (ZMod M)ˣ → Fin k; IsCovered g c = ∃ units x y, x + y = c ∧ g x = g y (x = y allowed);
evenClasses M = classes with even representative; missedSet g = even classes not covered; coverCount g = #covered even classes.
All theorems: axioms propext, Classical.choice, Quot.sound only. RESIDUE FORM ONLY; nothing is claimed about theta_k.

## RamseyGoldbach/CliqueRelax.lean
- missed_no_clique (k, M, M ≠ 0): for any k-colouring g and ANY family w_0..w_k of k+1 units (repetitions allowed),
  there are indices i ≠ j with w_i + w_j NOT in missedSet g.  [Lemma 1 of P3: missed set is K_{k+1}-free]
- missed_no_clique': same, negated form: not all pairwise sums (i ≠ j) of k+1 units lie in missedSet g.
- two_unit_not_missed: u + u is never in missedSet g (the missed set avoids 2U_M).
- card_evenClasses_eq: for even M, #evenClasses M = M/2.
- theoremB_one_prime: M = 2^a p^e, p odd prime, a ≥ 2, e ≥ 1, ANY number k of colours:
  #(missedSet g) * (4p) ≤ M (p+1), i.e. at most (M/4)(1+1/p) even classes are missed.
- coverCount_theoremB_one_prime: same hypotheses: M (p-1) ≤ coverCount g * 4p  (covered share ≥ (1-1/p)/2 of the M/2 evens).
- coverCount_third_one_prime: same hypotheses: M ≤ 6 * coverCount g (covered share ≥ 1/3).

## RamseyGoldbach/CliqueK4.lean
- core_K4 (2-adic core of P3's K4-a): A with 4 | A and every odd class mod A a unit; N+, N- ⊆ {c ≡ 0 mod 4},
  N0 ⊆ even classes; if there are no units g1 g2 d1 d2 of ZMod A with g1+g2 ∈ N+, d1+d2 ∈ N-, and all four gi+dj ∈ N0,
  then #N+ + #N- ≤ A/4 or #N0 ≤ A/4.
- K4_crt: general CRT form (A = 2-adic-like part as above, P odd coprime to A, p ≥ 3, p | P, classes mod P prime to p
  are units, exactly P/p classes mod P divisible by p): every 3-colouring of U_{AP} has #missedSet * 4 ≤ AP.
- K4_one_prime: M = 2^a p^e, p odd prime, a ≥ 2, e ≥ 1, g a 3-colouring: #(missedSet g) * 4 ≤ M.
- coverCount_K4_one_prime: same: M ≤ 4 * coverCount g (covered share ≥ 1/2, i.e. m_3(M) = 1/2 lower bound in residue form).

## RamseyGoldbach/CliqueTwoPrimes.lean
- card_AB_le: r odd prime, A0 B0 ⊆ ZMod r; if no u, v, w ≠ 0 with u+w, -u+w ∈ A0 and v+w, -v+w ∈ B0, then #A0 + #B0 ≤ r+2.
- card_fib_zero_le (C5 core, CRT form): fibre facts for M = 4 r P.
- theoremB_two_crt: CRT form: r odd prime, P odd coprime to 4r, p | P (units/count hypotheses as in K4_crt), p+1 ≤ r,
  g a 4-colouring of U_{4rP}: #missedSet * p ≤ r P (p+1).
- theoremB_two_primes: M = 4 p^e r, p < r odd primes (p ≠ 2), e ≥ 1, g a 4-colouring: #(missedSet g) * 4p ≤ M (p+1).
  NOTE: r to the FIRST power only; M = 4 p^e r^f with f ≥ 2 is NOT proved here; 8 | M with two odd primes NOT proved.
- coverCount_theoremB_two_primes: same: M (p-1) ≤ coverCount g * 4p.

## RamseyGoldbach/CliquePrimePow.lean (supersedes the r^1 restriction above)
- card_pset_ge, card_bad_le, card_le_of_pset_empty, card_AB_le_pow: P3 §2.3b counting lemmas in ZMod R
  (|P(w)| ≥ 2|X| - R - R'; ≤ 4|E| bad partners; residue-pair argument |X| ≤ 2R'; cases (i)/(ii):
  |A0|+|B0| ≤ R + 2R' or ≤ R + R' + 4j).
- noK5_pow: the K5 (1,u,s),(1,c-u,s),(3,v,s),(3,c-v,s),(1,w,t) in CRT coordinates (from missed_no_clique', k = 4).
- theoremB_pow_crt: CRT form with R odd, r | R, residue hypotheses, P as before, 3 ≤ p, p + 2 ≤ r:
  every 4-colouring of U_{4RP}: #missedSet * p ≤ R P (p+1).
- theoremB_prime_pow: M = 4 p^e r^f, p < r odd primes (p ≠ 2), e ≥ 1, f ≥ 1, g a 4-colouring:
  #(missedSet g) * (4p) ≤ M (p+1)   [Theorem B of P3 for every M = 4 p^e r^f].
- coverCount_theoremB_prime_pow: same hypotheses: M (p-1) ≤ coverCount g * 4p (share ≥ (1-1/p)/2 ≥ 1/3).
NOT proved: 8 | M with an odd prime factor beyond 2^a p^e (i.e. 2^a p^e r^f with a ≥ 3), three or more odd primes,
K4 / R3 for two odd primes (P3's K4-r, K4-rf), M = 2^a alone (no odd prime). Nothing about theta_4 or theta_3.

### L3 statements (plain words) -- AI disclosure: written by Claude (Anthropic)
Branch lean-w3 (worktree /home/user/rg_w3), commits d56ff65, 6ba3d2b. Namespace RamseyGoldbach.R3.
Definitions reused from Residue.lean: ResColouring 3 M = (ZMod M)ˣ → Fin 3, IsCovered, evenClasses, missedSet, coverCount.

1. lemmaP (R3LemmaP.lean). For a >= 2 and any α, β : ZMod 2^a → Fin 3, let Xs α β be the set of x + y with x, y UNITS of
   ZMod 2^a and α x = β y. Then 3·2^(a-2) <= |Xs α α| + |Xs β β| + |Xs α β|. (Values of α, β at non-units are irrelevant.)
   This is Lemma P of P2 rewritten on the units of Z/2^a instead of the 2-adic coordinate y in Z/2^(a-1).
2. lemmaP_cyclic (R3LemmaPCyclic.lean). Exactly P2's Lemma P: for a >= 2, n = 2^(a-1), any α, β : ZMod n → Fin 3, with
   Xc α β = {y + y' : α y = β y'} (all positions, y = y' allowed): 3n <= 2(|Xc α α| + |Xc β β| + |Xc α β|), i.e. >= 3n/2.
3. exists_unit_add_unit (R3Smooth.lean). For odd n, every t in ZMod n is v + (t - v) with v and t - v units.
4. fibre_bound (R3Smooth.lean). Product form of Theorem 2: a >= 2, N odd with 2N <= 3φ(N), any G : ZMod 2^a → ZMod N → Fin 3.
   Hit G t = set of s in ZMod 2^a such that s = x + y, t = v + w with x, y, v, w units and G x v = G y w.
   Then 2^(a-2)·N <= Σ_t |Hit G t|.
5. r3_two_pow_mul (R3Theorems.lean) = Theorem 2. a >= 2, N odd, 2N <= 3φ(N) (i.e. N/φ(N) <= 3/2), M = 2^a·N:
   every g : ResColouring 3 M has 4·|missedSet g| <= M (at most M/4 of the M/2 even classes missed).
   coverCount_two_pow_mul: same hypotheses, |evenClasses M| <= 2·coverCount g.
6. r3_three_mul_two_pow = Theorem 1: for a >= 2, every g : ResColouring 3 (3·2^a) has 4·|missedSet g| <= 3·2^a.
7. r3_two_pow: for a >= 2, every g : ResColouring 3 (2^a) has 4·|missedSet g| <= 2^a.
8. r3_two_pow_mul_three_pow = Corollary: for a >= 2, b >= 0, every g : ResColouring 3 (2^a·3^b) has 4·|missedSet g| <= 2^a·3^b.
All: axioms propext, Classical.choice, Quot.sound only; no sorry, no native_decide.
