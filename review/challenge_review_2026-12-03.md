_Independent review by Claude Sonnet (Anthropic), 3 December 2026, of Challenge.lean against the companion note. Written before the changes it prompted; the review notes in formalization.yaml say what was changed in response._

# Review of MixedMeanSquare Challenge.lean against the companion note

Note file: the repository has no paper/NOTE.tex; the note is /home/claude/mixedmeansquare/paper/mixed_mean_square.tex (same content the yaml refers to). Lemma numbering used below is the note's (3.1 orthogonality, 3.2 the series D_k, 3.3 value at s=1, 3.4 second moments; Props 2.1, 2.2; Theorems 1.1, 1.2).

## Results table

| Note result | Challenge theorem(s) | Verdict | Comment |
|---|---|---|---|
| Thm 1.1, limit form, k>=1 | `tendsto_mixedMean` (hk : 1 <= k) | MATCH WITH A HARMLESS DIFFERENCE | Conclusion `Tendsto (mixedMean k) (comap (Nat.Primes -> N) atTop) (nhds (Ck k))`. Limit is p -> infinity over primes, which is the note's. The rate O(p^(-1/(2k+2)+eps)) is not stated; the yaml and note say so honestly. `mixedMean` is checked below. |
| Prop 2.1 (series form) | `local_hasSum` | MATCH WITH A HARMLESS DIFFERENCE | Hypotheses `|x| < 1`, `eps = 1 or eps = -1` match. `HasSum` over N x N x N x N is unconditional, so it also gives absolute convergence. The Lean statement holds for every k : N (k = 0 included, which I checked by hand: both sides equal 1/((1-ex)^3 (1+ex))), so it is slightly more general than the note's k>=1. The circle-integral sentence is not formalized, which the yaml and note state. |
| Prop 2.2, product over odd l | `hasProd_localFactor` (hk : 1 <= k) | MATCH | `localFactor k (1/q) (chi4 q)` is (1-x^2)^(-2) (1+e x^(k+1))/(1-e x^(k+1)) with x = 1/q, e = chi_{-4}(q). The value is `zetaOdd 2 ^ 2 * mixedFactor k` = zeta_odd(2)^2 R_k. The product is over odd primes (subtype of Nat.Primes outside {2}), unconditional `HasProd`. |
| Prop 2.2, Euler product of L(s, chi_{-4}) (used in its proof) | `hasProd_Lchi4` (2 <= s) | MATCH | Product of (1 - chi4 q q^(-s))^(-1) over odd primes equals `Lchi4 s`. Supporting lemma rather than a displayed statement of the note. |
| Prop 2.2, zeta_odd(2) = pi^2/8 | `zetaOdd_two` | MATCH | |
| Prop 2.2, C_k = (pi^4/48) R_k | `Ck_eq` | MATCH WITH A HARMLESS DIFFERENCE | `Ck k = pi^4/48 * mixedFactor k` is stated for all k : N with no hk. Since `Ck` is defined as 4/3 zetaOdd(2)^2 mixedFactor k, it follows from `zetaOdd_two` for every k, junk values at k = 0 included. Harmless: the note's claim is for k>=1, which is covered. |
| Thm 1.2(1), R_k = product = coprime-pair sum | none | NOT COVERED BY CHALLENGE (yaml overstates) | The yaml `note` lists "Theorem 1.2(1)" as formalized, and `status.scope` lists "the coprime-pair sum for R_k". Challenge.lean has no statement of either form of 1.2(1). `hasProd_localFactor` is the Prop 2.2 product (with the (1-l^-2)^-2 factor), not R_k = prod (1+e l^-k-1)/(1-e l^-k-1). The coprime sum `hasSum_coprime` is in MixedMeanSquare/Model.lean (it exists, with the statement HasSum cpTerm (Lchi4 s ^ 2 / zetaOdd (2s))) but is not in Challenge, so comparator does not check its statement. Note section 4 does say it is "without being restated". The yaml `alignment.statements` correctly omits it. |
| Thm 1.2(2), 0 < R_k | `mixedFactor_pos` (hk) | MATCH | `mixedFactor k = Lchi4 (k+1)^2 / zetaOdd (2k+2)` is exactly L(k+1,chi)^2 / ((1-2^(-2k-2)) zeta(2k+2)). |
| Thm 1.2(2), R_k < 1 | `mixedFactor_lt_one` (hk) | MATCH | |
| Thm 1.2(2), R_k -> 1 | `tendsto_mixedFactor` | MATCH | k -> atTop in N, limit 1. |
| Thm 1.2(3), L(3,chi_{-4}) = pi^3/32 | `Lchi4_three` | MATCH | |
| Thm 1.2(3), R_2 = 15/16 | `mixedFactor_two` | MATCH | I re-derived it: (pi^6/1024)/((63/64)(pi^6/945)) = 15/16. |
| Thm 1.2(3), C_2 = 5 pi^4/256 | `Ck_two` | MATCH | pi^4/48 * 15/16 = 5 pi^4/256. |
| Thm 1.2(3), k = 1, 4, 6 and R_4, R_6, C_4, C_1 = 2G^2 | none | Not formalized | The yaml says "for k = 2" only and "values for even k other than 2" not formalized. Accurate. (C_1 = 2G^2 is not mentioned in the yaml either way.) |
| Lemma 3.1, general form (unit a, any b) | `sum_odd_char` | MATCH | `2 * sum_{chi odd} chi a^-1 * chi b = (p-1) * ([a = b] - [-a = b])` in C, with `IsUnit a`, b arbitrary, `Fact p.Prime`. The note's [a = -b] is the same condition as [-a = b]. Whether `chi a^-1` parses as `chi (a^-1)` or `(chi a)^-1` does not matter for a unit a. |
| Lemma 3.1, small arguments | `sum_odd_char_small` | MATCH WITH A HARMLESS DIFFERENCE | Hypotheses `1 <= a`, `2a < p`, `2b < p` match. The note writes chi(a) conj(chi(b)); Lean has chi(a)^-1 chi(b) = conj(chi(a)) chi(b). The two are complex conjugates of each other and the value [a=b] is real, so the statements are equivalent. The Lean statement also admits b = 0 (chi 0 = 0, RHS 0, consistent with the note's range). Normalization 2/(p-1) vs "2 * sum = (p-1) * ..." is the same. |
| Lemma 3.2 (convergence of D_k(Y) to C_k) | none in Challenge | Not covered by Challenge | The yaml `note` says "the convergence in Lemma 3.2" is formalized. It is in the development (`hasSum_dTerm`, `tendsto_Dk`) but not restated in Challenge.lean, so comparator does not check it. The note's section 4 says this plainly. |
| Lemma 3.3 (value at s = 1) | none in Challenge | Not covered by Challenge | Development only (`norm_LFunction_one_sub_le`), as the note's section 4 says. |
| Lemma 3.4 (second moments) | none in Challenge | Not covered by Challenge | Development only (`sum_norm_sq_le`, `powCount_le`). |
| Inequality (1) / `mean_bound` at p >= 5 | none in Challenge | Not covered by Challenge | The yaml `status.scope` says explicitly "not restated in Challenge.lean". I read `mean_bound` in MixedMeanSquare/Main.lean: its LHS uses the same expression as `mixedMean`, with the same hypotheses (5 <= p, 1 <= k, 2 Y^(k+1) < p). It is a plausible match for (1) but not comparator-checked against anything. |

## Challenge theorems with no counterpart in the note

None. Every Challenge theorem corresponds to a note statement (`local_hasSum`, `Ck_eq` are slightly more general than the note, see above).

## Yaml claims with no Challenge theorem, or overstated

1. Theorem 1.2(1) (product form of R_k and the coprime-pair sum): listed as formalized, no Challenge theorem. The coprime-pair sum is in the development only (`hasSum_coprime`).
2. "the convergence in Lemma 3.2", "Lemmas 3.3 and 3.4", and "inequality (1)": no Challenge theorem. The yaml `scope` admits this for the error bound, but the `sources.note` lists them without that caveat. They are formalized in the development, but their statements are not under comparator's check, so the Palomar claim "formalizes" rests on them only through the development's proofs.
3. The yaml `project.description` calls `tendsto_mixedMean` "this limit"; that is accurate. The statement about the explicit error bound "at every prime p >= 5" is a claim about `mean_bound` only (not in Challenge).
4. Minor: the note's abstract says the proof is "formalized ... together with ... the coprime-pair sum", also not in Challenge.

## Definitions checked

| Definition | Verdict | Comment |
|---|---|---|
| `chi4` | MATCH | n even -> 0, n = 1 mod 4 -> 1, else -1: the character mod 4 (chi_{-4}). Real-valued, defined on N. |
| `Lchi4 s` | MATCH | Series sum chi4(n)/n^s over n in N (n = 0 term is 0/0 = 0). Only used at s >= 2 where absolutely convergent. At s = 1 the `tsum` would be a junk 0, but no Challenge theorem uses s = 1 with `Lchi4` except through `mixedFactor 0` (junk) in `Ck_eq` for k = 0, harmless as above. |
| `zetaOdd s` = `zetaN {two} s` | MATCH | Sum over n >= 1 not divisible by 2 of 1/n^s = (1-2^-s) zeta(s). `PrimeTo`, `zetaN`, `two` are the dependency's definitions, already compared by comparator. `zetaN` takes `s : N`, so only integer s; all uses are integers >= 2. |
| `mixedFactor k` | MATCH | L(k+1,chi)^2 / zeta_odd(2k+2) = L(k+1,chi)^2 / ((1-2^(-2k-2)) zeta(2k+2)). |
| `Ck k` | MATCH | (4/3) zeta_odd(2)^2 R_k, equal to pi^4/48 R_k via `Ck_eq` (the form in Prop 2.2). |
| `localFactor k x e` | MATCH | ((1-x^2)^-1)^2 * (1+e x^(k+1))/(1-e x^(k+1)), as in Prop 2.1. Real division, no truncation. |
| `survivalTerm k x e v` | MATCH | With v = (a,b,c,d): v.1 + k*v.2.2.2 = v.2.1 + k*v.2.2.1 is a + kd = b + kc; term e^(c+d) x^(a+b+c+d). All naturals only in exponents and the condition (no subtraction). |
| `psi k chi x` | MATCH | star(chi(x mod p))^k * chi4((x mod 4).val) on ZMod (4p): conj(chi)^k chi_{-4}. The casts `castHom (dvd_mul_left p 4)` and `castHom (dvd_mul_right 4 p)` are the reductions mod p and mod 4 (note dvd directions fit: p | 4p, 4 | 4p). Value 0 at multiples of p and of 2, as the note's character has. |
| `mixedMean k p` | MATCH | (2/(p-1)) * sum over chi in DirichletCharacter C p with chi(-1) = -1 of ||L(1,chi) L(1,psi)||^2. Real subtraction `(p:R) - 1`, so no truncation. For odd p the number of odd characters is (p-1)/2, so this is the average E_odd. L(1,chi) = `DirichletCharacter.LFunction chi 1` and L(1,psi) = `ZMod.LFunction (psi k chi) 1`: Mathlib analytic continuations, regular at 1 because chi is nontrivial (odd) and psi sums to 0 over a period (as the note's proof of Lemma 3.3 argues; I did not re-prove regularity). Characters mod a prime are all primitive except the trivial (even), so the odd ones are primitive and `LFunction` agrees with the Dirichlet series continuation. The `NeZero` instances are inhabited by `haveI`. |
| Limit filter `comap (Nat.Primes -> N) atTop` | MATCH | Not eventually-trivial (infinitely many primes), so the statement is not vacuous. |
| Statement of `sum_odd_char`, `sum_odd_char_small` odd-character filter | MATCH | `chi (-1) = -1` with -1 in ZMod p, the same filter as in `mixedMean`. |

## Other remarks

- No extra hypotheses on p were found. `tendsto_mixedMean` has only hk : 1 <= k; the note's standing assumption is k >= 1.
- Casts: all real-valued definitions take natural exponents; the complex statements cast p - 1 as `(p - 1 : C)` after casting p, so no truncated natural subtraction.
- Not checked by me: the proofs (comparator's job), and that Mathlib's `ZMod.LFunction ... 1` equals the limit value for a function with zero sum; this is implied by the comparator-verified theorem being provable, and by Mathlib's `differentiableAt` result for sum-zero functions, but I did not look up the Mathlib lemma.

## Count

Discrepancies between Challenge statements and the note: 0.
Notes: 2 (yaml overstatement for Theorem 1.2(1), and the Lemma 3.2/3.3/3.4/inequality (1) claims which have no Challenge theorem, all disclosed in the note's section 4).

SIGN-OFF: APPROVED WITH NOTES
Every Challenge statement matches the note with at most harmless generalizations, but the yaml lists Theorem 1.2(1) (and the coprime-pair sum) as formalized with no Challenge theorem, and the development-only lemmas should be worded as unchecked by the comparator.
