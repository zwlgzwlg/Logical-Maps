# Comparing two possible analyses directly

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

Over C, **ND, Atomicity at relational types and necessary Countable Boolean Completeness imply Necessity of Second-Order Analysis.** The sufficient ingredients are local 5, relational Atomicity, local countable joins of numerical haecceities and rigidity of the numbers when real structures are possible. We compare two atoms directly, saving the uncountable joins used to reproduce arbitrary relations from the current point.

Use [the published translation and steps (a)–(e)](atomicity-r-and-countable-boolean-completeness-r-imply-necessity-of-analysis.html). Fix the type σ, write N for its numbers and suppose a real structure possible. By [the numerical argument](necessary-countable-boolean-completeness-implies-arithmetic-necessitism.html), N is rigid. Its Peano conditions hold necessarily by possibility, numerical descent (Goodsell's Lemma 5) and 5. Distinct present numbers remain distinct. Write p,q for any two atoms each entailing existence of such a structure. Opposite verdicts would give two such atoms by Atomicity.

Use the source code X̂ obtained by joining the singletons of the present numbers satisfying X. It is below N, and for each current number m its membership is settled, using the complement of the singleton of m as an upper bound in the negative case. This settledness therefore holds necessarily for all numbers by 4 and weak inextensibility of N. Thus X̂ is rigid. Indeed it persists, and at any visit if U necessarily covers its current members, then ¬X̂ ∨ U necessarily covers every current number. Apply weak inextensibility of N there. Consequently, at any visit, a rigid part of N agreeing on N with X̂ is identical to X̂, by mutual weak inextensibility.

In the translated language take actual numbers and codes X̂ as first-order parameters. For higher-order parameters use any single relation name Q, invariant at p and q, whose verdict on each tuple of such parameters agrees between p and q. This includes tuple sorts with both real and numerical places. We claim every translated formula with these parameters agrees between p and q. Atomic predications agree by hypothesis and the published numerical and real calculations. Equality of relations, if used extensionally, expands by quantification. Boolean steps use atomicity and the first-order quantifier steps use (c) and (e) on each side, since the matrices are invariant.

Suppose p entails that some invariant relation Y satisfies the matrix φ. Take a source atom W below the predicate on Y requiring p, invariance and φ(Y). Its existential projection is p. For every tuple a of source numbers and real codes, W decides evaluation at a. Define an invariant relation D on tuples u by

    D(u) iff ∃v (v ≡ u and each real entry of v is a rigid part of N
                 and ◇∃Y (W(Y) and Y(v))).

Here ≡ requires equal numbers and agreement of corresponding real entries on N. On a transported tuple a as above, v must be that very tuple, which itself qualifies. Thus D(a) has the same verdict at both atoms. A positive W-decision makes the possibility true necessarily by 5 and a negative decision makes it impossible by 4.

At p, every W-member agrees with D on all arguments. Otherwise p would entail an existential discrepancy, and (c) and (e) would give such a discrepancy on a tuple a as above, contrary to W's decision. Thus p entails φ(D) by extensionality. The induction hypothesis transfers this to q, giving the witness there. Interchanging the two atoms gives the reverse implication. This finishes the induction and excludes opposite verdicts.
