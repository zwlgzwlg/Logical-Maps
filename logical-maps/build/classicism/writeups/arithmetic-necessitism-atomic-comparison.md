# Compare at the atoms without forming any joins

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 1 January 2027.

**Theorem.** Arithmetic Necessitism, Atomicity at all relation types and ND imply Necessity of Second-Order Analysis. Only local 5 is needed from ND.

This replaces the proof of [second-order comparison](second-order-by-comparing-atoms.html), including its older conclusion by the existing implication of Arithmetic Necessitism from necessary Countable Boolean Completeness. The change is to **choose the witness atom first**. Its decisions supply the code of the required real. We never have to code an arbitrary set of numbers from the starting point.

Fix a type and use [the translation](atomicity-r-and-countable-boolean-completeness-r-imply-necessity-of-analysis.html) to its Frege numbers N, their properties up to agreement on N, and invariant relations. Suppose a real structure possible. Hence the Peano condition is possible and it holds necessarily by local 5 and numerical descent (Goodsell's Lemma 5). Therefore N is rigid by Arithmetic Necessitism. Old numbers remain distinct and arithmetic agrees on them, by the usual Peano calculations. Compare any two current atoms p,q entailing that there is a real structure. Opposite answers on a sentence would yield such atoms by Atomicity.

Use as real parameters all current rigid parts of N. They retain their membership verdicts on present numbers. For a negative verdict use the complement of the singleton of the excluded number as a necessary upper bound by persistent distinctness and weak inextensibility. At any visit two rigid parts agreeing on N there are identical, by mutual weak inextensibility and persistence.

**Witnesses.** If p entails that a number satisfies a formula, some current number does so under p, since otherwise weak inextensibility of N applied to the negative p-conditional gives a contradiction. For reals, suppose p entails the existence of a property X satisfying a matrix φ invariant under agreement on N at p. By Atomicity take an atom W below the property of X given by p and φ(X). Its existential projection is p by nonzeroness and atomicity of p. Put
\[
 D(n) = N(n)\land\Diamond\exists X\,(W(X)\land X(n)).
\]
For each current number n the second conjunct is settled by 5 and 4. Thus its settledness holds necessarily of all numbers by weak inextensibility of N. It follows that D is rigid. It persists, and at any point a test U necessarily accepting each D-member makes the test “the second conjunct fails or U holds” necessarily accept each current number there. Use weak inextensibility of N at that point.

For each current n, W decides X(n) and D(n) records exactly that answer throughout. Hence necessarily all W-members agree with D at n. Apply weak inextensibility of N once at the source to extend that very test to all numbers necessarily. Thus p entails φ(D). The same argument works with q and with other parameters held fixed.

**Comparison.** Induct on translated formulas using actual numbers, current rigid parts of N and any relation parameters invariant at both atoms with the same verdict at both on every such tuple. The atomic cases follow by these conditions and the witness observations (real inequality is witnessed by a number). Boolean steps use atomicity. For the number and real quantifiers the preceding witness argument suffices in each direction.

If p entails existence of an invariant relation satisfying the matrix, take W an atom of such relations Y under p. For tuples u form
\[
 D(u)\iff\exists v\big(v\equiv u\land
   \text{each real entry of }v\text{ is a rigid part of }N
   \land\Diamond\exists Y(W(Y)\land Y(v))\big).
\]
Here the numerical slots must agree and real slots must agree on N. For a tuple of parameters as above v must be that very tuple. The possibility records W's decision, settled by 5 and 4, so D qualifies for the induction at both p and q. At p all W-members agree with D on all relevant tuples. Otherwise existentially quantify a discrepant tuple first and the W-member inside. The matrix on that tuple is invariant. The number and real witness observations then give a discrepant tuple of the chosen parameters, impossible by W's decision. Thus D witnesses the matrix at p by extensionality, and the induction hypothesis gives the witness at q. Reverse the roles for the converse.

The same argument at each type proves the theorem. First-order analysis follows by restriction. Plenitude supplies ND, and CH is one of the second-order sentences.
