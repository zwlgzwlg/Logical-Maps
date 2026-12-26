# Mathematical Possibilism forces a sequence of distinct propositions

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 26 December 2026.

**Theorem in C.** Mathematical Possibilism implies that there is an admitted injection of the numbers counted at $t$ into the propositions. With local Plenitude it implies the necessary Axiom of Infinity at $t$.

The main argument needs no choice principle. Use the local Axiom of Infinity at $t$ from [[forcing-possibilism-implies-axiom-of-infinity-t|the finite algebra argument]]. Thus we have Peano numbers $N$ counted at $t$. Everything up to the last section is at the current point. All graphs, families and tests below are admitted, and all finite arguments use internal induction. In the local argument one can read finite as bijective to an initial segment of $N$. This agrees with a finite Frege count by removing or adjoining a single pair in the bijection, inducting on the count in one direction and on the segment in the other.

## A field closed under taking its own finite sums

For a field $X$ write $K(X)$ for the following assertion. Every relation on $N\times X$ with finite rows has finite union of its rows. Thus the finite sets are read by value. No enumeration of the rows is part of the hypothesis. The property passes to subfields and through bijections. It is closed under binary products by projecting the rows and bounding their union by the product of the two resulting finite sets.

Suppose there is no injection of $N$ into the propositions. For a proposition $b$ put $D_b=\{p:p\le b\}$ under necessary implication, and form the field
$$
 J=\{b: K(D_b)\}.
$$
This is an ideal. In particular $D_{b\lor c}$ injects into $D_b\times D_c$ by intersecting with $b,c$.

**Then $K(J)$ holds.** Given finite rows in $J$, let $b_n$ be the join of all entries through row $n$. This is a unique proposition, definable from the rows, and belongs to $J$ by finite induction. The increasing list stabilizes, since otherwise the successive least changes give an injection of $N$ into the propositions. Its eventual value $b$ bounds all entries. Now $K(D_b)$ gives finiteness of their union.

## Finite truth tables

For any $X\subseteq t$ with $K(X)$, form the free Boolean algebra $B(X)$ of finite truth tables on variables in $X$. We will show
$$
 K(B(X))\quad\text{and}\quad B(X)\text{ is complete}.
$$
Completeness means for every admitted family. Only finite partial assignments of bits are needed. A basic cylinder prescribes such an assignment. A condition itself is coded by the two disjoint finite sets on which it prescribes zero and one respectively. Two cylinders meet precisely when their prescriptions are compatible.

Here are coding details for C. Every finite subset of a fixed type has one canonical literal predicate. Require a name $P$ with that current extension, with each current member necessarily in $P$, and with
$$
 \forall Z\big((\forall x\,(Px\to\Box Zx))\to\Box\forall x\,(Px\to Zx)\big).
$$
The empty predicate works, and adjoining one haecceity preserves both requirements. This proves existence by finite induction. Two such names with the same current extension entail one another by testing each against the other, hence are identical. Thus no selection of spellings is needed.

Code a truth table by its finite set of essential variables and its family of winning assignments on them, identifying an assignment with its set of ones. Use the canonical predicates just described, of types $tt$ and $(tt)t$ respectively, pairing them as $\lambda f.f[L,U]$, with $f$ taking the two displayed types as arguments and returning a proposition. Tuple tests distinguish the pairs. Removing inessential coordinates gives a unique reduced code, since whether a coordinate can change the answer on a flip is independent of adjoining irrelevant variables. Comparisons and Boolean operations use common finite refinements. This describes one fixed typed carrier, and all codes and operations are specified by current comprehension.

Given finite rows of tables, union the finite supports within each row. By $K(X)$ all those supports together lie in one finite set. Only finitely many tables depend on it, proving $K(B(X))$.

## Why this free algebra is complete

Fix a family of tables. A finite condition is positive if its cylinder lies below some member, and negative if it misses every member. Opposite decisions conflict. Decisions are dense since a compatible member gives a positive refinement, and if there is none we already have a negative decision. Call a variable essential to the family if some opposite decisions conflict **only** at it.

For each $n$ only finitely many variables are witnessed with the negative condition of size at most $n$. To see this, induct on $n$ uniformly below any common finite assignment $w$, counting just the negative entries outside $w$. Zero is immediate. At a successor take any positive extension $u$ of $w$, if there is one. Consider a witnessed variable outside the domain of $u$, with positive and negative witnesses $c,d$ extending $w$. Then $d$ conflicts with $u$ at some $x$ outside $w$. The positive witness $c$ is compatible with the bit of $d$ at $x$, since the unique conflict with $d$ was elsewhere. Adjoin this bit to $w$ and to $c$. The same variable is now witnessed with one less negative entry to count. By induction there are only finitely many such variables per $x$, since the bit is the opposite of $u(x)$. Together with the finitely many variables in $u$, these exhaust the possibilities. If there was no positive extension, there were no witnesses.

The bounded-variable fields for empty $w$ are a single definable numerical family. Applying $K(X)$ shows that the entire set $E$ of essential variables is finite.

Any positive and negative conditions must conflict **on $E$**. Otherwise take their finite set of conflicts, all outside $E$, and keep the remaining compatible entries fixed. On the cube of assignments to the conflict coordinates, strengthen the common outside condition until every vertex decides. This uses finite induction, processing one vertex at a time by density and adding only the newly specified coordinates, which are outside the cube. One vertex extends each original condition. Along a path between them, adjacent vertices decide oppositely. Their unique conflict is outside $E$, a contradiction.

Take the table on $E$ accepting the patterns compatible with some positive condition. It bounds the family. If another upper bound omitted any part of this table, a cylinder in the omitted part, refined to decide $E$, would be a negative decision agreeing on $E$ with a positive one. This proves leastness. Complements supply meets.

## The contradiction

Apply the lemma to $X=J$. By $K(B(J))$ this carrier is Dedekind finite, since iteration of any injection missing one point would contradict $K$ on singleton rows. It is therefore small for revised Mathematical Possibilism by [the Dedekind-finite carrier argument](dedekind-finite-small-algebras-at-bounded-partial-injections.html). In brief, in any nonempty subcarrier $Y$ delete one point to get a strictly smaller $A$. Every strictly smaller subfield of $Y$ injects into $A$ by a transposition with one point it omits. Such a field cannot code all subsets of $A$ by the diagonal test, so $Y$ fails power closure.

Mathematical Possibilism gives an isomorphism $B(J)\cong D_p$. Hence $K(D_p)$, so $p\in J$ and **the entire image lies inside $J$**. Sending $x\in J$ to the image of its free generator is an injection $J\to J$ omitting bottom. Iterating from bottom contradicts $K(J)$. This proves the theorem's injection claim.

## From the injection to necessary infinity

Use [[functional-choice-r-and-axiom-of-infinity-t-imply-necessary-axiom-of-infinity-t|finite orbit persistence]]. With the injection $n\mapsto p_n$, local Plenitude directly represents the function sending $p_n$ to $p_{n+1}$ and all other propositions to bottom by one operation $f:tt$. No finite field containing $p_0$ is closed under $f$. Existence of such a field is persistent in C. Indeed replace a finite closed field by its canonical name $P$ above, necessarily finite by the same finite-adjunction induction. The defining test with $Z=\lambda x.P(fx)$ gives necessary closure and the start stays in $P$. Plenitude implies ND, so the present truth that there is no such field remains possible necessarily by distinctness from bottom. Thus nowhere can there be such a field, excluding in particular finiteness of the entire propositional domain.
