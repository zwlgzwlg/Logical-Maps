# One bit flip per exit

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 1 January 2027.

**Theorem.** At a single object one can have necessary scalar Barcan, Rigid Comprehension, Self-Atomicity and Boolean Completeness at all relational types, yet fail Barcan for individual predicates. Every closed sentence of the signature is settled. Intensional Choice holds and Rigid Power fails as well.

The point is to cover an arbitrary list of exit *propositions* by the values of one locally constant function at the single-bit changes of a point. Symmetry makes the list eventually constant. In contrast the exits can name their own individual labels in a completely symmetric way.

## Paths and supports

Use levels numbered from zero, all with the identical tail by shifting indices. Take disjoint copies I_k of a countably infinite set for k ≥ −1. The individuals at level k are I_{k−1} and one extra point *. Every nonidentity step sends every individual to *. Use * and top as constant values. The letters at level k go to k+1 and are
\[
 A_r\quad(r\in 2^{I_{k+1}}),\qquad B_i\quad(i\in I_k).
\]
In chronological order impose the sole equation
\[
 A_r B_i=C_{r\mathbin{\triangle}\{i\}},
\]
where C has length two and the subscript denotes toggling bit i. Normal forms consist of A, B, C with no AB. Indeed the replacements do not overlap, and create no new AB. Compose by concatenating and normalizing.

At each index j use a permutation g_j of I_j and a bit vector v_j on I_j. These are independent affine groups, with the full product over indices. The action at j permutes individuals of I_j, sends B_i at j to B_{g_j i}, and sends parameters of A and C starting at j−1 by r ↦ g_j r △ v_j. Thus it respects the equation. At level k use only the tail indices j ≥ k−1, omitting the irrelevant translation at k−1. A pin at this level consists of **a finite set P_j at each such index**, with no bound on their sizes. Its subgroup fixes P_j pointwise and has zero translation there.

Induct on types. A relation is an extension table on normal paths starting at its level, with all local tuples as arguments. Act on paths and endpoint tuples simultaneously by the preceding groups. Admit every table fixed by some pin. Transport h_w is restriction by prefixing w. Relabelling satisfies
\[
 g(h_w X)=h_{gw}(gX),
\]
using on the left only the tail acting at the endpoint.

Here is the useful support check. For w ending at level d, every endpoint motion fixing the tail of a given pin P can be extended to a motion fixing P and w after one possible enlargement. If w ends in B_i, add i to P_{d−1}. The preceding letter cannot be A, so g_{d−1} has no other constraint from w. If w ends in C, the permutation of I_{d−1} can be compensated on its bit parameter r by taking v_{d−1}=r △ g_{d−1}r. This vanishes on the pin, and the translation is unused at the endpoint. For final A use the same compensation at d. All unused earlier motions can be identities. Thus every residual is admitted.

Any supported current extension is available by using the empty path alone, including every singleton. For terms evaluate at each arrow on the transported parameters, using all local arguments at binders. The resulting table has the joint parameter pin by equivariance, since the group bijects whole domains and commutes with the action in the displayed sense. This applies to sections too. Composition gives substitution and conversion. Whole identity is detected by evaluation at all paths and tuples, giving Logical Equivalence and C. Boxes test all paths. Reading tails by renumbering identifies the construction with a single object. This gives the signature assertion, in particular Converse Witnessed Possibility. The ordinary finite iterates are an admitted inductive field, invariant under relabelling. Both base types are infinite (at t use indicators of path lengths).

## Two very different lifting tests

A scalar acts on paths with no dependence on permutations of incoming individuals. For a given scalar Z at level 1 its **entire** residuals h_{B_i}Z coincide for all i outside a finite set E. A permutation interchanging two such i fixes the pin and acts trivially on every scalar at level 2.

Through B_i every scalar lifts by putting it below that one initial letter, with zeros elsewhere. For A_r, give the lift's C_t subtree the value f(t), where f is a function into the level 2 scalars satisfying
\[
 f(r\mathbin{\triangle}\{i\})=h_{B_i} Z.
\]
Use only the bits of E. At a single discrepancy from r on E give the corresponding exceptional value, elsewhere the common value. Below each A_s put Z on the suffixes **not** starting in B. Leave the other normal paths empty. This table is admitted using the pin of Z, E and the finitely many pins for the range of f. Its A_r residual is exactly Z. Thus all scalar transports are onto, which proves necessary BF at t.

At level 1 let Y hold of the individual i on B_i and have empty extension elsewhere. This table is invariant, since at the destination the same permutation acts on individuals and B labels. No individual predicate at level 0 can yield Y through A_r. At C_t its current extension depends on finitely many bits of t by pure translations outside the pin, so along t = r △ {i} that extension is constant off a finite set. A tester full except for omitting Y at every one-letter A row is admitted, since Y is invariant. Each original predicate necessarily passes, yet the universal assertion fails on those rows. This refutes relational Barcan.

## Structural principles

**Rigid copies and joins.** Take all the direct images of a supported current field along paths. The whole table has the field's pin by equivariance. The images compose exactly, giving persistence and weak inextensibility at every path. Conversely every weakly rigid table equals this copy of its current extension, by testing against the copy. Similarly the pointwise union over any supported family of relations is supported by the family pin and is a join.

**Self-Atomicity.** Given an occupied row at w with tuple x, retain just this tuple at paths of the same normal shape, fixing all B labels and fixing sufficiently many bits of every A or C parameter. In fact the original pin bits suffice. Translating the other bits does not act on the endpoint tuples. Pin also the tuple and the indicated B labels. This gives an admitted nonzero subtable. All its occupied rows have one length, so at each occupation the residual lives just at the current row with a single tuple. Such a residual is an atom.

**Intensional Choice.** Fix a pin P for a necessarily occupied table. At each fixed length there are only finitely many path orbits under its stabilizer. A bit parameter need record only its pinned bits and a B label only whether and where it lies in the pin. The blocks used by these letters are separate because AB is excluded. Take a witness on each orbit representative. For each j, only paths ending at d ≤ j+1 need witness pins at j. Thus there is a finite bound on the number of extra points required there. Enlarge P at each j by this many points plus one spare.

On each orbit for the enlarged pin use a translate of the original witness for the path in question. Its extra support can be placed inside the enlarged pin by further permutations over P. Indeed at the endpoint the support check allows any such permutations, apart from fixing at most the final B label, for which the spare suffices. Compensating translations affect no endpoint objects. Thus the chosen witness is fixed by the path stabilizer over the enlarged pin. Translate that singleton around its orbit. This gives an admitted singleton choice on every row.

**Rigid Power.** At level 0 let Xᵢᵇ have the sole nonempty extensions {i} at paths C_t with t(i) = b, for i in I₁ and b a bit. The family of all these Xᵢᵇ is invariant. Take its exact rigid copy. At A₀ (zero vector), the two images at each i are the individual predicates with value {i} respectively on every B_j except B_i, and just on B_i. All are distinct. Take the rigid part consisting at this point of the former images, by exact direct images on all continuations. It cannot come from an original rigid part. Such a part would have to select exactly Xᵢ⁰ for every i. No finite pin at index 1 allows this, since flipping one unpinned bit interchanges the two entries. Were the field of rigid parts rigid, its A₀ extension would be the exact image of its current extension. This proves the failure.
