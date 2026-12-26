# Permutation loops with Vicinity and no Transversal

All permutation loops are invertible. Only the class-preserving permutations act as symmetries of current extensions. This distinction gives Vicinity while preventing a uniform choice of spellings for coextension classes.

Work in ZFC. Both variants are evaluated at the ordinary point r.

## Common core

Fix an infinite cardinal κ. Partition A into κ⁺ classes of size κ⁺, with equivalence relation E. Put M = Sym(A) and G = Aut(A,E), allowing classes to be exchanged. Use one ordinary point r. Its loop monoid is M × W, where W is a free word monoid in Model A and trivial in Model B. Composition is componentwise, with later arrows on the left. Individuals are fixed by loops.

Use [ordinary rows](class-symmetries.html#ordinary-rows)
with pins of size at most κ, word index and all permutations. In B
adjoin the terminal data below, unchanged by loops. Thus the common
pin and term arguments apply at every type, with terminal differences
detected at the corresponding exits.

The scalar true exactly on empty-word loops, false at any exits, witnesses Vicinity: every such loop is invertible, so every current truth is possible there by the inverse. This calculation holds at the ordinary point independently of the valuation.

## Failure of Transversal

The [fresh class argument](class-symmetries.html#failure-of-transversal)
applies. Its two pins can be separated inside each class of size κ⁺
and the separating map is already a permutation. All tests have empty
exit data and use no word coordinate.

## Word coordinates (A)

Take singleton individuals, no exits and countable pins. Apply
[simultaneous signature witnessing](pinned-permutation-root.html)
with one generator per request for distinct names. For larger class
sizes the same countable union of pins is still countable, and
permutations still extend the partial prescriptions used in the fresh
class argument. At the unique site Vicinity holds necessarily.

## Stone exits (B)

Take W trivial and the same countably infinite individual set I everywhere. Add an absorbing exit for every point of a Stone space K, each to a separate full extensional hierarchy F over I with only its identity arrow. Exits act identically on individuals. At each relational type the independent exit coordinate is a locally constant map K → $F_\tau$ with discrete codomain. The terminal abstraction check still works with infinite F: a finite list of parameter sections is simultaneously constant on a neighborhood of each point, and the entire terminal structure is the same there. Thus the resulting abstract section is locally constant. Take arbitrary admissible names, for example constant individual names and bottom relational names.

Every point sees an extensional terminal, proving necessary McKinsey. Terminals also satisfy Vicinity. Infinity holds at every point: the current predicate of cardinality properties accepting only externally finite individual extensions is an admitted induction test at r by the actual-extension fact with empty pin, and at terminals by fullness. Zero passes it and adjoining one individual preserves it, so finite cardinalities cannot accept the universal extension. Equivalently the same test can be given at every row, since individual transport is identity.

For clarity we verify the size argument for Mathematical Possibilism with these changes. At ρ = (eet)(et)t take Z consisting of a single extensional truth table on order and field extensions over I at all loops and one constant terminal value. These entities are fixed by every loop. Before choosing κ or K their number is bounded by

$$
B=2^{|\mathcal P(I^2)\times\mathcal P(I)|}\,|F_\rho|.
$$

Z is an admitted current test by empty-pin invariance. The ordinal-constructor argument of the Stone terminal construction applies: all subsets and relations on individuals are available at every point, so zero and restricted-initial-segment successor preserve uniform extensional tables and constant terminal values. For a rigid family with current members U ⊆ Z, test with constant loop extension U and full exits. Persistence and inextensibility give exactly U at all loops. Testing instead with full loops and the constant set of terminal values of U gives exactly that set at each terminal. Both tests are admitted. The rigid limit consequently again has a uniform extensional table and constant terminal value. This proves the ordinal bound by the three native constructors, without relying on finiteness of terminal types.

Choose an infinite strong limit μ > B and κ ≥ μ. Let K be the Stone space of the Boolean product of representatives of all nontrivial complete Boolean algebras of size below μ. Every set of at most κ current entities has a common pin fixing its members pointwise, so all subsets and graphs on such sets are admitted by the actual-extension fact. A carrier of size at least μ therefore contains an admitted Y of size μ strictly exceeding the ordinal benchmark. Any internally strictly smaller subextension A of Y has external size below μ, since otherwise its bijection with Y is admitted. Code all subsets of A inside Y with $2^{|A|}<\mu$ codes and the admitted membership graph. This witnesses PowerClosed, including codes for nonrigid subcollections by their current extensions. Thus every revised-small CBA has size below μ and, since all its subsets are admitted, is externally complete.

Finally the scalars with empty loop part are precisely the clopens of K in their terminal coordinate. Below the unit clopen of the corresponding product factor, with empty loop part, the entire entailment interval is the desired algebra. Its isomorphism graph is admitted by the common-pin fact. Bottom handles the trivial algebra. This proves Mathematical Possibilism at all admitted carrier types. The common obstruction still applies with these exits, completing the countermodels.
