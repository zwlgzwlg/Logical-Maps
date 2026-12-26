# Permutation loops with Vicinity and no Transversal

All permutation loops are invertible. Only the class-preserving permutations act as symmetries of current extensions. This distinction gives Vicinity while preventing a uniform choice of spellings for coextension classes.

Work in ZFC. Both variants are evaluated at the ordinary point r.

## Common core

Fix an infinite cardinal κ. Partition A into κ⁺ classes of size κ⁺, with equivalence relation E. Put M = Sym(A) and G = Aut(A,E), allowing classes to be exchanged. Use one ordinary point r. Its loop monoid is M × W, where W is a free word monoid in Model A and trivial in Model B. Composition is componentwise, with later arrows on the left. Individuals are fixed by loops.

Use the pinned action semantics of [Stone terminals over bounded partial injections](stone-terminals-over-bounded-partial-injections.html), with the following precise replacements. Recursively at each relational type take all tables on loops with extensions on the already constructed local tuple domains, satisfying

$R(gf,w)=g[R(f,w)]$ for $g\in G$,

and depending on (f,w) only through (f restricted to P,w), for some P of size at most κ. Here g acts on arguments by transport along (g,1). In Model B include the independent terminal coordinates specified below. Loop transport precomposes the arrow index on the right and preserves those coordinates.

These are legitimate C domains: transport along (h,v) changes a pin P to h[P], since agreement there persists upon right multiplication by h. The transport equations follow from associativity. Elements of G act by bijections preserving application by the displayed equivariance, and preserve the interpretation of logical operations, including quantification over entire local domains. Thus an abstract with parameters has an equivariant loop table: evaluation after left multiplication by g transports its parameters and arguments by g. Its table is pinned by the union of the parameter pins, since agreement on those pins gives identical transported parameters, including their whole residual profiles. This argument applies recursively at every type, not only to scalar formulas. Differences of tables are observable at an arrow and tuple. In Model B differences of terminal coordinates are observable at a terminal. These are the abstraction and identity checks for the action semantics. Nonlogical names are interpreted by elements, transported along arrows.

The scalar true exactly on empty-word loops, false at any exits, witnesses Vicinity: every such loop is invertible, so every current truth is possible there by the inverse. This calculation holds at the ordinary point independently of the valuation.

## Failure of Transversal

Fix b in A. For a distinct from b let $p_a$ be the scalar testing E(f(a),f(b)), independently of the word, with bottom terminal coordinates. These are pairwise distinct, by arbitrary permutations of A. For g in G fixing b, g $p_a$ = $p_{ga}$.

We use the following actual-extension fact. Any tuple set U invariant under the pointwise G-stabilizer of N, |N| ≤ κ, is represented: at (f,w) give it extension g[U] if f agrees on N with some g in G, and empty extension otherwise, with bottom exits. Two matching permutations give the same extension. This table satisfies both admissibility conditions.

For each class C not containing b the set $U_C$ = {$p_a$ : a in C} therefore occurs as a current extension, using N consisting of b and one member of C. Suppose a transversal has pin P, enlarged to contain b. Choose C disjoint from P. Its unique selected representative Y of $U_C$ must be fixed literally by every element of G fixing P pointwise and C setwise, by equivariance and uniqueness. Take a pin S of Y containing P. By moving points within their classes, obtain a second pin S' of the same Y with S ∩ S' = P.

Choose another class D disjoint from P and different from C. There is f in M fixing S pointwise and sending S' minus P outside C ∪ D: prescribe the indicated injection and extend it to a permutation, using the cardinal margins. Let g exchange C and D and fix everything else. Then f and gf agree on S', but the extension of Y at (f,1) is $U_C$ by its S-pin, and at (gf,1) it is $U_D$ by equivariance. Contradiction. In particular the argument does not identify coextension with profile identity. The decisive change from partial injections is that the separating arrow f is now invertible, without being required to preserve classes.

## Word coordinates (A)

Take singleton individuals, no exits, and countable pins. Use one free generator for every instance of Witnessed Possibility (the alphabet may have arbitrary set cardinality). Construct the pure domains before assigning names. For each pure formula and ordered list of variable types whose existential closure is true, choose one witnessing tuple. Only countably many choices are needed up to renaming variables in the pure finite syntax. Their entries have a common countable pin.

For an instance with generator d and true antecedent, prescribe that its distinct constants transport along (id,d) to the corresponding chosen entries. Indeed, for each relational constant c, on words wd assign its table at (f,wd) the extension at (f,w) of the entry prescribed for c by d. Use bottom where no prescription is made. The last letter is unique. The tables are equivariant and have the common countable pin. Individual prescriptions are automatic. Hence the transported constants are the entire desired entities, not just coextensive surrogates. Pure evaluation at that loop gives the required consequent for each instance. There is only one point, so Vicinity holds necessarily.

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
