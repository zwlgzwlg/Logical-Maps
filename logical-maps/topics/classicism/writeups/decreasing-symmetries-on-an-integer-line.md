# A line of decreasing symmetries without Rigid Power

## Sites and individuals

Use sites indexed by the integers. Write A for the group of binary sequences indexed by the natural numbers, with coordinatewise addition modulo two. From i to j there is an arrow labelled a for every a in A if i ≤ j, and no arrows otherwise. Compose by addition. The identity has label zero.

Individuals are a distinguished point and disjoint countably infinite blocks B_k for k in Z. All individual transports are identity maps. Let H be the product of the full permutation groups of the blocks, fixing the distinguished point. Let H_i be the subgroup acting trivially on every B_k with k < i. Thus H_j is contained in H_i for j ≥ i. The H actions are external symmetries, not arrows.

## All relational types

Inductively, an entity F of type σ₁…σₙt at i is a table giving at each (j,a), j ≥ i, a subset F(j,a) of the product of the argument domains at j. Include the empty argument list. Impose two conditions:

1. There is a finite set K of bit positions such that, at each fixed j, agreement on K determines the row.
2. There is a finite set S of individuals such that every permutation in H_i fixing S pointwise fixes every row as a set, acting on tuples by the inductively defined actions.

The action of H on tables is rowwise direct image. This preserves the domains since H normalizes every H_i; a support S is carried to its image. Transport along (j,a) sends F to the table with rows (l,b) ↦ F(l,a+b). This lands in the required domain by H_j ⊆ H_i and preserves composition. The current extension is the row (i,0). Interpret individual constants by the distinguished point and relational constants by top.

## Verification of C

This is the table construction of the [Cohen blocks model](cohen-blocks.html), with a different support condition and arrow system; the closure checks are as follows. Transport of a whole parameter depends, for fixed target, only on its bit pin. For abstraction, evaluate the matrix at each target on the transported parameters and all local argument tuples. The union of the parameter bit pins therefore works for the resulting table. Every permutation in H acts bijectively on each local domain, commutes with transports, and respects current evaluation. Consequently evaluation is equivariant, including the quantifier clauses. The union of the finite individual supports of the parameters works for the abstract. For application the row is the section at the transported argument; the same two support checks apply. These arguments give term closure inductively, including abstractions with higher-type quantification.

Transport commutes with the term operations by composition of arrows. This gives substitution and the conversions. Identity compares whole entities, not current extensions. Current singleton tests are admitted: use the singleton at the current target independently of the bit label, and empty rows at later targets, with the support of its member. The current clauses give H, and H-equivalence throughout the arrows on all local tuples gives equality of the entire abstract tables. Thus the intensional identity and abstraction checks of the table semantics hold. In particular necessity tests every outgoing arrow, and entailment of relations is inclusion at every row.

## Comparability, atomlessness and No Contingency

Any two arrows out of a site are comparable by continuation: order their targets and use the difference of their labels. Two witnesses against the two disjuncts of .3 would therefore contradict the necessity asserted at the earlier witness. The same comparison gives .2, since two arrows have a common continuation.

For any nonzero proposition choose an occupied row and a bit position outside its finite pin. Intersect it with the test that this bit is one. The test is admitted, and varying that bit at the occupied target shows that both parts are nonzero. This proves Atomlessness.

Translation of the integer indices by one, accompanied by a bijection B_k → B_{k+1} on each block, is an isomorphism of the entire system. Indeed it conjugates H_i to H_{i+1}, translates individual supports, and leaves bit pins and arrow labels unchanged. The induced bijections on all types follow by the table recursion. They preserve the interpretation of every signature constant. Hence every closed signature sentence has the same truth value at every site. Since the constants also transport to their specified interpretations, this proves the full No Contingency schema, not merely its pure fragment.

## Failure of Rigid Power

Recall the no-extension test in rigidity: if every current F-instance necessarily satisfies a test G, then F must entail G. In the necessitated check this condition is tested at every reached site. In particular a relation whose extensions at all rows are exactly the transported current instances passes the no-extension check, and also passes persistence.

Work at 0. The universal individual property U is rigid: its rows are the same individual domain with identity transport. Put P = λX.(Rigid(X) ∧ X ≤ U), with X of type et.

Here is an admitted test E of type (et)t at 0. Its row at (j,a) contains precisely the local Y of type et for which, from some integer m ≥ j onward, at every target l ≥ m and every label b, the intersection Y(l,b) ∩ B₀ is finite or cofinite in B₀. This definition is independent of a and invariant under H₀, so the table has empty pins of both kinds. Moreover its truth on a transported argument is unchanged by transport: discarding a bounded initial segment does not change eventuality, and translation permutes all bit labels.

Every current Y at 0 necessarily satisfies E. Indeed a finite individual support S for Y implies that each of its rows is invariant under every permutation of B₀ fixing S ∩ B₀. Each row on B₀ is consequently finite or cofinite. This argument applies simultaneously to all future rows of Y and hence to all its residuals.

At 1, however, choose an infinite coinfinite subset D of B₀. The et-table V with constant extension D at every row is admitted with empty supports, since H₁ fixes B₀ pointwise. It is rigid: all instances persist and every instance at every later row is the transport of a current instance, also at every reached site. Thus V satisfies the transported P but fails the transported E.

Consequently every current P-instance necessarily satisfies E, yet P does not entail E. This is a failure of the no-extension clause, witnessed by an actual admitted test rather than by the external observation that V has no lift. Equivalently P ∧ ¬E is possibly instantiated although no current argument can possibly instantiate it. The same test refutes relational Barcan. Rigid Power fails at 0 and, by reflexivity, so does Necessary Rigid Power.

The distinction between the two symmetry mechanisms is essential: the bit labels give comparable arrows and splitting, while the decreasing support groups release genuinely new individual subsets. The latter change is detectable with a parameterized higher-type test despite being invisible to every closed signature sentence.
