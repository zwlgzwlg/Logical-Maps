# Finite exits with arithmetic or higher-order disagreement

Two successive sites use different local set universes. Model I changes arithmetic. Model II keeps the same numbers and reals but changes the continuum hypothesis. A third choice fixes arithmetic while changing both analysis and CH. All three have necessary Strong Atomicity.

## Local set universes

Write Z for Zermelo set theory with Choice, including full Separation, and T for Z plus failure of CH. For Models I and II we use transitive set models M and A of Z such that M belongs to A, they have the same reals, M satisfies failure of CH, and A satisfies CH.

Here is the ordinary ZFC justification. Force first with the addition of ω₂ Cohen reals. In the intermediate universe take M to be V at ω+ω. Then force with countable partial functions from ω₁ to the intermediate reals, ordered by extension. This forcing is countably closed, adds no reals, preserves ω₁ and supplies a surjection onto the reals. In the final universe take A to be V at ω·3. The two ranks satisfy Z, contain all the respective low-rank objects needed for their CH calculations, and have the required relationship.

To obtain actual set models in ZFC, apply this forcing argument to the single sentence asserting existence of the indicated transitive sets, using set satisfaction for Z. Reflect a sufficiently large finite fragment supporting the forcing proof and the forcing theorem for this sentence, take a countable elementary submodel and transitively collapse, then take generics over the collapse. The resulting transitive extension satisfies the sentence. Satisfaction of the indicated standard axioms in its transitive sets, equality of their reals, and their respective CH calculations are absolute. This requires no transitive model of full ZFC.

For Model II use B=M. For Model I use instead a countable presentation B in A of a model of T disagreeing arithmetically with A. Indeed T is recursively axiomatized, interprets arithmetic and is consistent by M. Its Gödel sentence G is true in the standard numbers and T does not prove G. Thus T+¬G is consistent. A is transitive with standard arithmetic, so this syntactic consistency holds there too. The countable Henkin construction gives the presentation in A (the construction on numerical formula codes needs only arithmetical comprehension and the elementary set operations of Z). B in this case need not be well founded. All references below to its internal sets and functions use its presentation, not external powersets.

## Frame and domains

Use a root P with local universe A, a successor Q with local universe B, and a separate terminal $E_b$ for each b in B's naturals. Q accesses every $E_b$. Include identities and composites. Individuals are singletons throughout. Each terminal has the identical full extensional hierarchy E on a singleton, finite at each fixed type.

Write D^P and D^Q for the domains. For a relational type σ with argument types τ₁,…,τₖ, including the empty list for propositions, put

$D^Q_\sigma=\mathcal P^B(\prod_i D^Q_{\tau_i})\times(E_\sigma^{\omega^B})^B$,

$D^P_\sigma=\mathcal P^A(\prod_i D^P_{\tau_i})\times D^Q_\sigma$.

The first construction is internal to B. In the second use the presented Q-domain as a set in A. These are legitimate sets by finite type induction; A has the entire presentation of B. For the possibly nonstandard B, the fixed finite E factors have their canonical external identifications.

Application reads the first component at each main site. Transport P→Q takes the second component; Q→$E_b$ takes tag b. Transport individuals uniquely. Thus equality of pairs is literal identity: equality of readings on every tuple at every accessible site recovers every component, by internal extensionality. Current coextension alone does not do so.

## C verification

At Q the truth tests of each fixed formula are internal to B. Quantifiers use its displayed domains and the modal clause tests the current assignment and all numerical terminal projections. At P the tests are internal to A: the additional tests at Q and its exits use the presented structure, with quantifiers over its presented sets. These assertions follow by formula induction, using the ordinary terminal tests. In particular no external subset of a Q-domain is introduced by evaluating a formula at Q.

For abstraction at Q take the internal current extension by Separation and the sequence of classical terminal abstractions on the projected parameters. Its graph is obtained by Separation on the numerical indices times the finite terminal domain. At P take the internal current extension and the Q-abstraction on the projected parameters. Consequently abstraction commutes with every transport, including composites, and its application clause holds on all fresh arguments at each destination. Whole-profile identity gives uniqueness, sections, substitution and elimination of nested abstractions. Logical Equivalence uses agreement at all the displayed sites. Interpret signature constants coherently, using bottom and top where appropriate. This verifies the C construction at arbitrary finite types.

## Strong Atomicity

Inclusion and disjointness are coordinatewise, by whole identity and the abstraction clauses. At Q a nonbottom entity either has an occupied current extension or an occupied terminal coordinate. In the former case keep one tuple there and empty all tags. In the latter keep one terminal tuple at one index and empty everything else. These choices are internal to B. Each resulting entity decides every Q-entity, and its projection to any terminal is bottom or a singleton.

At P likewise isolate one current tuple with bottom forecast if the current extension is occupied. Otherwise take empty current extension and one of the Q-witnesses just constructed below the forecast. The latter decides every P-entity because its sole potentially nonempty component decides every Q-entity. Its transports are that Q-witness and its terminal projections. Terminals themselves have ordinary singleton witnesses. Thus every transported witness is bottom or decides every entity at its destination, proving necessary Strong Atomicity, including for relations whose arguments themselves have nontrivial forecasts. No singleton of a mere current coextension class is used.

## Guards and numerical presentations

At each terminal every fixed sort is finite. The finite-terminal calculation of [recurrent priorities with finite exits](priority-exits.html) applies: at size d the numeral d+1 has no possible instance. Every main site reaches a terminal, so the boxed guard of Arithmetic Necessitism fails at every type.

At Q label b by the proposition currently false with exactly terminal bit b true. At P label n by the currently false proposition forecasting the Q-label of the B-numeral for n. The latter list is a set in A, using the presentation and finite numeral iteration. Both lists are injective by whole identity. Every internal numerical graph on the respective labels is admitted by the unrestricted current component, and every admitted restriction is internal by Separation. Hence induction holds for admitted predicates. These are precisely the local Peano-presentation and graph hypotheses of [the local Frege comparison](recurrent-worlds-with-disagreeing-arithmetic.html#comparing-the-peano-presentation-with-frege-arithmetic). It gives the local arithmetic guards and the respective internal arithmetic at counting type t. Model I therefore refutes Necessity of Arithmetic on G.

## Analysis

At tt represent subsets of the numerical labels by their characteristic predicates, empty elsewhere and with bottom remaining component. Use even singletons to represent numbers and sets containing 1 with even-position bits to represent reals. At either main site these are internal codes with whole equality. All internal finite-arity relations on the codes are admitted, and conversely admitted restrictions are internal. Thus they give real structures with the local internal interpretation of analysis, including injections and bijections. In Models I and II, CH holds at P and fails at Q. In Model I the analytical translation of G also disagrees.

Finally consider *any* type and *any* real structure at either main site of Model II. Its domains, operations and membership are internal to the corresponding transitive universe. Every internal subset of its numerical field is available as a current predicate, so induction gives the internal isomorphism with ω by ordinary recursion. The real-structure clauses and unrestricted internal current extensions then identify its reals with exactly the internal powerset of ω. Thus its first-order analytical truth is that of the two-sorted structure of the local naturals and reals. M and A have identical such structures. Terminals have no real structures. This proves every instance of Necessity of Analysis at P, while the exhibited CH disagreement refutes both remaining conclusions.

## Standard arithmetic with changing analysis

Use the same sites and tags with a new pair of transitive universes. Start in $L$ with $B=V_{\omega+\omega}^L$. Add $\aleph_2$ Cohen reals and take $A=V_{\omega\cdot3}$ there. The old $B$ belongs to $A$. Each rank contains its own universe's reals and the full sets and relations on them. The finite reflection and collapse argument above applies with the additional requirement that the two number-and-real structures disagree on [the constructibility test](ground-with-terminal-cohen-extensions.html#analysis-and-the-return-edges). This is a statement of satisfaction in the two structures. In the old one every real is constructible. In the new one a Cohen real is not. CH now holds at Q and fails at P. At $tt$ the same tag codes realize both disagreements. No equality of the two sets of reals entered the construction, the strong atom test or the finite-exit argument.

At **any** counting type the Frege numbers at either main point are exactly the standard iterates of zero under successor. The orbit belongs to the local transitive universe by Separation on the numeral domain, testing for a finite iteration graph. It is an available inductive extension, and every inductive extension contains each iterate. Where the arithmetic guard holds, [its local form](../index.html#background/arithmetic) rules out repetition. The usual sum and product graphs on this orbit are available by the same finite histories, so the least closure definitions give precisely standard arithmetic. No terminal satisfies the guard. Thus Necessity of Arithmetic holds for every counting type, independently of which main sites meet its guard.

The additional argument is due to GPT-6.3 Astra (OpenAI) in New R-to-T, prompted by Daniel Kodsi, 25 December 2026.
