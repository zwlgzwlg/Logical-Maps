# Two and four dense colours

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026.

All increasing embeddings are moves, but only the colour-preserving
automorphisms act as symmetries on the target rows. Finite partial inverses
therefore preserve distinctness, while the number of colours is detectable
by a pure sentence.

## The arrows and the admitted tables

Take two copies of $(\mathbb Q,<)$ with all increasing embeddings between every ordered pair of objects. Partition $A$ into two dense colours and $B$ into four dense colours. Let $G_C$ consist of the order automorphisms preserving each colour at $C$. The colours are part of the domain construction, not additional nonlogical symbols.

Use the relational action semantics of *Classicism*, §§3.4–3.5. Write $uk$ for composition, applying $k$ first. An intension $r$ of type $\bar\sigma t$ at $C$ assigns to every arrow $k:C\to D$ a subset $r(k)$ of the argument product at $D$. Transport is $(k\cdot r)(u)=r(uk)$. Propositions are the nullary case. Equality is identity of entities, whereas current coextension is equality of extensions at the identity. Relational order is inclusion at every arrow.

Construct the domains inductively on argument types. A support for an intension at $C$ is a set $S$ of individuals at $C$ such that arrows with common target agreeing on $S$ give equal extensions. They then give identical transports, since postcomposition preserves agreement. Transport along $k$ carries supports to their images under $k$. Individuals have singleton supports.

Admit the [[symmetry-constraint|symmetric finitely pinned intensions]]. For each target impose

$$r(gk)=g_*r(k),\qquad g\in G_{\operatorname{cod}k},$$

where the designated groups consist of automorphisms and $g_*$ acts on tuples by transport. This condition is preserved by transport.

Application slices extensions at transported arguments. Abstraction with parameters $\bar a$ assigns at $k:C\to D$ the extension of its body at $1_D$ with parameters $k\cdot\bar a$, ranging over all admitted arguments there. Both clauses commute with transport by associativity. The union of the parameter supports supports the resulting entity, since agreement on that union transports every parameter identically.

For the additional equivariance condition, satisfaction at an identity is invariant under transporting parameters by a designated automorphism. Atomic application uses equivariance, equality uses bijectivity, and quantifiers use the domain bijections induced by $g$ and $g^{-1}$. The modal case uses the permutation of outgoing arrows given by precomposition with $g$. These observations give the simultaneous term and formula induction: slicing preserves equivariance, and the invariance of the body gives equivariance of its abstraction. This verifies closure also for bodies containing higher quantifiers and modalities.

Evaluate at $1_A$. Interpret each nonlogical relational constant by the empty intension of its type and any individual constants by a fixed individual at $A$. Satisfaction at an arrow is satisfaction at its target identity with transported parameters. In particular, closed pure sentences depend only on the target.

## Necessary distinctness, atomlessness and completeness

Every arrow $k$ transports entities injectively. For two entities take the union $S$ of their finite supports. An increasing embedding back agreeing with $k^{-1}$ on $k(S)$ exists by extension of finite increasing partial bijections of rational orders. It need not preserve colours. Its composite with $k$ fixes both entities, proving necessary distinctness.

At either source $C$, propositions have two components indexed by target $D$. Each is a finite-coordinate clopen subset of $K_D^{\mathbb Q_C}$, where $K_D$ is the target colour alphabet and the coordinates of $k$ are the colours of $k(x)$. Indeed finite support reduces the test to finitely many images, and equivariance identifies tuples of the same order and colours. Coloured homogeneity follows by back-and-forth using density of every colour. Conversely such tests are admitted, and every finite colour prescription is realizable by an increasing embedding. Thus the description respects equality and order. A fresh coordinate splits any nonempty cylinder, proving necessary atomlessness.

For completeness let $X$ be an admitted property of propositions supported by finite $S$. Its current extension $\mathcal F=X(1_C)$ is invariant under $G_C$ fixing $S$ pointwise, by support and equivariance. In each target component let $b$ be the union of precisely the cylinders on $S$ meeting some member of $\mathcal F$. This admitted proposition is an upper bound.

Consider any nonempty subcylinder of a selected cylinder, prescribing coordinates on finite $T\supseteq S$. Some $p\in\mathcal F$ meets the selected cylinder; let $L$ support $p$. By coloured homogeneity choose $g\in G_C$ fixing $S$ and moving $L\setminus S$ off $T$. Then $g\cdot p\in\mathcal F$ meets the subcylinder, since its additional coordinates are disjoint from the prescriptions outside $S$. No clopen upper bound can therefore omit any part of $b$. This proves leastness. The same argument applies to the invariant family of complements; complementing its least upper bound gives the required GLB. The proof works at both objects and requires invariance only of the family under consideration, not completeness for arbitrary external families.

## Failure of Converse Witnessed Possibility

Let $E$ be the pure sentence asserting that individuals admit a strict linear order and a partition into four classes each meeting every open interval between distinct ordered endpoints. At $B$ the ordinary order and four colours witness $E$: take their extensions at every arrow targeting $B$ and empty extensions elsewhere.

At $A$ any putative witnesses are invariant under the two-colour automorphisms fixing a common finite support. In an ordinary interval cell of its complement, each ambient colour is monochromatic for the proposed partition. Choose two same-colour endpoints in that cell. Every outside point has the same proposed-order comparison with both, since an automorphism fixing that point and the support maps one endpoint to the other. Their proposed-order interval therefore lies inside the cell, where at most two partition classes occur. This contradicts $E$.

Thus $\Diamond E$ but not $E$ at $A$, refuting Converse Witnessed Possibility. Equivalently one may use the instance $P(x)=E\land x=x$ with a matching constant.
