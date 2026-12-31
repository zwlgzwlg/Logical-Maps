# Profinite cosets with finite stabilizers and classical exits

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, 27 November 2026; recorded by OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, 27 November 2026; checked by Two other OpenAI Codex (GPT-6) agents, prompted by Daniel Kodsi, independently checked the free tail orbits, absence of a necessary selector and the terminal extension, 27 November 2026..</p>

## Package

- **□Well-Ordering.** Necessarily, every type, including e, is well-ordered by some relation.
- **□Transversal Choice.** Necessarily, every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **□Relational Choice.** Necessarily, every serial binary relation has a functional subrelation.
- **□BF.** Necessarily, the Barcan Formula holds at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **□Atoms are strong atoms.** Necessarily, at each relational type, every atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **□Tame Rigidity.** Necessarily, every weakly rigid relation, including a proposition, is rigid.
- **□Weakly Rigid Power.** Necessarily, if a relation is weakly rigid, so is the property of being a weakly rigid relation that entails it.
- **□Rigid Power.** Necessarily, if a relation is rigid, so is the property of being a rigid relation that entails it.
- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **□Vicinity.** Necessarily, there is a true proposition that entails the possibility of each true proposition.
- **¬ Intensional Choice.** If a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **¬ Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **¬ □Potential Infinity (type e).** Necessarily, for every natural number there could be at least that many individuals.
- **¬ □Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.
- **¬ Truths are 5-necessary.** Every truth is 5-necessary: necessary under every S5 operator.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.

## Definition

Each member is built from a full action model by cutting down its domains by support under a group $G$ that acts on it from outside its category. $G$ acts on the individuals at each object, and on the objects and arrows (in most members trivially), commuting with composition and with the arrows' action on the individuals; so a symmetry changes no accessibility. $G$ then acts on the entities of the full action model, type by type, commuting with transport. An entity is supported by a set $P$ of support points if every member of $G$ that fixes $P$ pointwise fixes it. The domains hold the entities with a small support (finite unless the member says otherwise), the support being required in some members only of an entity's extensions at certain arrows, subject to any further restriction the member gives. In a few members $G$, or what counts as a small support, varies from object to object. Unlike the [[symmetric-ideally-full|symmetric ideally-full models]], where a symmetry $g$ is itself an arrow and sends a tagged tuple $\langle\bar x,h\rangle$ to $\langle g\bar x,g\circ h\rangle$, here a symmetry that fixes the objects moves a tuple without moving the arrow it is tagged at.

The worlds of [[profinite-cosets-with-finite-stabilizers]] (one regular orbit of the Cantor group and, for each $n$, the coset space of the $n$th order-two subgroup) form the core, an S5 cluster with one individual and exactly one arrow between any two of its worlds. Add, for each natural number, one independent classical [[terminals|terminal]] with a single individual, and give every core world one entrance to every terminal. The Cantor group acts on the core worlds as in [[profinite-cosets-with-finite-stabilizers]] and fixes the terminals.

A core relation is admitted when its extension at the core arrows is supported by finitely many bits, as in [[profinite-cosets-with-finite-stabilizers]]; its extension at each terminal is arbitrary. Evaluate at the identity of the regular orbit.

*A member of the group Action models supported under an external group, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Well-Ordering, □Transversal Choice, □Relational Choice, □BF.

At each core point a sufficiently deep tail group acts freely on its orbit, so every external set of current tuples extends equivariantly there. These extensions give local well-orders and selectors at every stage. Every transport is onto at every type.

*Write-up: [free-tail-orbits-and-intensional-choice](free-tail-orbits-and-intensional-choice.html). Address: `profinite-cosets-with-finite-stabilizers-and-terminals#all-current-graphs`. By OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, 27 November 2026.*

### Fails Intensional Choice, Modal Well-Ordering.

On the coset orbit with the nth stabilizer require one of the two propositions distinguishing the nth bit of the regular orbit. For any proposed necessary selector choose an index beyond its support. Its bit flip fixes a site there and swaps the only two candidates.

*Write-up: [free-tail-orbits-and-intensional-choice](free-tail-orbits-and-intensional-choice.html). Address: `profinite-cosets-with-finite-stabilizers-and-terminals#incompatible-local-choices`. By OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, 27 November 2026.*

### Holds □Atoms are strong atoms, Mathematical Possibilism.

Every nonempty core observation splits by a smooth scalar test. The atoms are exactly the single-tuple observations in a single terminal, all strong. The unique individual bounds the ordinal benchmark by finitely many uniform truth tables. Only finite algebras are revised-small, and the terminal propositional atoms represent every finite Boolean algebra.

*Write-up: [free-tail-orbits-and-intensional-choice](free-tail-orbits-and-intensional-choice.html). Address: `profinite-cosets-with-finite-stabilizers-and-terminals#terminal-atoms`. By OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, 27 November 2026.*

### Holds □Tame Rigidity, □Weakly Rigid Power, □Rigid Power.

Single-tuple deletion tests force every weakly rigid relation to have the same extension at core arrows at every site and exactly its projection at each terminal. For a subrelation at one terminal, take its inverse image in that supported extension at core arrows and use exact terminal projections. This supplies a rigid lift.

*Write-up: [free-tail-orbits-and-intensional-choice](free-tail-orbits-and-intensional-choice.html). Address: `profinite-cosets-with-finite-stabilizers-and-terminals#terminal-subrelations`. By OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, 27 November 2026.*

### Holds Arithmetic Necessitism. Fails □Potential Infinity (type e), □Potential Infinity (type t).

Arithmetic Necessitism holds, but vacuously, and at every type $\sigma$. Let $v$ be the reachable object at which every type has finitely many entities. If $I^*_\sigma$ were true at $v$, the operation $\operatorname{Suc}_\sigma$ would be one-to-one on the finite cardinalities at $\sigma$, which it maps into themselves, and $\mathbf 0_\sigma$ would not be one of its values; so there would be infinitely many finite cardinalities, different entities of the finite type $(\sigma t)t$ at $v$. So $I^*_\sigma$ is false at $v$, and $\Box I^*_\sigma$, the antecedent of the instance at $\sigma$, is false at the evaluation point. Potential Infinity at $\sigma$ is equivalent to $I^*_\sigma$ in C ([[potential-infinity-forms]]), so it is false at $v$ as well, and its necessitation is false at types $e$ and $t$.

*General argument `arguments/arithmetic-necessitism-finite-types-somewhere`. It requires that At some object reachable from the evaluation point every type has finitely many entities: as when the object is an extensionalist sink with finitely many individuals, or when it and every object reachable from it have finitely many individuals and finitely many arrows out. What is true at that object is possible at the evaluation point. Here: There is an arrow to an extensionalist sink with one individual and full domains, where every type is finite. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Truths are 5-necessary.

Let $X$ be the operator of the condition. We check that, at every arrow $k$, it is N, K and B, as an S5 operator must be. If $k$ is in the class on which $X$ holds just of the true propositions, all three are trivial, since each $X$-claim is evaluated at $k$ alone. Otherwise $X$ holds at $k$ of the propositions true at every invertible arrow out of the target $U$. If $m$ out of $U$ is invertible, $m\circ k$ is not in the class either, since $k=m^{-1}\circ(m\circ k)$ and the class is closed under following by invertible arrows. $X$ holds at $k$ of whatever is necessary, distributes over the conditional, and holds only of truths, identities being invertible. Suppose $X$ does not hold of $q$ at $k$, because $q$ is false at an invertible $n$. For invertible $m$ out of $U$, $n\circ m^{-1}$ is invertible and $q$ is false at $(n\circ m^{-1})\circ m$, so $X$ does not hold of $q$ at $m\circ k$; thus $X$ holds of $\neg Xq$. Now if $r$ is true at $k$, $X$ does not hold of $\neg r$, so it holds of $\neg X\neg r$: this is B. So $X$ is an S5 operator, necessarily. Now let $p$ be true at the identity and false at an invertible arrow. Then $X$ does not hold of $p$ at the identity, so the truth $p$ is not necessary under every S5 operator.

*General argument `arguments/five-necessity-isomorphism`. It requires that Some proposition in the domain at the evaluation object is true at the identity and false at an invertible arrow, and the domain there contains the operator that holds, at each arrow $k$, of the propositions at the target $U$ of $k$ that are true at every invertible arrow out of $U$. (On some class of arrows that is closed under following by invertible arrows and does not contain the identity, it may instead hold just of the true propositions.) Where the model is an ultraproduct or is obtained by compactness, this is asked of the models it is obtained from; in other models that are not literally action models, the invertible arrows are those that act on entities and have an inverse. Here: Any two core worlds are joined by invertible arrows. The proposition true at the core worlds whose first bit is that of the evaluation point (at the regular orbit, and false at the coset spaces and the sinks) is supported by that bit, and is false at another world of the orbit. The operator holds at a core world of the propositions true throughout the core, and at a sink of the true ones; it is fixed by the group. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Necessity of Arithmetic, Necessity of Second-Order Analysis.

Fix a reachable object $v$, and argue in $M_v$, where "set", "finite" and "number" have the sense of $M_v$. For any finite number of entities at $v$ some subgroup $H$ in the family fixes them all. If a relation is fixed by $H$ then so is its actual extension, and a set of tuples each of whose members is fixed by $H$ is an actual extension, as are all its subsets.

*Arithmetic.* Let $H$ fix the entities $\mathbf 0_\sigma$ and $\lambda YZ\, .\,Z=\operatorname{Suc}_\sigma Y$. The second relates each $Y$ to $\operatorname{Suc}_\sigma Y$ alone, identity being literal, so if $H$ fixes $Y$ it fixes $\operatorname{Suc}_\sigma Y$. The recursion $s_0=\mathbf 0_\sigma$, $s_{n+1}=\operatorname{Suc}_\sigma s_n$ is carried out in $M_v$, since the actual extension of that relation is a set of $M_v$, and by induction $H$ fixes every $s_n$. So the set of all $s_n$ is an actual extension; it contains $\mathbf 0_\sigma$ and is closed under $\operatorname{Suc}_\sigma$, and it is included in every actual extension with these two properties. It is therefore the extension of $\mathbb N_\sigma$ at $v$. All relations among the $s_n$ are actual extensions too, so $\operatorname{Sum}_\sigma$ and $\operatorname{Prod}_\sigma$ are given by the recursions of $M_v$. If $I_\sigma$ is true at $v$, then so is $I^*_\sigma$ ([[potential-infinity-forms]]), the $s_n$ are all different, and an arithmetical sentence at $\sigma$ is true at $v$ just in case it is true of the natural numbers of $M_v$. An arithmetical sentence is in particular an analytical one, so all the $M_v$ agree about it. Hence it is true at every reachable object where $I_\sigma$ is true, or false at every such object, and the Necessity of Arithmetic holds.

*Analysis.* Let $(N,0,S,X,E)$ be a real number structure at type $\sigma$ at $v$, and let $H$ fix its five members. Since $S$ gives each number one successor, $H$ fixes each term of the sequence that starts from $0$ and follows $S$; the set of these terms is an actual extension, so by leastness it is all of $N$. If $x$ is in $X$ and $h\in H$, then $hx$ is in $X$ and has the same members as $x$, so $hx=x$ by extensionality. Every set of numbers is an actual extension, so by fullness $X$ has exactly one member for each set, in $M_v$, of its numbers. The structure is thus isomorphic to the natural numbers of $M_v$ with all their sets. And every set in $M_v$ of tuples from $N$ and $X$ is an actual extension, so the second-order quantifiers of an analytical sentence range over all relations among the elements of the structure that $M_v$ contains. So the sentence is true of the structure at $v$ just in case it is true of the real numbers of $M_v$, whatever the structure and its type, and all the $M_v$ agree. So the Necessity of Second-Order Analysis holds. No choice is used, in the universe or in the $M_v$.

*General argument `arguments/mathematics-fixed-by-supported-extensions`. It requires that For each object $v$ reachable from the evaluation point there is a model $M_v$ of Zermelo set theory, which may be the universe of sets itself or an internal, even nonstandard, one, such that identity is literal at $v$ and, for any finite number of types, the domains of those types at $v$ are sets of $M_v$ and $M_v$ contains a group acting on them, and a nonempty family of its subgroups any two of which include a third, for which: (a) application at $v$ is preserved, $\bar x$ being in the actual extension of $R$ just in case $g\bar x$ is in that of $gR$; (b) every entity in these domains is fixed by all members of some subgroup in the family; (c) actual extensions are sets of $M_v$, and every set in $M_v$ of tuples from the domains that is fixed by all members of some subgroup in the family is the actual extension of an entity at $v$. Any two of the $M_v$ verify the same second-order analytical sentences of their own real numbers. The simplest case has the universe itself for every $M_v$ and a trivial group: every set of tuples is an actual extension at every reachable object. A closed sentence that is true at every reachable object is necessary at the evaluation point; in a model that is not literally an action model the reachable objects are to be so understood. Here: Take the universe itself at each object. At the sinks every set of tuples is an actual extension. At a core world $w$ the group consists of the members of the Cantor group that fix $w$, with the subgroups fixing the first $n$ bits. If $E$ is fixed by such a subgroup, the relation whose extension at $gw$ is $gE$ for the members $g$ of the Cantor group whose first $n$ bits are zero, and which is empty at other core worlds and at the sinks, is supported by finitely many bits and has the actual extension $E$ at $w$. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: The cluster has one individual, and so has each terminal. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: The cluster has one individual, and so has each terminal. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Holds □Vicinity.

Let $a$ be the proposition of the condition. It is true. Let $q$ be true, so that $q$ contains the identity, and let $h\in a$. Some arrow $j$ has $j\circ h$ equal to the identity, so $q$ is true at $j\circ h$ and possible at $h$. So $a$ entails $\Diamond q$, for every true $q$. This holds at the target of every arrow out of the evaluation object, so Vicinity is necessary.

*General argument `arguments/vicinity-of-retracted-arrows-everywhere`. It requires that The model is an action model, and at the evaluation object, and at the target of every arrow out of it, some proposition in the domain contains the identity and otherwise only arrows with a retraction. Here: At a core world take the proposition true throughout the core and false at the sinks. It is fixed by the group, and every arrow within the core is invertible. At a sink the identity is the only arrow. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Kodsi and Codex, 27 Nov** — OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, free tail orbits with stabilizers moving the required choice at unbounded bits, 27 November 2026.
- **Supported profinite models** — The profinite Boolean models provide the supported S5 type interpretation and the fixed-code real structures.

<p class='cert'>Record: <code>topics/classicism/models/profinite-cosets-with-finite-stabilizers-and-terminals.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — Appendix D, action models.
