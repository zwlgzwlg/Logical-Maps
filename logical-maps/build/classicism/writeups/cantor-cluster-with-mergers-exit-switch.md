# Cantor clusters with finite exits [switch]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review of the stated verdicts, 25 December 2026.</p>

## Package

- **□Boolean Completeness (type t).** Necessarily, every property of propositions has a greatest lower bound.
- **Atomlessness.** Atomlessness in the displayed closed propositional formulation.
- **□Countable Boolean Completeness.** Necessarily, every countable property of entities of a relational type has a least upper bound in that type, with countability relative to a type $\sigma$ as in Countable Boolean Completeness; one instance for each $\sigma$.
- **□Vicinity.** Necessarily, there is a true proposition that entails the possibility of each true proposition.
- **□BF (type t).** Necessarily, if every proposition necessarily has a property, then necessarily every proposition has it.
- **□Atoms are strong atoms (type t).** Necessarily, every atom is a strong atom.
- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **□McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.
- **McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **□Irrecoverability.** Necessarily, every truth could be true in such a way that, once it has been given up, it can be regained only at worlds from which everything then true is still possible.
- **¬ □Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.
- **¬ □Atoms are self-atoms.** Necessarily, at each relational type, every atom is a self-atom: necessarily, if it is instantiated, it is an atom.
- **¬ □Potential Infinity (type e).** Necessarily, for every natural number there could be at least that many individuals.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.
- **¬ Grz.** The Grzegorczyk axiom: every truth could be true and necessarily impossible if false.
- **¬ Relational Choice.** Every serial binary relation has a functional subrelation.
- **¬ BF.** The Barcan Formula at every type. The predicate formulation closes the formula schema using lambda abstraction.

## Definition

Let $K$ and $Z$ be Cantor spaces. The points of $K$ are worlds, with exactly one arrow from each to each, and from each of them there is one arrow, for each point $z$ of $Z$, to the first object $U$ of a copy of a finite diagram. The diagram has one arrow, from $U$ to an [[terminals|extensionalist sink]] $F$ with individuals $0$, $1$, $2$ and unrestricted domains; there is one individual elsewhere, sent to $0$. An entity at $U$ has an arbitrary actual extension, and its extension at $F$ must be unchanged when $1$ and $2$ are exchanged.

An entity of relational type at a point of $K$ assigns an extension to each point of $K$ and an entity at $U$ to each point of $Z$. Both assignments must be [[external-support|supported]] by partitions of $K$ and of $Z$ into finitely many clopen sets, that is, unchanged by the homeomorphisms that preserve each cell and move the arguments along with the points. Relational constants of Σ denote top, and individual constants the one individual of the cluster. Evaluate at any point of $K$.

*A member of the group Entities supported by clopen partitions, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Boolean Completeness (type t).

Every property of propositions has a least upper bound, at every world. At a point $k$ of $K$ let $X$ be the actual extension of a property supported by partitions of $K$ and of $Z$ into clopen sets. It is unchanged by the homeomorphisms that preserve the cells and fix $k$. So the set of points of $K$ at which some member of $X$ is true includes, in a cell not containing $k$, all points or none; and in the cell of $k$, all, none, or all but $k$, since a clopen set containing $k$ contains other points of the cell. In each case there is a least clopen set including it, and this is supported by the partition. For each point $z$ of $Z$, the members of $X$ give at $U$ a family of propositions, and by the same symmetry the union of these is the same for all $z$ in one cell. At $U$ and the later objects every union of propositions is a proposition: the entities there are unrestricted, or need only be unchanged by the exchange of $1$ and $2$, which moves no world. So there is a least proposition true wherever a member of $X$ is, and it is the least upper bound. The same unions serve at the objects of the diagram. Taking negations gives greatest lower bounds.

*Address: `cantor-cluster-with-mergers-exit-switch#least-upper-bounds-of-propositions`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Atomlessness, □Countable Boolean Completeness, □Vicinity, □BF (type t), □Atoms are strong atoms (type t). Fails □Potential Infinity (type t), □Atoms are self-atoms.

Partition symmetry ensures atomlessness at the cluster and countable joins throughout. Proposition transports are onto and scalar atoms stay atoms or become bottom. A higher atom splits at a finite terminal site.

*Write-up: [cantor-cluster-with-finite-exits](cantor-cluster-with-finite-exits.html). Address: `cantor-cluster-with-mergers-exit-switch#case-switch`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds Arithmetic Necessitism. Fails □Potential Infinity (type e), □Potential Infinity (type t).

Arithmetic Necessitism holds, but vacuously, and at every type $\sigma$. Let $v$ be the reachable object at which every type has finitely many entities. If $I^*_\sigma$ were true at $v$, the operation $\operatorname{Suc}_\sigma$ would be one-to-one on the finite cardinalities at $\sigma$, which it maps into themselves, and $\mathbf 0_\sigma$ would not be one of its values; so there would be infinitely many finite cardinalities, different entities of the finite type $(\sigma t)t$ at $v$. So $I^*_\sigma$ is false at $v$, and $\Box I^*_\sigma$, the antecedent of the instance at $\sigma$, is false at the evaluation point. Potential Infinity at $\sigma$ is equivalent to $I^*_\sigma$ in C ([[potential-infinity-forms]]), so it is false at $v$ as well, and its necessitation is false at types $e$ and $t$.

*General argument `arguments/arithmetic-necessitism-finite-types-somewhere`. It requires that At some object reachable from the evaluation point every type has finitely many entities: as when the object is an extensionalist sink with finitely many individuals, or when it and every object reachable from it have finitely many individuals and finitely many arrows out. What is true at that object is possible at the evaluation point. Here: At the objects of the finite diagrams there are finitely many arrows and individuals, so every type is finite. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Potential Infinity (type e).

Let $n$ bound the number of individuals at the objects reachable from the evaluation point (in a Kripke-style model, at the worlds the evaluation point sees). The numeral $\operatorname{Suc}^{n+1}_e\mathbf 0_e$ is a closed term, and it denotes a finite cardinality, zero and the successor of a finite cardinality being finite cardinalities in C. At the identity arrow of a reachable object it holds of no property: a property it holds of has $n+1$ instances any two of which are distinct, hence literally distinct, identity being reflexive, and there are at most $n$ individuals there. A closed sentence holds at an arrow out of the evaluation object exactly when it holds at the identity arrow of the arrow's target, so at no world does that numeral hold of a property. So Potential Infinity (type $e$) fails, at that number. No choice is used.

*General argument `arguments/boundedly-many-individuals`. It requires that There is a natural number $n$ such that every object reachable from the evaluation point has at most $n$ individuals. Here: There are three individuals at $F$ and one elsewhere. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails □Potential Infinity (type t).

As for individuals (the argument boundedly-many-individuals-somewhere), at type $t$. With $v$ and $n$ as the condition says, the numeral $\operatorname{Suc}^{n+1}_t\mathbf 0_t$ is a finite cardinality at $v$ and holds of no property of propositions at the identity arrow of any object reachable from $v$, so Potential Infinity (type $t$) fails at the identity arrow of $v$, and at the arrow into $v$; its necessitation fails at the evaluation point. No choice is used.

*General argument `arguments/boundedly-many-propositions-somewhere`. It requires that There are an object $v$ reachable from the evaluation point and a natural number $n$ such that every object reachable from $v$ has at most $n$ propositions. Here: There are just two propositions at the last object of the diagram. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Holds □McKinsey, McKinsey.

The argument dead-end-mckinsey at the identity of every reachable object gives McKinsey there; a closed sentence holds at an arrow out of the evaluation object just when it holds at the identity of the arrow's target, so McKinsey is necessary, and in particular true.

*General argument `arguments/dead-end-necessary-mckinsey`. It requires that Out of every object reachable from the evaluation point there is a dead-end arrow $h$, with $m\circ h=h$ for every arrow $m$ out of its target. Here: Every world reaches a sink. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Fails .2.

At a world $h$ in $p$ every later world is in $p$, so $\Box p$ holds there; at a world $h^{\prime}$ in $q$ every later world is in $q$ and so outside $p$, so $\Box\neg p$ holds there. So $\Diamond\Box p\land\Diamond\Box\neg p$ holds at the evaluation point, against .2. This is undirected-dot-two without fullness: in a full model the sets of worlds after two arrows with no common later world are such propositions.

*General argument `arguments/disjoint-persistent-dot-two`. It requires that Two nonempty propositions $p,q$ at the evaluation object are disjoint and persistent: $h\in p$ implies $m\circ h\in p$ for every arrow $m$ out of the target of $h$, and likewise for $q$. Here: True in the diagrams with index in a clopen set; the same with its complement. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails Infinity Schema (type e), Axiom of Infinity (type e).

Let there be $n$ individuals at the evaluation object. The instance of the Infinity schema at type $e$ that asks for $n+1$ individuals, any two of them distinct, is false there: an individual is identical to itself, so individuals that are distinct in the sense of the object language are different members of the domain. The Axiom of Infinity at type $e$ implies every instance of the schema in C ([[axiom-of-infinity-e-implies-infinity-e]]), so it is false too. Nothing is assumed about the relational domains or about later objects, where there may be infinitely many individuals.

*General argument `arguments/infinity-fails-with-finitely-many-actual-individuals`. It requires that There are finitely many individuals at the evaluation object. (Later objects may have more.) Here: There is one individual at the cluster. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Necessity of Arithmetic, Necessity of Second-Order Analysis.

Fix a reachable object $v$, and argue in $M_v$, where "set", "finite" and "number" have the sense of $M_v$. For any finite number of entities at $v$ some subgroup $H$ in the family fixes them all. If a relation is fixed by $H$ then so is its actual extension, and a set of tuples each of whose members is fixed by $H$ is an actual extension, as are all its subsets.

*Arithmetic.* Let $H$ fix the entities $\mathbf 0_\sigma$ and $\lambda YZ\, .\,Z=\operatorname{Suc}_\sigma Y$. The second relates each $Y$ to $\operatorname{Suc}_\sigma Y$ alone, identity being literal, so if $H$ fixes $Y$ it fixes $\operatorname{Suc}_\sigma Y$. The recursion $s_0=\mathbf 0_\sigma$, $s_{n+1}=\operatorname{Suc}_\sigma s_n$ is carried out in $M_v$, since the actual extension of that relation is a set of $M_v$, and by induction $H$ fixes every $s_n$. So the set of all $s_n$ is an actual extension; it contains $\mathbf 0_\sigma$ and is closed under $\operatorname{Suc}_\sigma$, and it is included in every actual extension with these two properties. It is therefore the extension of $\mathbb N_\sigma$ at $v$. All relations among the $s_n$ are actual extensions too, so $\operatorname{Sum}_\sigma$ and $\operatorname{Prod}_\sigma$ are given by the recursions of $M_v$. If $I_\sigma$ is true at $v$, then so is $I^*_\sigma$ ([[potential-infinity-forms]]), the $s_n$ are all different, and an arithmetical sentence at $\sigma$ is true at $v$ just in case it is true of the natural numbers of $M_v$. An arithmetical sentence is in particular an analytical one, so all the $M_v$ agree about it. Hence it is true at every reachable object where $I_\sigma$ is true, or false at every such object, and the Necessity of Arithmetic holds.

*Analysis.* Let $(N,0,S,X,E)$ be a real number structure at type $\sigma$ at $v$, and let $H$ fix its five members. Since $S$ gives each number one successor, $H$ fixes each term of the sequence that starts from $0$ and follows $S$; the set of these terms is an actual extension, so by leastness it is all of $N$. If $x$ is in $X$ and $h\in H$, then $hx$ is in $X$ and has the same members as $x$, so $hx=x$ by extensionality. Every set of numbers is an actual extension, so by fullness $X$ has exactly one member for each set, in $M_v$, of its numbers. The structure is thus isomorphic to the natural numbers of $M_v$ with all their sets. And every set in $M_v$ of tuples from $N$ and $X$ is an actual extension, so the second-order quantifiers of an analytical sentence range over all relations among the elements of the structure that $M_v$ contains. So the sentence is true of the structure at $v$ just in case it is true of the real numbers of $M_v$, whatever the structure and its type, and all the $M_v$ agree. So the Necessity of Second-Order Analysis holds. No choice is used, in the universe or in the $M_v$.

*General argument `arguments/mathematics-fixed-by-supported-extensions`. It requires that For each object $v$ reachable from the evaluation point there is a model $M_v$ of Zermelo set theory, which may be the universe of sets itself or an internal, even nonstandard, one, such that identity is literal at $v$ and, for any finite number of types, the domains of those types at $v$ are sets of $M_v$ and $M_v$ contains a group acting on them, and a nonempty family of its subgroups any two of which include a third, for which: (a) application at $v$ is preserved, $\bar x$ being in the actual extension of $R$ just in case $g\bar x$ is in that of $gR$; (b) every entity in these domains is fixed by all members of some subgroup in the family; (c) actual extensions are sets of $M_v$, and every set in $M_v$ of tuples from the domains that is fixed by all members of some subgroup in the family is the actual extension of an entity at $v$. Any two of the $M_v$ verify the same second-order analytical sentences of their own real numbers. The simplest case has the universe itself for every $M_v$ and a trivial group: every set of tuples is an actual extension at every reachable object. A closed sentence that is true at every reachable object is necessary at the evaluation point; in a model that is not literally an action model the reachable objects are to be so understood. Here: Take the universe itself at each object. At the objects of the finite diagrams every set of tuples is an actual extension (with the second exit too, where only the extension at $F$ of an entity at $U$ is restricted). At a point $x$ of $K$ the group consists of the pairs of a homeomorphism of $K$ fixing $x$ and one of $Z$, with the subgroups preserving the cells of finite clopen partitions. If $E$ is fixed by such a subgroup, the entity whose extension at a point $y$ in the cell of $x$ is $gE$, for $g$ preserving the cells and taking $x$ to $y$, and which is empty elsewhere, is supported and has the actual extension $E$. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Grz.

$p$ is true at the evaluation point, and at every $p$-world it can be lost and then regained, so $\Box(\neg p\to\Box\neg p)$ fails at every $p$-world and Grz fails for $p$. This is the self-recurrence form of Grz, read off a single proposition.

*General argument `arguments/recurrent-proposition-grz`. It requires that Some proposition $p$ at the evaluation object contains the identity and recurs: after every arrow in $p$ there are a later arrow outside $p$ and a later arrow in $p$ after that. Here: True on a clopen cell of $K$ containing the evaluation point, false elsewhere. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails Relational Choice.

Suppose $S$ is a functional subrelation of $U$ at the evaluation object. Take the $x$ that the condition gives for $S$. Since $S$ is functional, it relates $x$ to exactly one $y$, and $U$ relates $x$ to $y$, as $S$ is a subrelation of $U$. Let $\pi$ be the permutation given for this $y$. It preserves the extension of $S$ and fixes $x$, so $S$ also relates $x$ to $\pi y$, and $\pi y\ne y$. So $S$ is not functional. But $U$ is serial, so Relational Choice fails at the evaluation object for $U$. In the first usual case, $U$ is $\lambda Xy\, .\,Xy\lor\neg\exists z\, .\,Xz$, a closed term, and $x$ is defined from $a$ and $b$, so both are in the domains of any model; $\pi$ comes from a symmetry of the model and exchanges $a$ and $b$, and so fixes $x$.

*General argument `arguments/relational-choice-movable-outputs`. It requires that There is an entity $U$ of some type $\sigma\tau t$ at the evaluation object that relates everything there to something, such that for every entity $S$ of that type some $x$ of type $\sigma$ has the following property: each $y$ to which $U$ relates $x$ is sent to something else by some permutation $\pi$ of the domains that fixes $x$ and preserves the extension of $S$ there. (Two usual cases. If two distinct entities $a$ and $b$ of one type are exchanged by a symmetry of the model (an arrow, or a member of an external group) that preserves the extension of $S$, let $U$ relate a property $X$ to its instances, or to everything if it has none, and let $x$ be $\lambda z(z=a\lor z=b)$, which such a symmetry fixes because it is defined from $a$ and $b$ symmetrically. And if $S$ is always fixed by the symmetries that fix some small set, it is enough that some $\pi$ among these fixes $x$ and moves $y$.) Here: $S$ is fixed by the homeomorphisms of $K$ that preserve each cell of some finite clopen partition. Take two disjoint clopen subsets of one cell, neither containing the evaluation point, and a homeomorphism that exchanges them, preserves the cells and fixes the evaluation point: it exchanges the propositions true just at the points of the one and of the other. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, after Cian Dorr’s observation that a choice over the individuals cannot be finitely pinned down; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Witnessed Possibility, Separated Structure, Independence (signature Σ), Maximalism (signature Σ).

Let $c\in\Sigma$ have relational type $\tau$, so $c=\top_\tau$ necessarily. Witnessed Possibility fails for the pure formula $x\ne\top_\tau$, witnessed by $\bot_\tau$ but impossible of $c$; Separated Structure fails since $\lambda x\, .\,x$ and $\lambda x\, .\,\top_\tau$ agree on $c$ and differ; Independence (signature Σ) fails since $c$ denotes what the closed pure term $\top_\tau$ denotes; Distinctness Maximalism (signature Σ) fails since $c=\top_\tau$ is a true identity that C(Σ) does not prove.

*General argument `arguments/sigma-top`. It requires that Every constant of Σ is relational, and each denotes the top element of its type. Here: Every relational constant denotes top. Individual constants denote the one individual of the cluster; the argument used here needs only one relational constant denoting top. By Claude Fable 5.1 (Anthropic), at Cian Dorr’s request, 2026-09-22.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic; it uses nothing about the model.

### Fails BF.

Let $F$ be the property. Then $\Box Fx$ is true for every individual $x$ of the evaluation object, but at some world seen $\forall x\,Fx$ is false. So $\forall x\,\Box Fx\land\neg\Box\forall x\,Fx$, against the Barcan Formula for individuals. This is an instance of the Barcan Formula for all types.

*General argument `arguments/untransported-individual-barcan`. It requires that Some property of individuals at the evaluation object holds, at every world seen, of the images there of all the individuals of the evaluation object; and at some world seen it does not hold of every individual of the object there. (The model need not be an action model.) Here: At the arrows to $F$, the property of being the individual $0$, the image of the one individual. It does not depend on the point of $Z$, and exchanging $1$ and $2$ leaves it alone. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Irrecoverability.

Let $p$ be true at a world $u$ that can be reached. Among the ranks of $u$ and of the worlds seen from it at which $p$ is true there is a least one, $r$; let $w$ be such a world of rank $r$. Let $q$ be any proposition true at $w$. If from $w$ one sees a world at which $p$ is false, and from there a world $x$ at which $p$ is true, then $x$ has at most the rank of $w$, and at least the rank $r$; so it has the same rank as $w$, and $q$ is possible at $x$. Thus every truth $q$ at $w$ is such that $\Box(\neg p\to\Box(p\to\Diamond q))$. So Irrecoverability holds for $p$ at $u$. As $u$ was arbitrary, it is necessary. In an ultraproduct, each factor satisfies this sentence, and so the ultraproduct does.

*General argument `arguments/well-founded-layers-irrecoverability`. It requires that The evaluation point and the worlds that can be reached from it have ordinals as ranks. A world never sees one of higher rank. And if a world $w$ sees a world $v$ of the same rank, then every proposition true at $w$ is possible at $v$, as it is if the arrow from $w$ to $v$ has a left inverse. The usual case: finitely many objects, or clusters of objects, passed in one order, with invertible loops. (The model need not be an action model. If it is an ultraproduct, this is required of each factor.) Where entities are compared up to a filter or on trees, worlds are counted as they count for necessity: a set of arrows that necessity disregards is left out. In a Boolean-valued model a world includes a generic filter. Here: In the version `merger`: Give the points of $K$ rank 3, and $U$, $L$ and $V$ the ranks 2, 1 and 0. The arrows within $K$ are invertible, and the only loops elsewhere are identities. In the version `switch`: Give the points of $K$ rank 2, $U$ rank 1 and $F$ rank 0. The arrows within $K$ are invertible, and the only loops elsewhere are identities. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, A Cantor cluster with finite exits, 25 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/cantor-cluster-with-mergers.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
