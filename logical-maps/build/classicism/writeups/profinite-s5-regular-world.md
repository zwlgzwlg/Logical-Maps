# Profinite S5 Boolean algebras at a regular world

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi; recorded by OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi; checked by OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, two independent reviews of the model and its verdicts.</p>

## Package

- **□ND.** Necessarily, distinct things of any type are necessarily distinct.
- **Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.
- **Well-Ordering.** Every type, including e, is well-ordered by some relation.
- **□Transversal.** Necessarily, there is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.
- **¬ □Boolean Completeness (type t).** Necessarily, every property of propositions has a greatest lower bound.
- **¬ □Countable Boolean Completeness.** Necessarily, every countable property of entities of a relational type has a least upper bound in that type, with countability relative to a type $\sigma$ as in Countable Boolean Completeness; one instance for each $\sigma$.
- **¬ Atomicity (type t).** Every non-bottom proposition has an atom below it.
- **¬ □Actuality.** Necessarily, there is a true proposition that entails every true proposition.
- **¬ Intensional Choice.** If a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **¬ □Relational Choice.** Necessarily, every serial binary relation has a functional subrelation.
- **¬ □Transversal Choice.** Necessarily, every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **¬ Actuality.** There is a true proposition that entails every true proposition.
- **¬ Boolean Completeness (type t).** Every property of propositions has a greatest lower bound.
- **¬ Countable Boolean Completeness (type t).** Every countable property of propositions has a least upper bound, where a property is countable relative to a type $\sigma$ when it injects into the finite cardinalities of properties of type $\sigma$; one instance for each $\sigma$.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

Each member is built from a full action model by cutting down its domains by support under a group $G$ that acts on it from outside its category. $G$ acts on the individuals at each object, and on the objects and arrows (in most members trivially), commuting with composition and with the arrows' action on the individuals; so a symmetry changes no accessibility. $G$ then acts on the entities of the full action model, type by type, commuting with transport. An entity is supported by a set $P$ of support points if every member of $G$ that fixes $P$ pointwise fixes it. The domains hold the entities with a small support (finite unless the member says otherwise), the support being required in some members only of an entity's extensions at certain arrows, subject to any further restriction the member gives. In a few members $G$, or what counts as a small support, varies from object to object. Unlike the [[symmetric-ideally-full|symmetric ideally-full models]], where a symmetry $g$ is itself an arrow and sends a tagged tuple $\langle\bar x,h\rangle$ to $\langle g\bar x,g\circ h\rangle$, here a symmetry that fixes the objects moves a tuple without moving the arrow it is tagged at.

One S5 cluster, as in the frame s5-component, with one individual: there is exactly one arrow between any two worlds, transport is the identity at every type, and an entity of relational type is a set of pairs of a world and an argument tuple. The group is the Cantor group $\{0,1\}^{\mathbb N}$, the countable product of two-element groups, with its decreasing open subgroups $H_n$ fixing the first $n$ bits; it acts on the worlds as the member says, and on relations diagonally. A relation is admitted when it is invariant under some open subgroup, that is, under some $H_n$: when it is supported by the first $n$ bits, the support points being the bits, which the group flips. Every constant of Σ is relational and denotes the top element of its type.

Worlds consist of countably many fixed points, one regular group orbit, and the induced Stone spaces of the countable algebras specified in the write-up. Evaluate at the identity of the regular group orbit.

*A member of the group Action models supported under an external group, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Fails □Boolean Completeness (type t), □Countable Boolean Completeness.

Every world sees the free-orbit world. There the countable first-one cylinder family in regular-point has no least upper bound among the supported clopens.

*Write-up: [profinite-s5-boolean-algebras](profinite-s5-boolean-algebras.html). From the group *Action models supported under an external group*, shared argument `externally-supported-action-models#accessible-even-cylinders`. By OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, 2026-11-27.*

### Holds □ND.

Domains are common to all worlds. An entity is its whole profile, and every arrow transports it identically. Consequently both identity and distinctness persist.

*Write-up: [profinite-s5-boolean-algebras](profinite-s5-boolean-algebras.html). From the group *Action models supported under an external group*, shared argument `externally-supported-action-models#extensional-identity`. By OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, 2026-11-26.*

### Holds Mathematical Possibilism.

At a fixed world a small algebra has finite fixed subalgebras for each sufficiently small open subgroup. Otherwise a countably infinite pointwise fixed subset is power-closed above the finite ordinal benchmark. Such a Boolean algebra is countable externally. Its Stone space in the model gives exactly its clopens as supported propositions below the designated fiber. The equivariant Stone graph is represented. At the regular world full current graphs already make every small algebra finite.

*Write-up: [profinite-s5-boolean-algebras](profinite-s5-boolean-algebras.html). From the group *Action models supported under an external group*, shared argument `externally-supported-action-models#small-algebras`. It requires that The worlds are countably many fixed points, one regular orbit of the Cantor group, and the induced Stone spaces of the countable algebras specified in the write-up profinite-s5-boolean-algebras. Here: The worlds are the fixed points, the regular orbit and the Stone spaces. By OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, 2026-11-26.*

### Fails Atomicity (type t), □Actuality.

Propositions below the regular orbit form the clopen algebra of the Cantor group. Any nonempty clopen there splits on a fresh bit. At its identity every true proposition contains a clopen neighbourhood of the identity and misses the condition for a true atom.

*Write-up: [profinite-s5-boolean-algebras](profinite-s5-boolean-algebras.html). From the group *Action models supported under an external group*, shared argument `externally-supported-action-models#no-atoms-on-regular-orbit`. By OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, 2026-11-26.*

### Holds Second-Order Analytic Necessitism.

At every relational type the profiles supported on arbitrary subsets of the fixed worlds give a continuum of individually fixed codes. The ordinary natural numbers and the sets of natural numbers on those codes give a rigid real number structure everywhere. All constant relations on code tuples and their family are globally fixed and rigid, giving represented powers of every finite arity. At individual type no real number structure is possible.

*Write-up: [profinite-s5-boolean-algebras](profinite-s5-boolean-algebras.html). From the group *Action models supported under an external group*, shared argument `externally-supported-action-models#fixed-code-continuum`. It requires that The worlds are countably many fixed points, one regular orbit of the Cantor group, and the induced Stone spaces of the countable algebras specified in the write-up profinite-s5-boolean-algebras. Here: The worlds are the fixed points, the regular orbit and the Stone spaces. By OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, 2026-11-26.*

### Fails Intensional Choice, □Relational Choice, □Transversal Choice.

At the nth fixed world ask for one of the two propositions testing bit n on the regular orbit. A single finite-prefix support cannot make all these choices. At a fixed world the same pairs obstruct both a choice relation with distinct fixed inputs and a transversal of the equivalence relation with these paired classes.

*Write-up: [profinite-s5-boolean-algebras](profinite-s5-boolean-algebras.html). From the group *Action models supported under an external group*, shared argument `externally-supported-action-models#necessary-choice-failures`. It requires that The worlds are countably many fixed points, one regular orbit of the Cantor group, and the induced Stone spaces of the countable algebras specified in the write-up profinite-s5-boolean-algebras. Here: The worlds are the fixed points, the regular orbit and the Stone spaces. By OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, 2026-11-26.*

### Holds Well-Ordering. Fails Actuality, Boolean Completeness (type t), Countable Boolean Completeness (type t).

Transport an arbitrary chosen actual extension along the free group orbit, taking the extension empty elsewhere. This admits every current well-order and every counting graph. The cylinders with first 1 at an even position have no least clopen upper bound.

*Write-up: [profinite-s5-boolean-algebras](profinite-s5-boolean-algebras.html). From the group *Action models supported under an external group*, shared argument `externally-supported-action-models#regular-point`. It requires that The evaluation world is the identity of the regular orbit. Here: The evaluation world is the identity of the regular orbit. By OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, 2026-11-26.*

### Holds □Transversal.

For each actual extension at a world take its least sufficient finite-prefix support relative to the world stabilizer. Extend its extension equivariantly over the corresponding orbit and take empty extensions elsewhere. The construction commutes with the entire world stabilizer. Its range is therefore an admitted actual extension selecting exactly one representative per coextension class.

*Write-up: [profinite-s5-boolean-algebras](profinite-s5-boolean-algebras.html). From the group *Action models supported under an external group*, shared argument `externally-supported-action-models#equivariant-coextension-representatives`. It requires that The worlds are countably many fixed points, one regular orbit of the Cantor group, and the induced Stone spaces of the countable algebras specified in the write-up profinite-s5-boolean-algebras. Here: The worlds are the fixed points, the regular orbit and the Stone spaces. By OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, 2026-11-26.*

### Fails Countable Boolean Completeness (type t).

Let $F$ be the property whose actual extension is $\{p_0,p_1,\dots\}$. The relation given with it maps its instances one to one into the numerals, so $F$ is countable. Let $z$ be any upper bound of $F$, that is, a proposition entailed by every $p_n$, and let $r$ be a proposition compatible with $z$ and incompatible with every $p_n$. Then every $p_n$ entails $z\wedge\neg r$, which is therefore an upper bound; and $z$ does not entail it, since $z$ is compatible with $r$. So no upper bound is least.

*General argument `arguments/countable-family-without-join`. It requires that At the evaluation object there are pairwise distinct propositions $p_0,p_1,\dots$ such that every proposition there entailed by all of them is compatible with some proposition $r$ that is incompatible with each of them. Some property in the domain has $\{p_0,p_1,\dots\}$ as its actual extension, and some relation in the domain has as its actual extension a pairing of these propositions with numerals of some type, different propositions being paired with different numerals. (Where a model is obtained by compactness, this is asked of the models it is obtained from: no constant of Σ occurs in the principle.) Here: Let $p_n$ be true at the worlds whose sequence begins with exactly $2n$ zeros, and false elsewhere. A proposition $z$ entailed by every $p_n$ depends on finitely many digits, say the first $m$, so it is true at all of these whose sequence begins with $m$ zeros. Let $r$ be true at those whose sequence begins with exactly $2m+1$ zeros. Any set of tuples may be the actual extension of an admitted entity here, so the property and the pairing with numerals are in the domain. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: The cluster has one individual. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: The cluster has one individual. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails Witnessed Possibility, Separated Structure, Independence (signature Σ), Maximalism (signature Σ).

Let $c\in\Sigma$ have relational type $\tau$, so $c=\top_\tau$ necessarily. Witnessed Possibility fails for the pure formula $x\ne\top_\tau$, witnessed by $\bot_\tau$ but impossible of $c$; Separated Structure fails since $\lambda x\, .\,x$ and $\lambda x\, .\,\top_\tau$ agree on $c$ and differ; Independence (signature Σ) fails since $c$ denotes what the closed pure term $\top_\tau$ denotes; Distinctness Maximalism (signature Σ) fails since $c=\top_\tau$ is a true identity that C(Σ) does not prove.

*General argument `arguments/sigma-top`. It requires that Every constant of Σ is relational, and each denotes the top element of its type. Here: This is the interpretation the frame fixes. By Claude Fable 5.1 (Anthropic), at Cian Dorr’s request, 2026-09-22.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic; it uses nothing about the model.


## Sources

- **Kodsi and Codex, 26 Nov** — OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, profinite S5 Henkin models, 26 November 2026.
- **Stone 1936** — M. H. Stone, The theory of representations for Boolean algebras, Transactions of the American Mathematical Society 40 (1936), 37–111.

<p class='cert'>Record: <code>topics/classicism/models/profinite-s5-regular-world.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — Appendix D, action models.
