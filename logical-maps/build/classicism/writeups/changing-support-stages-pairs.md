# Changing support [pairs]

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi.</p>

## Package

- **Strong Atomicity.** At each relational type, every possible entity (one distinct from bottom) is entailed by a strong atom: a possible entity that necessarily entails every entity of the type or its negation. The right-to-left direction is a theorem of C; the principle records the substantive direction.
- **BF.** The Barcan Formula at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **Boolean Completeness (type t).** Every property of propositions has a greatest lower bound.
- **Well-Ordering.** Every type, including e, is well-ordered by some relation.
- **Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **Countable Boolean Completeness.** Every countable property of entities of a relational type has a least upper bound in that type, where a property is countable relative to a type $\sigma$ when it injects into the finite cardinalities of properties of type $\sigma$; one instance for each $\sigma$.
- **¬ Intensional Choice.** If a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.

## Definition

Each member is built from a full action model by cutting down its domains by support under a group $G$ that acts on it from outside its category. $G$ acts on the individuals at each object, and on the objects and arrows (in most members trivially), commuting with composition and with the arrows' action on the individuals; so a symmetry changes no accessibility. $G$ then acts on the entities of the full action model, type by type, commuting with transport. An entity is supported by a set $P$ of support points if every member of $G$ that fixes $P$ pointwise fixes it. The domains hold the entities with a small support (finite unless the member says otherwise), the support being required in some members only of an entity's extensions at certain arrows, subject to any further restriction the member gives. In a few members $G$, or what counts as a small support, varies from object to object. Unlike the [[symmetric-ideally-full|symmetric ideally-full models]], where a symmetry $g$ is itself an arrow and sends a tagged tuple $\langle\bar x,h\rangle$ to $\langle g\bar x,g\circ h\rangle$, here a symmetry that fixes the objects moves a tuple without moving the arrow it is tagged at.

There is one arrow between accessible stages. Relabellings fix the stages and act on the individuals. Relational constants denote top.

Admit a profile of extensions on local tuples if its stabilizer contains an allowed subgroup. The groups are abelian. Allowed subgroups are closed under finite intersection and remain sufficient at later stages. Thus restriction gives transport and the common stabilizer of finitely many parameters fixes their abstract, since relabelling preserves quantification and accessibility.

On either integer line evaluate at zero. A copy of the integers indexed by $k$ appears just after stage $k$ and stays. Use the direct sum of the translation groups of the blocks, writing $H_i$ for the subgroup on coordinates $k\ge i$.

A root precedes one S5 cluster on $\omega_1$. The individuals throughout are $\omega_1\times\{0,1\}$, acted on by independent pair flips. In the cluster require invariance under flips outside a countable set of pairs. At the root take an arbitrary current extension and any one admitted cluster table. Evaluate at the root.

*A member of the group Action models supported under an external group, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Strong Atomicity, BF, Boolean Completeness (type t), Well-Ordering, Axiom of Infinity (type e), Countable Boolean Completeness. Fails Intensional Choice.

Each tuple has countable support, so single tuples on single rows give strong atoms. Projection onto the cluster is onto. Root extensions are arbitrary, giving well-orders and the infinity of the individuals. Scalar tables are unrestricted. Countable unions use a countable union of supports. Internal countability suffices since the standard Frege numerals form an admitted inductive cut at the root. Require one fixed individual at the root and either member of pair $i$ at world $i$. A unique refinement would distinguish the two at every index, impossible outside its support.

*Address: `changing-support-stages-pairs#pairs`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-12-30.*


## Sources

- **Codex via Kodsi, 30 Dec** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, changing support, 30 December 2026.
- **Astra via Kodsi, 30 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, invariant blocks, 30 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/changing-support.yaml</code></p>
