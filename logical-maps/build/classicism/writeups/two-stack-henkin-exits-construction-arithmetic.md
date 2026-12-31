# Two stacks with additional projections [projection with another arithmetic]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi.</p>

## Package

- **□Modalized Relational Choice.** Necessarily, every necessarily serial relation is entailed by a necessarily functional relation.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.
- **¬ Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **¬ Transversal Choice.** Every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

Start from [[realizability-two-stack-bottoms]]. A relational entity now has two parts: a table of truth tests, as there, and a further coordinate, its *projection*. The projection of a relational entity is an entity of a single model of C, given by the completeness theorem, in which there is one individual, Modalized Relational Choice and the Axiom of Infinity (type $t$) hold necessarily, no real number structure is possible at any type, and some arithmetical sentence is false that is true in the realizability model. There is one individual. Relational constants denote top. In the realizability model there are further program constants, by which an ordinal that is searched for is given a number, and the bounded sets are sets of ordinals below $\omega_2$. For this version, two projections must be equal, and not only agree at one atom, for two entities to be the same.

Two entities are the same if necessarily their tables agree on related arguments and their projections agree at one of the two atoms of a four-element Boolean algebra in the realizability model. A proposition is necessary if its table is necessarily true and its projection is top there.

This is an [[action-model|action model]], with two kinds of arrow. Those of [[realizability-two-stack-bottoms]] that respect the choice of the atom lead from one realizability model to another. Others lead from there to arbitrary models of C (up to a fixed size): there is one for each map from projections to the entities of such a model that preserves the values of all terms, and it takes an entity to the image of its projection. See [[realizability-models-as-action-models|the proof]].

*A member of the group Realizability models without Transversal Choice, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Modalized Relational Choice, □Axiom of Infinity (type t), Second-Order Analytic Necessitism. Fails Necessity of Arithmetic, Transversal Choice.

The selector of [[realizability-two-stack-bottoms]] serves for the tables, and a selector of the other model for the projections, so Modalized Relational Choice holds necessarily. There are infinitely many propositions, necessarily, in both parts. The equivalence relation without a transversal used there can still be defined at type $t$. A real number structure would code enough partial maps to give a one-to-one map from one of the two copies of $\omega_2$ in the realizability model into the other, and there is none; so no real number structure is possible at any type. The arithmetical sentence on which the realizability model and the other model disagree says that a certain theory is consistent. It is true, but not necessary.

*Write-up: [two-stack-arithmetic](two-stack-arithmetic.html). Address: `two-stack-henkin-exits-construction-arithmetic#arithmetic`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Fails Axiom of Infinity (type e).

There is one individual. So the number one, which is a finite cardinality, holds of the property of being self-identical, and there are finitely many individuals.

*Address: `two-stack-henkin-exits-construction-arithmetic#one-individual-now`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-27.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual, both in the realizability model and in each of the one-world models that provide projections. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual, both in the realizability model and in each of the one-world models that provide projections. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Two stacks with a Henkin projection, 25 December 2026.
- **Astra via Kodsi, 26 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Mathematical Possibilism at a singleton individual domain, 26 December 2026.
- **Astra via Kodsi, 26 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Ordinal tickets and an arithmetic projection, 26 December 2026.
- **Fitelson, 23 Dec** — Branden Fitelson, with Claude Opus 5.6 (Anthropic) and GPT-6.3 Astra (OpenAI), the two-stack construction and the argument for Modalized Relational Choice, 23 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/two-stack-henkin-exits.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — Definition 3.1
- **Proof: [Relational Choice without Transversal Choice in C](https://github.com/fitelson/hom-isabelle/blob/ae95a56/Applications/relational-choice/reports/Relational_Choice_without_Transversal_Choice_in_C.pdf).** Branden Fitelson, with Claude Opus 5.6 (Anthropic) and GPT-6.3 Astra (OpenAI). Relational Choice without Transversal Choice in C. Note of 23 December 2026. — Theorem 1
- **Background: [Modalized Relational Choice without Transversal Choice in C](https://github.com/fitelson/hom-isabelle/blob/ae95a56/Applications/relational-choice/reports/Modalized_Relational_Choice_without_Transversal_Choice_in_C.pdf).** Branden Fitelson, with Claude Opus 5.6 (Anthropic) and GPT-6.3 Astra (OpenAI). Modalized Relational Choice without Transversal Choice in C. Note of 23 December 2026. — Theorem 2
