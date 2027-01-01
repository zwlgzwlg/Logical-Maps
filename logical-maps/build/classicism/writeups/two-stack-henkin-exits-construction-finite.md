# Two stacks with additional projections [finite terminal projections]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi.</p>

## Package

- **Relational Choice.** Every serial binary relation has a functional subrelation.
- **Modalized Relational Choice.** Every necessarily serial relation is entailed by a necessarily functional relation.
- **□Relational Choice.** Necessarily, every serial binary relation has a functional subrelation.
- **Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.
- **McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **¬ Transversal Choice.** Every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **¬ Transversal.** There is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.
- **¬ □Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ □Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.
- **¬ B for pure sentences.** The B instance for every closed sentence in the pure language.

## Definition

Start from [[realizability-two-stack-bottoms]]. A relational entity now has two parts: a table of truth tests, as there, and a further coordinate, its *projection*. The projection of a relational entity is a sequence of entities of the full one-world model on one individual, indexed by the natural numbers of the realizability model. There is one individual. Relational constants denote top.

Two entities are the same if necessarily their tables agree on related arguments and their projections agree at one of the two atoms of a four-element Boolean algebra in the realizability model. A proposition is necessary if its table is necessarily true and its projection is top there.

This is an [[action-model|action model]], with two kinds of arrow. Those of [[realizability-two-stack-bottoms]] that respect the choice of the atom lead from one realizability model to another. Others lead from there to arbitrary models of C (up to a fixed size): there is one for each map from projections to the entities of such a model that preserves the values of all terms, and it takes an entity to the image of its projection. See [[realizability-models-as-action-models|the proof]].

*A member of the group Realizability models without Transversal Choice, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Relational Choice. Fails Transversal Choice, Transversal.

A single auxiliary box still compares the names. This gives local choice and preserves the injection witnessing both transversal failures at propositional argument type.

*Write-up: [two-stack-henkin-exits](two-stack-henkin-exits.html). Address: `two-stack-henkin-exits-construction-finite#comparison`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds Modalized Relational Choice, □Relational Choice, Mathematical Possibilism. Fails □Axiom of Infinity (type t).

Choose the local graph by the two-stack selector and its projections by finite orders. Singleton projections supply an internal sequence of atoms, but at every terminal coordinate the scalar type is finite.

*Write-up: [two-stack-henkin-exits](two-stack-henkin-exits.html). Address: `two-stack-henkin-exits-construction-finite#finite`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Fails .2, □Potential Infinity (type t).

The projection of a sentence is the sequence of its truth values in the one-world models, and it is necessary only if this sequence is true everywhere. Let $p$ have a table true of everything and a projection true at the first of these models and false at the others. In a one-world model $\Box$ and $\Diamond$ make no difference, so $\Box p$, $\Diamond p$ and $p$ have the same projection. This is not bottom, so $\Box p$ is possible; and it is not top, so $\Diamond p$ is not necessary. So .2 fails for $p$. (Two distinct sequences given in the real universe remain distinct at each of the two atoms of the Boolean algebra.)

Potential Infinity (type $t$) is false in each one-world model, there being only two propositions: three is a finite cardinality and could not hold of any property of propositions. So its projection is not top, and it is not necessary.

*Address: `two-stack-henkin-exits-construction-finite#two-coordinates`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Arithmetic Necessitism, Second-Order Analytic Necessitism.

*Write-up: [proof-isolated-two-stack-words](proof-isolated-two-stack-words.html). By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-31.*

### Fails .2.

At a world $h$ in $p$ every later world is in $p$, so $\Box p$ holds there; at a world $h^{\prime}$ in $q$ every later world is in $q$ and so outside $p$, so $\Box\neg p$ holds there. So $\Diamond\Box p\land\Diamond\Box\neg p$ holds at the evaluation point, against .2. This is undirected-dot-two without fullness: in a full model the sets of worlds after two arrows with no common later world are such propositions.

*General argument `arguments/disjoint-persistent-dot-two`. It requires that Two nonempty propositions $p,q$ at the evaluation object are disjoint and persistent: $h\in p$ implies $m\circ h\in p$ for every arrow $m$ out of the target of $h$, and likewise for $q$. Here: The propositions $\Box p$ and $\Box\neg p$, for the following proposition $p$. A proposition with an unrestricted table whose projection is true at one of the one-world models and false at another. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual, both in the realizability model and in each of the one-world models that provide projections. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual, both in the realizability model and in each of the one-world models that provide projections. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Holds McKinsey.

Suppose $\Box\Diamond p$. At some world seen $p$ is necessary or impossible. It is not impossible, since $\Diamond p$ is true at every world seen. So $\Diamond\Box p$.

*General argument `arguments/propositions-settle-mckinsey`. It requires that For each proposition of the evaluation object, some world seen from the evaluation point is one at which it is necessary or impossible. This is so if some world sees only itself. (The model need not be an action model.) Where entities are compared up to a filter or on trees, worlds are counted as they count for necessity: a set of arrows that necessity disregards is left out. In a Boolean-valued model a world includes a generic filter. Here: A proposition is necessary or impossible at each one-world model of its projection. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails B for pure sentences.

Let $\varphi$ be the sentence. It is true, and at the world in question $\Box\neg\varphi$ is true, so $\Diamond\varphi$ is possibly false: $\varphi\land\neg\Box\Diamond\varphi$. This contradicts B for pure sentences. The argument fewer-propositions-after is the case in which $\varphi$ says that there are at least $n$ propositions.

*General argument `arguments/pure-truth-lost-pure-b`. It requires that Some closed pure sentence is true at the evaluation point, while at some world seen from there it is false for ever: false there and at every world seen from there. For example, there is exactly one individual at the evaluation object, and there are always several at some later object. (The model need not be an action model.) Here: There are at least three propositions; in each of the one-world models of the projection there are two. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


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
