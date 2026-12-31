# Two stacks with a return to the ground [tables compared at a point only, with an intermediate point]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi.</p>

## Package

- **Countable Boolean Completeness.** Every countable property of entities of a relational type has a least upper bound in that type, where a property is countable relative to a type $\sigma$ when it injects into the finite cardinalities of properties of type $\sigma$; one instance for each $\sigma$.
- **ND.** Distinct things of any type are necessarily distinct.
- **.3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **Functional Choice.** Every serial binary relation admits a selecting operation. Its output type is relational, as required by the type system.
- **Intensional Choice.** If a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **Transversal Choice.** Every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **Relational Choice.** Every serial binary relation has a functional subrelation.
- **Well-Ordering.** Every type, including e, is well-ordered by some relation.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ □Intensional Choice.** Necessarily, if a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

There is a starting point $A$ and a later point $B$ for each way of interpreting the realizability model of [[realizability-two-stack-bottoms]]. That model is first changed so that one program can run any given sequence of standard programs, choosing between them by a number, and the ordinals used in it are enlarged to match. One of the two atoms of its four-element Boolean algebra is also chosen.

At $B$ the individuals are the codes for bounded sets. A relational entity there consists of a table giving a truth test for each tuple of arguments, and an entity at $A$, its *starting value*. At $A$ there is one individual. A relational entity at $A$ consists of any set of tuples, which is its extension, and a table for $B$; going from $A$ to $B$ takes it to this table, with the entity itself as starting value. Two entities at $B$ are the same if their tables agree there on related arguments and their starting values are equal. There is also a point $C$ between $A$ and $B$, with a map to $B$ for each code $z$; codes of the same bounded set give the same map. A relational entity at $C$ consists of a table, a table for $B$ for each code, the same for codes of the same set, and a starting value. An entity at $A$ has a table for $C$ too, and its table for $B$ is the same whatever the code.

Constants of Σ denote the individual at $A$ and the top element of their types. Evaluation point: $A$. It is a model in the general sense, not an [[action-model|action model]].

*A member of the group Realizability models without Transversal Choice, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Countable Boolean Completeness.

A countable family at $A$, in the sense of the model, is really countable. The join of the family has the union of the extensions as its extension. In its table for $B$, the instruction that runs a sequence of programs combines the countably many proofs that members of the family entail a given upper bound into one.

*Write-up: [two-stack-ground-returns](two-stack-ground-returns.html). Address: `two-stack-ground-returns-construction-indexed#countable-joins`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Holds ND, .3.

Distinct entities at $A$ are distinct starting values, and remain so at every atom, so what they become at later points is distinct. So for $p$ other than $\top$, $\Box p$ is necessarily false, and $\Box(\Box p\to q)$. If $p$ and $q$ are both $\top$ then $\Box q\to p$ is necessary.

*Write-up: [two-stack-ground-returns](two-stack-ground-returns.html). Address: `two-stack-ground-returns-construction-indexed#distinct-values-remain-distinct`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Holds Possible Infinity (type e). Fails Axiom of Infinity (type e).

There is one individual at $A$. At $B$ the individuals are the codes for bounded sets. A one-to-one map from the set of codes into itself that misses some code gives a relation at $B$, since every definable relation on the individuals there is the extension of an entity. So no finite cardinality holds of the property of being self-identical there.

*Write-up: [two-stack-ground-returns](two-stack-ground-returns.html). Address: `two-stack-ground-returns-construction-indexed#individuals-at-later-points`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-27.*

### Holds Functional Choice.

For any function on entities at $A$, take the entity whose table for $B$ applies to each argument the table of the value that the function has at the argument's starting value. Its value at each entity at $A$ is exactly the prescribed one.

*Write-up: [two-stack-ground-returns](two-stack-ground-returns.html). Address: `two-stack-ground-returns-construction-indexed#whole-tag`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Holds Intensional Choice. Fails □Intensional Choice.

A property at $A$ has the same table for $B$ whatever the code, so the previous argument still applies to it. But at $C$ there is a property whose instances, after the map for $z$, are the codes for the same bounded set as $z$. It necessarily has an instance. A property with necessarily exactly one of its instances would choose one code for each bounded set.

*Write-up: [two-stack-ground-returns](two-stack-ground-returns.html). Address: `two-stack-ground-returns-construction-indexed#all-classes`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Holds Transversal Choice, Relational Choice, Well-Ordering.

Let $M$ be the universe of the condition; it satisfies Choice, and the domains at the evaluation object are sets in it. Transversal Choice: the extension of an equivalence relation on a type is a set in $M$, so $M$ has a set with exactly one member in each class. That set is the extension of some property, and this property is a transversal. Relational Choice: the extension of a serial relation is a set in $M$ in which every input has an output, so $M$ has a subset of it that is a function defined on every input, and this is the extension of some relation. Well-Ordering: $M$ has a well-order of the domain of the type, and this is the extension of some relation $R$; the extension of any property is a set in $M$, so it has an $R$-least member if it is not empty. None of the three principles contains a modal operator, so extensions at the evaluation object are all that matters. The identity in the definition of a functional relation is genuine identity there: singletons are extensions, so distinct entities at the evaluation object differ in some property. In a Boolean-valued universe these are theorems of set theory about the sets of that universe, so they have value one. In an ultraproduct the principles hold because they hold in each factor.

*General argument `arguments/choice-full-actual-extensions`. It requires that At the evaluation object every set of tuples from the domains there is the extension of some entity there. More generally, the sets may be taken in a universe $M$ that satisfies Zermelo set theory with Choice (the universe of sets, a set model of the theory, or a forcing extension read through names or Boolean values): the domains are then sets of $M$, and the extensions of the relational entities are exactly the sets of tuples in $M$. If the model is an ultraproduct or is obtained by compactness, this is required of each factor. (Unlike extensionally-full, the model need not be an action model.) Here: An entity at $A$ may have any set of tuples of entities at $A$ as its extension. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Infinity Schema (type e), Axiom of Infinity (type e).

Let there be $n$ individuals at the evaluation object. The instance of the Infinity schema at type $e$ that asks for $n+1$ individuals, any two of them distinct, is false there: an individual is identical to itself, so individuals that are distinct in the sense of the object language are different members of the domain. The Axiom of Infinity at type $e$ implies every instance of the schema in C ([[axiom-of-infinity-e-implies-infinity-e]]), so it is false too. Nothing is assumed about the relational domains or about later objects, where there may be infinitely many individuals.

*General argument `arguments/infinity-fails-with-finitely-many-actual-individuals`. It requires that There are finitely many individuals at the evaluation object. (Later objects may have more.) Here: At $A$ there is one individual. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Astra via Kodsi, 26 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Two stacks with a return to the ground, 26 December 2026.
- **Fitelson, 23 Dec** — Branden Fitelson, with Claude Opus 5.6 (Anthropic) and GPT-6.3 Astra (OpenAI), the two-stack construction and the obstruction to a definable transversal, 23 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/two-stack-ground-returns.yaml</code></p>

## Paper references

- **Background: [Relational Choice without Transversal Choice in C](https://github.com/fitelson/hom-isabelle/blob/ae95a56/Applications/relational-choice/reports/Relational_Choice_without_Transversal_Choice_in_C.pdf).** Branden Fitelson, with Claude Opus 5.6 (Anthropic) and GPT-6.3 Astra (OpenAI). Relational Choice without Transversal Choice in C. Note of 23 December 2026. — Theorem 1
- **Background: [Modalized Relational Choice without Transversal Choice in C](https://github.com/fitelson/hom-isabelle/blob/ae95a56/Applications/relational-choice/reports/Modalized_Relational_Choice_without_Transversal_Choice_in_C.pdf).** Branden Fitelson, with Claude Opus 5.6 (Anthropic) and GPT-6.3 Astra (OpenAI). Modalized Relational Choice without Transversal Choice in C. Note of 23 December 2026. — Theorem 2
