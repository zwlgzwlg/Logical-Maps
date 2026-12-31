# Hidden real coordinates [words]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical check of the paired terminal settings, including support, the finite and arithmetic tests and the two-hat calculation, 26 December 2026.</p>

## Package

- **Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.
- **Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **Logical Necessity.** The Logical Necessity schema: necessity at distinct matching constants is equivalent to universal truth of the pure-formula. Preserve the side conditions of Witnessed Possibility.
- **□Self-atoms are atoms.** Necessarily, at each relational type, every self-atom is an atom.
- **□Self-atoms are strong atoms.** Necessarily, at each relational type, every self-atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **¬ Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **¬ Self-Atomicity (type t).** Every possible proposition is entailed by a self-atom: a possible proposition that necessarily, if true, is an atom, that is, one that entails that it is the actual world.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.

## Definition

The construction uses the Boolean algebra of [[paired-cuts-with-hidden-real-coordinates]]. Extensions have values in the complete Boolean algebra $B$ of the forcing that adds a map $\pi$ from a set $A$ of labels to a set $J$ and a real $c_j$ for each $j\in J$, both sets having size $\aleph_1$. An entity must be invariant under all permutations of $J$, and have a countable [[external-support|support]] in $A$. There is one individual at every world.

There is one object. Its arrows are the finite words over a large alphabet, which compose by concatenation, and the pairs $(w,a_n)$ of a word and a natural number; prefixing a word acts on the word, and $(w,a_n)$ followed by $(v,a_m)$ or by $v$ is $(wv,a_n)$. An entity has an extension at each arrow, and at the arrows $(w,a_n)$ it must be invariant under all permutations of $A$ too. Two entities are the same if they agree at every word and, for almost all $n$ in the sense of a fixed free ultrafilter, at all the arrows $(w,a_n)$. For each pure condition on the constants of Σ that some entities could satisfy, one letter is chosen, and at the words that begin with it the constants are what some such entities are at the rest of the word. Evaluate at the empty word. This is a [[large-set-model|large-set model]], not literally an [[action-model|action model]].

*A member of the group Cuts with a fresh point, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Second-Order Analytic Necessitism.

Suppose there is a real number structure. Swapping labels that $\pi$ sends to the same places does not affect its numbers and reals, so they all have the support of the structure. But a label outside that support gives a set of numbers that no entity with that support can represent. Nor is a real number structure possible at the exits.

*Write-up: [hidden-real-coordinates](hidden-real-coordinates.html). Address: `hidden-real-coordinates-construction-words#fresh-label`. By GPT-6.3 Astra (OpenAI) in separate sessions, prompted by Daniel Kodsi, 2026-12-26.*

### Holds Mathematical Possibilism.

As there is one individual, there are only finitely many inexact ordinals. Every infinite property has a countably infinite one entailing it, by the swaps of labels, so only finite Boolean algebras can be small. There are infinitely many atoms, one for each finite exit or one for each word $w$, true at the arrows $(w,a_n)$ only. So each finite Boolean algebra is represented by the propositions that entail some proposition.

*Write-up: [hidden-real-coordinates](hidden-real-coordinates.html). Address: `hidden-real-coordinates-construction-words#finite-intervals`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Holds Logical Necessity. Fails Arithmetic Necessitism.

Each pure condition that the constants could satisfy is satisfied by them at the words that begin with its own letter. The numbers of type $t$ necessarily do not run out. The property that holds of everything except the $n$th number at $a_n$ necessarily holds of each number, since only one $n$ is an exception; but it is not entailed by the property of being a number. So that property is not rigid.

*Write-up: [hidden-real-coordinates](hidden-real-coordinates.html). Address: `hidden-real-coordinates-construction-words#obligatory-words`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Holds □Self-atoms are atoms, □Self-atoms are strong atoms. Fails Self-Atomicity (type t).

A self-atom of any relational type at an object $W$ is instantiated at some arrow $k$ out of $W$, and its transport along $k$ is an atom at $k$’s target instantiated at the identity there. The existential projection of an atom $I$ of a relational type, the proposition $\exists\bar x\, .\,I\bar x$, is an atom of type $t$: it is in the domain, it is not bottom, and for any proposition $p$ the entity $I\land\lambda\bar x\, .\,p$ lies below the atom $I$, so is $I$ or bottom, which puts $p$ above the projection or disjoint from it. So the projection is a true atom at $k$’s target, which the condition excludes. Hence no reachable object has a self-atom, and Self-atoms are atoms and Self-atoms are strong atoms hold vacuously at every type and every reachable object, while Self-Atomicity (type t) fails at the evaluation point, the top proposition having no self-atom below it.

*General argument `arguments/no-actuality-no-self-atoms`. It requires that Actuality fails at the identity of every object reachable from the evaluation point: no atom of the domain of propositions there contains that identity. In a one-object model this is the failure of Actuality at the evaluation point, Actuality being a closed sentence. Here: Every closed pure sentence that is true here is necessary, and Actuality is a closed pure sentence and false here, so it is false at every world. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, 25 October 2026.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at each world, and identity is literal, with values zero and one. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at each world, and identity is literal, with values zero and one. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*


## Sources

- **Astra via Kodsi, 26 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Hidden real coordinates, 26 December 2026.
- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Paired cuts with hidden real coordinates, 25 December 2026.
- **Astra via Kodsi, 26 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Combined terminal settings, 26 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/hidden-real-coordinates.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
