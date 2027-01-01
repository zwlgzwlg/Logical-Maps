# Exact returns with a linearly ordered future [one uncountable block]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; checked by Original construction (Exact returns with a linearly ordered future). GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026, Original construction (Ordered returns with one uncountable block). GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **Vanishing Actuality.** There is an actual-world proposition that is, necessarily, impossible if false: a true proposition that entails every true proposition and that is true at every world from which it is possible.
- **Boolean Completeness.** Every property of entities of a relational type has a greatest lower bound in that type.
- **Strong Atomicity.** At each relational type, every possible entity (one distinct from bottom) is entailed by a strong atom: a possible entity that necessarily entails every entity of the type or its negation. The right-to-left direction is a theorem of C; the principle records the substantive direction.
- **□Countable Boolean Completeness.** Necessarily, every countable property of entities of a relational type has a least upper bound in that type, with countability relative to a type $\sigma$ as in Countable Boolean Completeness; one instance for each $\sigma$.
- **B for sentences of Σ.** The B instance for every closed sentence of the language of the fixed signature Sigma.
- **□.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **□Atoms are strong atoms.** Necessarily, at each relational type, every atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **BF.** The Barcan Formula at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **¬ Rigid Power.** If a relation is rigid, so is the property of being a rigid relation that entails it.
- **¬ □Inextensible Comprehension.** Necessarily, every relation, including a proposition, is coextensive with an inextensible one.
- **¬ □Boolean Completeness (type t).** Necessarily, every property of propositions has a greatest lower bound.
- **¬ □Atomicity (type t).** Necessarily, every non-bottom proposition has an atom below it.
- **¬ Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.

## Definition

A relational entity at $K_i$ consists of an extension (a set of tuples of entities of the stage) at each $K_m$ with $i\le m<\kappa$, and an extension at $H$; its actual extension is the one at $K_i$. An entity at $H$ consists of an actual extension and a sequence of extensions at the $K_i$ for $i<\kappa$, two sequences being identified when they agree from some index on. In the version with a parent stage $R$, an entity of any stage of the block also contains an $R$-entity, its *parent*, which no move within the block changes and which the [[loops-and-returns|return]] to $R$ gives back. One can move from $K_i$ to any later $K_m$ and to $H$, forgetting the earlier extensions, and from $H$ to $K_i$ for all large enough $i$, reading the sequence from $i$ on. Relational constants denote top. This structure, evaluated as it stands, is a [[large-set-model|large-set model]], not an [[action-model|action model]]. Here $\kappa=\omega_1$, and there is no parent. The individuals are the natural numbers, unaffected by all moves. The model is evaluated at $K_0$. Individual constants denote one fixed number.

*A member of the group Roots that most moves leave unchanged, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Axiom of Infinity (type e), Vanishing Actuality, Boolean Completeness, Strong Atomicity. Fails Rigid Power.

Read a constant countably infinite field and all its subsets. Their distinct rigid copies exceed the common bound at the forecast. The exact initial suffix has full products of extension sets.

*Write-up: [one-uncountable-block](one-uncountable-block.html). Address: `ordered-returns-blocks-single#construction`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.*

### Holds □Countable Boolean Completeness.

Entities of $H$ are compared from some index on, and any countable set of countable ordinals has an upper bound below $\omega_1$. So countably many facts, each of which holds at $K_i$ for all large enough $i$, hold together at $K_i$ for all large enough $i$. For a countable family of relations at $H$, take the union of representatives at every $K_i$. An upper bound is above each member from some index on, hence above all from one index on, so this union is the least upper bound. At $K_i$ unions can be taken stage by stage.

*Address: `ordered-returns-blocks-single#settling-of-countable-families`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails □Inextensible Comprehension, □Boolean Completeness (type t), □Atomicity (type t).

Divide the countable ordinals into $\aleph_1$ disjoint unbounded sets, and let $x_\alpha$, for $\alpha<\omega_1$, be the proposition of $H$ true at $K_i$ for $i$ in the $\alpha$th set, and false at $H$. No two of them agree from any index on. Suppose a property $F$ of $H$ has just the $x_\alpha$ in its extension and is inextensible. For all large $i$ the image of $F$ at $K_i$ is weakly inextensible. So for each $\alpha$ it has an instance there that becomes $x_\alpha$ on moving to $H$; otherwise the property that leaves out just $x_\alpha$ at $H$ would necessarily hold of all its instances without being entailed by it. Choose strictly increasing indices $i_\alpha$ and such instances $b_\alpha$ at $K_{i_\alpha}$, and take the property of $H$ that leaves out just $b_\alpha$ at each $K_{i_\alpha}$. A proposition of $H$ whose image at $K_{i_\alpha}$ is $b_\alpha$ is $x_\alpha$ itself. So each $x_\alpha$ is left out at one index only and necessarily has this property, but $F$ does not entail it. This is a contradiction. Further, if $z$ is an upper bound of the $x_\alpha$, choose for each $\alpha$ an index in the $\alpha$th set at which $z$ is true, all these being different and unbounded, and make $z$ false at them. The result is a smaller upper bound. So the $x_\alpha$ have no least upper bound. Finally, any proposition false at $H$ and true at unboundedly many $K_i$ is the union of two such propositions, so no atom entails it.

*Address: `ordered-returns-blocks-single#uncountable-families-at-the-limit`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Analytic Necessitism.

The numbers and the reals of a rigid real number structure would be necessarily distinct, and there would be at least $\aleph_1$ reals. After the move to $H$ their images $x_\alpha$, for $\alpha<\omega_1$, would differ at every later stage. Choose strictly increasing indices $i_\alpha$ such that the property of being a real holds of the image of $x_\alpha$ at $K_{i_\alpha}$, and leave out that image there. No entity of $H$ agrees with $x_\alpha$ at $K_{i_\alpha}$ for two different $\alpha$. So the property obtained necessarily holds of every real of $H$, and is not entailed by the property of being a real, which is therefore not inextensible.

*Address: `ordered-returns-blocks-single#no-rigid-continuum`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds B for sentences of Σ.

All the stages $K_i$ are isomorphic, since the countable ordinals from $i$ on are ordered like all the countable ordinals, and the constants denote the corresponding entities at each. So a sentence without variables free that is true at $K_0$ is true at every $K_i$. From every stage, $H$ included, one can move to some $K_i$. So the sentence is necessarily possible.

*Address: `ordered-returns-blocks-single#returning-to-similar-stages`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □.3, Modal Well-Ordering.

In a single block compare observations by the suffix order, and across blocks by parent returns. Repeat a fixed well-order for each target.

*Write-up: [ordered-returns](ordered-returns.html). Address: `ordered-returns-blocks-single#suffixes`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds □Atoms are strong atoms.

*Write-up: [proof-cantor-family-of-retractions](proof-cantor-family-of-retractions.html). By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-31.*

### Holds BF.

Suppose that everything at the evaluation point necessarily has the property $X$. Let $a$ be an entity at a stage that can be reached from there. It is what some entity of the evaluation point becomes there, and so it has $X$. So necessarily everything has $X$.

*Write-up: [return-forest](return-forest.html). From the group *Roots that most moves leave unchanged*, shared argument `forests-returning-to-a-root#lifting-local-arguments`. It requires that At every observation that can be made from the evaluation point, that is, at every stage reached by a sequence of moves, each entity of any type is what some entity of the evaluation point becomes there. Here: Extensions at an initial part of the line can be added to any later part of a table, and any sequence of extensions that represents an entity of $H$ can be used as part of a table. With repeated blocks, use the required part at the time in question, and before that entries that do not matter. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Holds □Countable Boolean Completeness.

Let $F$ be a countable property of entities of a relational type at a reachable object. Its instances are mapped one to one into the finite cardinalities of some type. These are the numerals, so $F$ has at most countably many instances. By the condition they have a least upper bound in the domain. (Choice is used in models where the union is admitted because a pin or bound has been chosen for each member.)

*General argument `arguments/countable-joins-everywhere`. It requires that At every reachable object the finite cardinalities of each type are exactly the numerals, as when some property in the domain has the numerals as its actual extension; and any countable set of entities of a relational type in the domain has a least upper bound there, as when entailment is inclusion of extensions at every arrow and the arrow-by-arrow union of countably many admitted entities is admitted. Here: Here $\kappa=\omega_1$. At $K_i$ extensions are arbitrary at every later stage. At $H$ they are arbitrary sequences taken up to agreement from some countable index on. For countably many sequences choose representatives; the least upper bound is the class of their union index by index, since, if a class has each member below it from some index on, then it has them all below it from the supremum of these countably many indices on. Actual extensions are arbitrary, so the numerals are the extension of a property. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Axiom of Infinity (type t).

As for individuals (necessary-axiom-of-infinity-individuals), at type $t$. At the identity arrow of each reachable object $v$, with $\Phi$ of type $(tt)t$ holding there of exactly the properties of propositions with finite extension, $\lambda Y^{(tt)t}\, .\,\forall X^{tt}\, .\,YX\to\Phi X$ is in the domain, holds of $\mathbf 0_t$, and passes to successors, identity at $t$ being literal at $1_v$; so every finite cardinality holds only of properties with finite extension, and none holds of the universal property of propositions, whose extension is the infinite set of propositions at $v$. So the Axiom of Infinity at type $t$ holds at every reachable object, and its necessitation at the evaluation point.

*General argument `arguments/necessary-axiom-of-infinity-propositions`. It requires that At every object $v$ reachable from the evaluation point, and for $\sigma=e$ and $\sigma=t$: identity at type $\sigma$ is literal at the identity arrow of $v$, and some entity of type $(\sigma t)t$ in the domain at $v$ holds, at the identity arrow of $v$, of exactly those entities of type $\sigma t$ in the domain there whose extension at that arrow is finite. Extensional fullness at every object gives this, and so does codomain-intensions, the intension with value $S_U$ at every arrow into $U$ being in the domain for any sets $S_U$. Here: At every stage every set of tuples is the actual extension of some entity, and identity is literal. It requires that There are infinitely many propositions at every object reachable from the evaluation point. Here: The extensions at the stages $K_m$ with $m\geq i$ are independent, which gives infinitely many propositions at $K_i$. At $H$ there are infinitely many sequences of truth values no two of which agree from some index on. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails McKinsey.

Every world sees a $p$-world and a $\neg p$-world, so $\Box\Diamond p\land\Box\Diamond\neg p$ holds, against McKinsey. This is split-by-a-point-mckinsey for a split proposition of any kind.

*General argument `arguments/split-proposition-mckinsey`. It requires that Some proposition $p$ at the evaluation object is split: after every arrow out of the evaluation object there are a later arrow in $p$ and a later arrow outside it. Here: Write each countable ordinal as $\lambda+n$ with $\lambda$ zero or a limit and $n$ finite. Take the proposition true at $K_{\lambda+n}$ when $n$ is even, and false at $H$. From every $K_i$, and from $H$, one can move to later $K_m$ of both kinds. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*


## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.
- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, One uncountable block, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/ordered-returns.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
