# Forests returning to a root [symmetric]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026, GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent checks of the order and exit variants, 25 December 2026.</p>

## Package

- **□Finite Inextensibility.** Necessarily, every inextensible relation, including a proposition, is finite.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **Atomlessness.** Atomlessness in the displayed closed propositional formulation.
- **B for sentences of Σ.** The B instance for every closed sentence of the language of the fixed signature Sigma.
- **Truths are two-hat necessary.** Every truth is two-hat necessary.
- **BF.** The Barcan Formula at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Finite Weak Rigidity.** Every weakly rigid relation, including a proposition, is finite.
- **¬ Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **¬ Boolean Completeness (type t).** Every property of propositions has a greatest lower bound.
- **¬ □BF (type t).** Necessarily, if every proposition necessarily has a property, then necessarily every proposition has it.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ Weakly Inextensible Comprehension.** Every relation, including a proposition, is coextensive with a weakly inextensible one.
- **¬ Irrecoverability.** Every truth could be true in such a way that, once it has been given up, it can be regained only at worlds from which everything now true is still possible.
- **¬ Two-hat necessities are ND-necessary.** Whatever is two-hat necessary is ND-necessary: the distinctness-preserving modality agrees with its hat.
- **¬ Self-atoms are atoms (type t).** Every self-atom is an atom.
- **¬ Functional Choice.** Every serial binary relation admits a selecting operation. Its output type is relational, as required by the type system.
- **¬ Transversal.** There is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.
- **¬ Relational Choice.** Every serial binary relation has a functional subrelation.
- **¬ Intensional Choice.** If a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **¬ Countable Boolean Completeness (type t).** Every countable property of propositions has a least upper bound, where a property is countable relative to a type $\sigma$ when it injects into the finite cardinalities of properties of type $\sigma$; one instance for each $\sigma$.
- **¬ □Countable Boolean Completeness (type t).** Necessarily, every countable property of propositions has a least upper bound, with countability relative to a type $\sigma$ as in Countable Boolean Completeness (type t); one instance for each $\sigma$.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

The basic construction, which each version uses or varies, is this. There is one individual. The [[core-and-stages|stages]] have heights 0, 1, 2, …; the *root* is the stage of height 0, and the model is evaluated there. A relational entity $x$ at the root is a table. It gives a set of tuples of root entities for each finite word $w$ of countable ordinals; and, for each $w$, each countable ordinal $i$ and each finite sequence $s$ of natural numbers, possibly empty, a set of tuples of entities of height $1+|s|$. The entry at the empty word is the actual extension. Write $x_w$ for the part of the table from $w$ on. It is required that, for every $w$, $x_{wi}=x_w$ for all but countably many $i$. A relational entity of positive height has an actual extension, a *forecast* and a predecessor of the next lower height. A forecast assigns extensions of the appropriate heights to nonempty finite sequences of natural numbers; two are identified when they agree at every nonempty member of some tree of sequences in which each member has all but finitely many of its one-step continuations.

The root has a loop for each countable ordinal $i$, taking $x$ to $x_i$, and an [[roots-and-entrances|entrance]] for each $i$ and $s$, which leads to height $1+|s|$: it puts on top of $x_i$ the layers that the table gives at $i$ and the successive initial segments of $s$. From a positive height a [[loops-and-returns|return]] gives the predecessor, and entrances add layers as in [[reduced-power-stack]]. A proposition is necessary at the root when it is true after all finite sequences of loops, with or without a further entrance: that is, when every entry of its table is full. This structure, evaluated as it stands, is a [[large-set-model|large-set model]], not an [[action-model|action model]].

The countable ordinals $i$ are replaced by pairs $(b,d)$, where $b$ ranges over the lexicographic order $\omega_1\times\mathbb Q$ and $d$ is 0 or 1; the pairs $(b,0)$ and $(b,1)$ form a [[markers-and-doublets|doublet]]. The symmetries are the order automorphisms of $\omega_1\times\mathbb Q$ and the *flips*, each of which exchanges the members of one doublet. An entity is admitted when it has a countable support ([[external-support]]) and, at every word $w$ and every $b$, the part of its table beginning with $w(c,d)$ is unchanged by the flip at $b$ for all $c$ in some interval just above $b$. Relational constants denote top.

*A member of the group Roots that most moves leave unchanged, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Finite Inextensibility, □Axiom of Infinity (type t), Necessity of Second-Order Analysis, Atomlessness, B for sentences of Σ, Truths are two-hat necessary. Fails Possible Infinity (type e), Finite Weak Rigidity, Analytic Necessitism, Boolean Completeness (type t), □BF (type t), McKinsey, .2, Weakly Inextensible Comprehension, Irrecoverability, Two-hat necessities are ND-necessary, Self-atoms are atoms (type t), Functional Choice.

In the stack, omitting one tuple after each entrance shows that inextensible relations are finite. For a given entity of the root there is an entrance after which the return gives back that entity unchanged; so its inextensible relations are finite too.

*Write-up: [return-forest](return-forest.html). Address: `return-forest-domains-symmetric#shared-construction`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.*

### Fails Transversal, Relational Choice, Intensional Choice, Countable Boolean Completeness (type t).

For $c>b$ and $d=0,1$ let $q_{c,b,d}$ be the proposition true just at the first height after leaving the root by the label $(b,d)$, only labels above $c$ having been used before. The part of any entity after a label $(j,0)$, for $j$ just above $b$, is unchanged by the flip at $b$. (1) Suppose names were assigned to extensions, one to each, and let $z$ be the name of the set of all $q_{c,b,0}$ with $c>b$, for some $b$ outside the support of the assignment. Then $z$ is fixed by all automorphisms of the order that fix everything up to $b$. A high label $(j,0)$ leaves $z$ unchanged, and moving $j$ by such an automorphism, so does one just above $b$. So $z$ is unchanged by the flip at $b$, but its extension is not. This refutes Transversal. (2) Consider the property whose extension after every word of labels is $\{q_{c,b,0},q_{c,b,1}\}$ and whose extension at positive heights is $\{\top\}$. It necessarily has an instance. A property selecting one instance necessarily would, after a label just above $b$, be unchanged by the flip at $b$, which exchanges the two. This refutes Intensional Choice, and choosing for all such properties at once is impossible for the same reason, which refutes Relational Choice. (3) Let $c_n$ decrease to $b$, and let $z$ be an upper bound of the propositions $q_{c_n,b,0}$. For some $j>b$ the part of $z$ after $(j,0)$ is unchanged by the flip at $b$. With $c_n<j$, $z$ is true after $(j,0)$ followed by leaving through $(b,0)$, and so also when leaving through $(b,1)$. Making $z$ false whenever a label at $j$ was used and the root was then left through $(b,1)$ with only labels above $c_n$ used before gives a smaller upper bound. This refutes Countable Boolean Completeness at type $t$.

*Write-up: [return-forest](return-forest.html). Address: `return-forest-domains-symmetric#case-symmetric`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.*

### Holds BF.

Suppose that everything at the evaluation point necessarily has the property $X$. Let $a$ be an entity at a stage that can be reached from there. It is what some entity of the evaluation point becomes there, and so it has $X$. So necessarily everything has $X$.

*Write-up: [return-forest](return-forest.html). From the group *Roots that most moves leave unchanged*, shared argument `forests-returning-to-a-root#lifting-local-arguments`. It requires that At every observation that can be made from the evaluation point, that is, at every stage reached by a sequence of moves, each entity of any type is what some entity of the evaluation point becomes there. Here: To obtain a given entity after the loop $i$, or after the entrance for $i$ and $s$, use a table that has the required part after the first occurrence of $i$ in a word, and is unchanged by all other loops. For the entrance also prescribe the extensions at the initial segments of $s$, one after another; this changes each forecast concerned beyond a single entrance only, so not as an entity. In the symmetric version the table has a countable support, and the condition on flips can be met below and above the index of $i$. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Fails □Countable Boolean Completeness (type t).

At the object given by the condition, Countable Boolean Completeness fails at type $t$, so it is not necessary there or at the evaluation point. Let $F$ be the property whose actual extension is $\{p_0,p_1,\dots\}$. The relation given with it maps its instances one to one into the numerals, so $F$ is countable. Let $z$ be any upper bound of $F$, that is, a proposition entailed by every $p_n$, and let $r$ be a proposition compatible with $z$ and incompatible with every $p_n$. Then every $p_n$ entails $z\wedge\neg r$, which is therefore an upper bound; and $z$ does not entail it, since $z$ is compatible with $r$. So no upper bound is least.

*General argument `arguments/countable-family-without-join-somewhere`. It requires that At some object reachable from the evaluation point there are pairwise distinct propositions $p_0,p_1,\dots$ such that every proposition there entailed by all of them is compatible with some proposition $r$ that is incompatible with each of them. Some property in the domain has $\{p_0,p_1,\dots\}$ as its actual extension, and some relation in the domain has as its actual extension a pairing of these propositions with numerals of some type, different propositions being paired with different numerals. In a model that compares tables along a filter or trees, a reachable object is the target of some entrance in every set of entrances belonging to the filter. Here: Divide the numbers $n$ of the entrances from a stage of height 1 (forecasts there are compared as in [[reduced-power-stack]]) into infinitely many infinite sets $D_0,D_1,\dots$, and let $p_k$ be true immediately after those numbered by members of $D_k$ and false elsewhere. A proposition $z$ entailed by every $p_k$ is true after all but finitely many of those in each $D_k$; choose the least such $d_k$ in each $D_k$ and let $r$ be true immediately after those numbered $d_0,d_1,\dots$. Then $r$ is compatible with $z$, and is incompatible with $p_k$, since they overlap at one number only and tables that agree at all but finitely many numbers are identified. They are false after longer sequences of entrances, and their predecessors, with any further components these have, are false. In the version `unpaired` the maps $h$ make no difference to them. In the versions with symmetries they are unchanged by them. The symmetries and the restrictions on tables do not affect these propositions, so the property that holds of just the $p$'s, and the pairing with numerals, continued unchanged wherever those restrictions require, are admitted. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Finite Inextensibility.

Let $F$ be an inextensible relation at an object $V$ that can be reached, and take $a$, $r$ and $U$ as the condition provides. It is necessary that $F$ is inextensible, so $F$ is inextensible after $a$, and there it has finitely many instances $c_1,\dots,c_m$. Each of these necessarily is $c_1$ or … or $c_m$. Since $F$ is weakly inextensible at $U$, it is necessary at $U$ that whatever has $F$ is $c_1$ or … or $c_m$. So after the return whatever has $F$ is $rc_1$ or … or $rc_m$. But after the return $F$ is the original relation at $V$, which therefore has at most $m$ instances and is [[finite-relations|finite]]. Since $V$ was any object that can be reached, Finite Inextensibility is necessary.

*General argument `arguments/finite-inextensibility-by-a-returned-move-everywhere`. It requires that For every object $V$ that can be reached from the evaluation object and every inextensible relation $F$ at $V$, there are a move $a$ from $V$ to some object $U$ (possibly the identity) and a return $r$ from $U$ to $V$ such that $r$ after $a$ takes $F$ back to $F$, what is necessary at $V$ is true after $a$, what is necessary at $U$ is true after $r$, and at $U$ every inextensible relation has finitely many instances. The moves $a$ and $r$ may depend on $F$. Here: From the root (either root, if there are two) choose a label that leaves $F$ unchanged, as all but countably many of the labels do, or, over a saturated order, all those above some bound; the entrance to height 1 at that label is undone by the return. At positive heights take the identity: inextensible relations are finite there, by the omission of one tuple at each entrance of the forecast. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at every stage, and in the version with arithmetic exits also in the further models. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at every stage, and in the version with arithmetic exits also in the further models. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.
- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, countable joins and return forests with exits, 25 December 2026.
- **Codex via Kodsi, 30 Dec** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, applications to the two exit versions, 30 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/return-forest.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
