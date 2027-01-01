# Cohen classes on profiles with returns [return after every departure]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review of the priority version without exits, 24 December 2026.</p>

## Package

- **Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.
- **Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **ND.** Distinct things of any type are necessarily distinct.
- **Finite Inextensibility.** Every inextensible relation, including a proposition, is finite.
- **Finite Weak Rigidity.** Every weakly rigid relation, including a proposition, is finite.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **□Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.
- **Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **B for pure sentences.** The B instance for every closed sentence in the pure language.
- **□.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **□Atomlessness.** Necessarily, every possible proposition has a possible proposition strictly below it.
- **□Atoms are self-atoms.** Necessarily, at each relational type, every atom is a self-atom: necessarily, if it is instantiated, it is an atom.
- **□Atoms are strong atoms.** Necessarily, at each relational type, every atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **□Self-atoms are atoms.** Necessarily, at each relational type, every self-atom is an atom.
- **□Self-atoms are strong atoms.** Necessarily, at each relational type, every self-atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **¬ Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **¬ BF (type t).** If every proposition necessarily has a property, then necessarily every proposition has it.
- **¬ Converse Witnessed Possibility.** The converse of Witnessed Possibility, with precisely the same formula, type and constant side conditions.
- **¬ Transversal Choice.** Every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **¬ Countable Boolean Completeness (type t).** Every countable property of propositions has a least upper bound, where a property is countable relative to a type $\sigma$ when it injects into the finite cardinalities of properties of type $\sigma$; one instance for each $\sigma$.
- **¬ Intensional Choice.** If a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **¬ Self-Atomicity (type t).** Every possible proposition is entailed by a self-atom: a possible proposition that necessarily, if true, is an atom, that is, one that entails that it is the actual world.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.
- **¬ Relational Choice.** Every serial binary relation has a functional subrelation.

## Definition

There are two objects, a base object $o$ and a *satellite* $s$. Infinitely many letters $h_0,h_1,\dots$ lead from $o$ to $s$, and one letter $r$ leads from $s$ back to $o$. An entity at $s$ is a pair consisting of a table there and an entity at $o$, to which $r$ carries it. An entity at $o$ consists of a table there and a table at $s$ for each $h_n$, two such being identified when their tables at $o$ are the same and their tables at $s$ are the same for all but finitely many $n$. An entity of $o$ is carried by $h_n$ to its $n$-th table paired with itself, so $h_n$ followed by $r$ is the identity. There is one individual, and relational constants denote the top element of their type.

**The Boolean values.** Every version is built in a countable transitive model $M$ of enough of ZFC. Let $A$ be the first uncountable ordinal of $M$; its members are called *labels*. A generic filter partitions $A$ into classes and assigns a new real to each class. A forcing condition specifies the partition on a countable set of labels and finitely many bits of the reals. The Boolean values used are those that depend on countably many labels: they are fixed by every permutation of $A$ that fixes each of those labels. Call an entity *supported* if it is unchanged, in the same sense, by the permutations that fix each member of some countable set of labels.

**The worlds.** The worlds are finite [[words-and-coefficients|words]], with the empty word as base point; an arrow adds further letters to a word. A relational entity assigns to each word a table giving every tuple of arguments a Boolean value, and must be supported and obey the rules stated in the setting. Two entities are identified if they agree on a *broad* set of words: one which contains the empty word and, with each word it contains, that word's continuations by every letter, except that it may omit finitely many of the letters in each infinite family $H_{i,0},H_{i,1},\dots$. So a claim is necessary if it has Boolean value one throughout some broad set of words.

A generic filter turns the Boolean values at the empty word into truth values. Because entities that agree on a broad set are identified, a single letter $H_{i,n}$ does not act on them, so this is a [[large-set-model|large-set model]], not literally an [[action-model|action model]].

*A member of the group Moves that a matching return undoes, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Second-Order Analytic Necessitism, Analytic Necessitism.

The common support of a supposed real structure would support all its real codes. A fresh class supplies a number property whose trace is outside the restricted extension. The proof works also in the satellite and both additional exits.

*Write-up: [cohen-classes-on-priority-profiles](cohen-classes-on-priority-profiles.html). Address: `cohen-classes-on-priority-profiles-construction-satellite#fresh-class`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Fails Arithmetic Necessitism.

The ordinary numerals at $t$ form the entire number field, but a tester can omit a different numeral at each first entrance. Any fixed numeral survives this test necessarily.

*Write-up: [cohen-classes-on-priority-profiles](cohen-classes-on-priority-profiles.html). Address: `cohen-classes-on-priority-profiles-construction-satellite#canonical-numbers`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, adapting the arithmetic omission of GPT-6.3 Astra, 2026-12-25.*

### Holds ND.

Distinct objects stay distinct at every entrance since the return restores them.

*Write-up: [cohen-classes-on-priority-profiles](cohen-classes-on-priority-profiles.html). Address: `cohen-classes-on-priority-profiles-construction-satellite#return-remembers`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.*

### Holds Finite Inextensibility, Finite Weak Rigidity, □Axiom of Infinity (type t), □Potential Infinity (type t), Necessity of Arithmetic, B for pure sentences. Fails BF (type t), Converse Witnessed Possibility, Transversal Choice.

*Write-up: [proof-satellite-marked](proof-satellite-marked.html). By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2027-01-01.*

### Fails Countable Boolean Completeness (type t).

Let $F$ be the property whose actual extension is $\{p_0,p_1,\dots\}$. The relation given with it maps its instances one to one into the numerals, so $F$ is countable. Let $z$ be any upper bound of $F$, that is, a proposition entailed by every $p_n$, and let $r$ be a proposition compatible with $z$ and incompatible with every $p_n$. Then every $p_n$ entails $z\wedge\neg r$, which is therefore an upper bound; and $z$ does not entail it, since $z$ is compatible with $r$. So no upper bound is least.

*General argument `arguments/countable-family-without-join`. It requires that At the evaluation object there are pairwise distinct propositions $p_0,p_1,\dots$ such that every proposition there entailed by all of them is compatible with some proposition $r$ that is incompatible with each of them. Some property in the domain has $\{p_0,p_1,\dots\}$ as its actual extension, and some relation in the domain has as its actual extension a pairing of these propositions with numerals of some type, different propositions being paired with different numerals. (Where a model is obtained by compactness, this is asked of the models it is obtained from: no constant of Σ occurs in the principle.) Here: In each version there is a sequence of letters compared up to finitely many: $H_{0,n}$, or $h_n$. Divide the numbers into infinitely many infinite sets $D_0,D_1,\dots$ of the ground model, and let $p_k$ have value one immediately after the letters numbered in $D_k$ and value zero elsewhere (in the satellite version, at the empty word of the table at $s$ along $h_n$; in the free one, at the one-letter word $h_n$). In the two versions with letters $H_{i,n}$ and $R_i$, more exactly, $p_k$ has value one at a word just when a single letter $H_{0,n}$ with $n\in D_k$ is left after deleting the letters of positive priority and then, repeatedly, each $H_{0,n}$ with an $R_0$ just after it, as the rules on tables require; $r$ is to be understood in the same way. A proposition entailed by every $p_k$ has value one after all but finitely many letters of each $D_k$; let $d_k$ be the least of these, and let $r$ have value one after the letters numbered $d_0,d_1,\dots$. The sequence $d_0,d_1,\dots$ is fixed by the permutations that fix the proposition, so $r$ is admitted. The $p_k$ are fixed by all permutations, so the property and the pairing with numerals are admitted. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Intensional Choice.

At the type of the condition's $F$. Suppose $G$ entails $F$ and is necessarily uniquely instantiated. Let $h$ be the world that the condition gives for $G$, and let $\{y\}$ be the extension of $G$ at $h$. Then $y$ is in the extension of $F$ at $h$, since $G$ entails $F$. By the condition a permutation moves $y$ and preserves the extension of $G$ at $h$; so that extension also contains something other than $y$, a contradiction. $F$ is necessarily instantiated, so Intensional Choice fails for it. In the usual case let the set $N$ pin $G$ down and take $h$ and $g$ as described there. Since $g\circ h$ agrees with $h$ on $N$, the extension of $G$ at $g\circ h$ is the same as at $h$; by symmetry it is also the image of that extension under $g$. So $g$ preserves the extension of $G$ at $h$. The condition collapse-onto-point describes the case in which $h(N)$ is a single point outside the extension of $F$ at $h$.

*General argument `arguments/intensional-choice-moved-instances`. It requires that There is a necessarily instantiated entity $F$ of some type $\sigma t$ at the evaluation object such that, for every entity $G$ of that type there, some world $h$ that counts for necessity there has every member of $F$'s extension at $h$ sent to something else by a permutation of the domain that preserves $G$'s extension at $h$. (The usual case: entities are [[symmetry-constraint|symmetric]] and [[pinning|pinned down]] by small sets of points, and for every pinning set $N$ there is an arrow $h$ (where tables are compared by a filter, one in every large set of the arrows compared) such that each member of $F$'s extension at $h$ is moved by a symmetry $g$ of $h$'s target that fixes $h(N)$ pointwise, with $g\circ h$ again an arrow. If the model is obtained by compactness from models with the same true pure sentences, this is required of those.) The worlds that *count for necessity* at an object are such that a proposition is necessary there if and only if it is true at all of them; in an action model they are the arrows out of the object. Where tables are compared by a filter or on broad trees, no single arrow counts, and "some world that counts" may be read as some arrow in each large set. In a Boolean-valued model the worlds include all choices of the generic filter that reads the values. Here: Let $p_a$ be the proposition, constant in the word, whose Boolean value is that the first bit of the class of $a$ is one, and let $F$ hold of $p_a$ with that same value (and of everything at any further model). $F$ has an instance with value one. Let a countable set $K$ of labels support $G$. Read the Boolean values by a generic filter that puts all of $K$ in one class with first bit zero, as some condition says. If $F$ holds of $p_a$, then $a$ is in another class, with some other label $a'$ outside $K$. Exchanging $a$ and $a'$ fixes $K$ and the filter, and sends $p_a$ to $p_{a'}$, a different proposition. (For a large signature the model has the same true pure sentences as one of these.) By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, in a trawl for cheaply settled verdicts; checked by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-10-29.*

*Revised 2026-12-26 by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr:* Stated for permutations that preserve the extension of $G$, with symmetry and pinning as the usual case, so that it no longer requires symmetric-domains and covers infinite pinning sets, sinks and symmetries that are not arrows.

### Holds □.3.

At any object that can be reached: suppose .3 fails for $p$ and $q$: some world seen has $\Box p\land\neg q$ and some world seen has $\Box q\land\neg p$. Then $p$ is necessary at the first and $q$ at the second, but $p$ is false at the second and $q$ at the first, against the condition. So .3 is true at every world, and hence necessary.

*General argument `arguments/nested-futures-necessary-dot-three`. It requires that What nested-futures says of the evaluation object holds at every object that can be reached from it, itself included. Here: From $o$, whatever is seen can return to $o$, with every entity of $o$ as it was, so all worlds see one another. From $s$ one sees first $s$ itself (with every generic filter), and then, through $r$, worlds that see one another. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Atomlessness, □Atoms are self-atoms, □Atoms are strong atoms, □Self-atoms are atoms, □Self-atoms are strong atoms. Fails Self-Atomicity (type t).

An atom of a relational type at a reachable object would give, by existential projection, an atom of type $t$ there (as in the argument no-actuality-no-self-atoms), which the condition excludes; so no reachable object has an atom of any relational type, nor a self-atom, since a self-atom is an atom where it is instantiated. All four bridge principles therefore hold vacuously at every type and every reachable object, and Self-Atomicity (type t) fails at the evaluation point.

*General argument `arguments/no-atoms-no-self-atoms`. It requires that At every object reachable from the evaluation point, no proposition in the domain is an atom. Here: This is not literally an action model, but at every word, and in the further models of the version `frames`, the following holds with Boolean value one. Let $q$ be a possible proposition supported by a countable set of labels, and choose a label $a$ outside that set. The proposition $p_a$ whose Boolean value is everywhere that of the first bit of the real of $a$'s class is admitted. Wherever $q$ has a nonzero value, that value can be strengthened both by $p_a$ and by its negation, because a condition can place $a$ in a new class with either first bit. So $q\land p_a$ and $q\land\neg p_a$ are both possible, and $q$ is not an atom. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, 25 October 2026.*

*Revised 2026-10-29 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr:* Now also gives □Atomlessness, which the condition states: a reachable object with no atom of type $t$ satisfies Atomlessness. The bridge verdicts and the failure of Self-Atomicity are now also consequences of □Atomlessness by recorded results.

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at every world. This is not literally an action model, but it is a necessary truth in it that there is just one individual, and the arguments using this condition need no more. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at every world. This is not literally an action model, but it is a necessary truth in it that there is just one individual, and the arguments using this condition need no more. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Relational Choice.

Suppose $S$ is a functional subrelation of $U$ at the evaluation object. Take the $x$ that the condition gives for $S$. Since $S$ is functional, it relates $x$ to exactly one $y$, and $U$ relates $x$ to $y$, as $S$ is a subrelation of $U$. Let $\pi$ be the permutation given for this $y$. It preserves the extension of $S$ and fixes $x$, so $S$ also relates $x$ to $\pi y$, and $\pi y\ne y$. So $S$ is not functional. But $U$ is serial, so Relational Choice fails at the evaluation object for $U$. In the first usual case, $U$ is $\lambda Xy\, .\,Xy\lor\neg\exists z\, .\,Xz$, a closed term, and $x$ is defined from $a$ and $b$, so both are in the domains of any model; $\pi$ comes from a symmetry of the model and exchanges $a$ and $b$, and so fixes $x$.

*General argument `arguments/relational-choice-movable-outputs`. It requires that There is an entity $U$ of some type $\sigma\tau t$ at the evaluation object that relates everything there to something, such that for every entity $S$ of that type some $x$ of type $\sigma$ has the following property: each $y$ to which $U$ relates $x$ is sent to something else by some permutation $\pi$ of the domains that fixes $x$ and preserves the extension of $S$ there. (Two usual cases. If two distinct entities $a$ and $b$ of one type are exchanged by a symmetry of the model (an arrow, or a member of an external group) that preserves the extension of $S$, let $U$ relate a property $X$ to its instances, or to everything if it has none, and let $x$ be $\lambda z(z=a\lor z=b)$, which such a symmetry fixes because it is defined from $a$ and $b$ symmetrically. And if $S$ is always fixed by the symmetries that fix some small set, it is enough that some $\pi$ among these fixes $x$ and moves $y$.) Here: Let the countable set $K$ of labels support $S$. In the partition given by the generic filter there are two labels $a,b$ outside $K$ in one class, since any condition can be extended by adding such a pair to a class. Exchanging them fixes the filter and $S$, and exchanges the propositions, constant in the word, whose Boolean value is that the first bit of the class of $a$, or of $b$, is one; these differ, since a condition can put $a$ and $b$ in classes with different bits. (For a large signature the model has the same true pure sentences as one of these.) By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, after Cian Dorr’s observation that a choice over the individuals cannot be finitely pinned down; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Cohen classes on priority profiles, 24 December 2026.
- **Priority profiles and Cohen classes** — The map constructions [[priority-profiles]] and [[symmetric-cohen-classes-with-new-numbers]].
- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Two exits with no possible real structure, 24 December 2026.
- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Cofinite entrances, canonical arithmetic and absent continua, 25 December 2026.
- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Cohen classes, choice and arithmetic rigidity, 25 December 2026.
- **Astra via Kodsi, 31 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Two applications of Cohen classes on priority profiles, 31 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/cohen-classes-on-priority-profiles.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
