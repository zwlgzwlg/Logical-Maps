# Descending maps on three-point stars [one object, Boolean-valued]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by Original construction (Returns on three-point stars). GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026, Original construction (Descending maps on three-point stars). GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026, Original construction (Descending stars over Cohen forcing). GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **□Finite Weak Rigidity.** Necessarily, every weakly rigid relation, including a proposition, is finite.
- **Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.
- **No Contingency (signature Σ).** Each closed sentence of the language of the fixed signature Sigma, if true, is necessary. A sentence schema, standing to No Pure Contingency as Possibility Maximalism (signature Σ) stands to Possibility Maximalism (pure).
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **.2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **□5-necessities are ND-necessary.** Necessarily, whatever is 5-necessary is ND-necessary. In C this is the identity $\Box_5=\Box_{\ne}$.
- **□Potential Infinity (type e).** Necessarily, for every natural number there could be at least that many individuals.
- **□Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.
- **□Atomlessness.** Necessarily, every possible proposition has a possible proposition strictly below it.
- **□Atoms are self-atoms.** Necessarily, at each relational type, every atom is a self-atom: necessarily, if it is instantiated, it is an atom.
- **□Atoms are strong atoms.** Necessarily, at each relational type, every atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **□Self-atoms are atoms.** Necessarily, at each relational type, every self-atom is an atom.
- **□Self-atoms are strong atoms.** Necessarily, at each relational type, every self-atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **B for pure sentences.** The B instance for every closed sentence in the pure language.
- **¬ □Finite Inextensibility.** Necessarily, every inextensible relation, including a proposition, is finite.
- **¬ Finite Inextensibility.** Every inextensible relation, including a proposition, is finite.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **¬ Irrecoverability.** Every truth could be true in such a way that, once it has been given up, it can be regained only at worlds from which everything now true is still possible.
- **¬ Countable Boolean Completeness (type t).** Every countable property of propositions has a least upper bound, where a property is countable relative to a type $\sigma$ when it injects into the finite cardinalities of properties of type $\sigma$; one instance for each $\sigma$.
- **¬ Relational Choice.** Every serial binary relation has a functional subrelation.
- **¬ Truths are 5-necessary.** Every truth is 5-necessary: necessary under every S5 operator.
- **¬ Self-Atomicity (type t).** Every possible proposition is entailed by a self-atom: a possible proposition that necessarily, if true, is an atom, that is, one that entails that it is the actual world.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

There is a *main object*. An arrow from it to itself is a function $h$ on a fixed set of points together with a word, a finite sequence of letters that each carry a *priority* $i$ and a *column* $n\in\mathbb N$; functions and words are composed independently. Certain pairs of points are singled out (in one version, ordered pairs), and $h$ may send two points to the two members of such a pair only if they were themselves the two members of one.

An entity of relational type at the main object is given by a table, which assigns to each arrow from this object to itself a set of tuples of entities, the set at the identity being the actual extension. It must be [[pinning|finitely pinned]]: for some finite set of points, the set assigned to a function and a word depends only on the word and on the values of the function on those points. Tables are compared only in almost all columns, as said below, so this is not literally an [[action-model|action model]].

Take a well-ordered sequence of $\omega_1$ blocks of four points each. In a block the points are, in order, an isolated point, the centre of a star, and the two tips of that star; two points are *adjacent* when they are the centre and a tip of the same star, and the pairs singled out are the pairs of adjacent points. The main object, $q$, has these points as its individuals. A function must never send a point to a later one. The priorities are the countable ordinals, and a word has the effect of its first letter of least priority.

Above some priority the set that a table assigns to a function $h$ and the letter $(i,n)$ must be the set for $h$ and the empty word. Two tables give the same entity when they agree at the empty word and, for each priority separately, at almost all columns according to a fixed nonprincipal ultrafilter, in each case for all functions $h$ at once.

There are no other objects, and the evaluation point is the identity at $q$. The model is built in the symmetric Boolean-valued interpretation used for [[cohen-classes-on-priority-profiles]]: the sets in a table are Boolean-valued, the points, functions, words and ultrafilter are taken from the ground model, and each table must be fixed by the permutations of the labels of that interpretation that fix each member of some countable set of them.

Relational constants denote top, and individual constants denote one individual fixed by all arrows.

*A member of the group Priorities with maps that create no pairs, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Finite Weak Rigidity. Fails □Finite Inextensibility.

*□Finite Weak Rigidity at the object $q$ of the stars.* Let $P$ be weakly rigid there, let $S$ be a finite set of whole blocks that includes the points on which $P$ depends, and write $e_v$ for the function that sends $v$ to the least point and fixes all others. *Every instance $y$ of $P$ is fixed by $e_v$ for each $v$ outside $S$.* If $v$ is adjacent to $w$, choose an isolated point $z$ above $w$, outside $S$, and let $X$ hold of everything except of $y$ when $z$ goes to $w$. When $z$ goes to $w$, $v$ is not a value of the function, so $e_v$ changes nothing that results; so if $e_v$ changes $y$, everything necessarily has $X$. But $P$ still holds of $y$ after some function that fixes $S$ and sends $z$ to $w$. If $v$ is isolated, the same is shown with the help of the star in its block: see the write-up. (With markers, one first shows in the same way that each $y$ is unchanged when all markers are deleted but the finitely many on which $P$ depends, and lets the exceptions made here count only while those survive.) So all instances of $P$ depend only on $S$. *Finiteness.* If there were infinitely many, take distinct $y_0,y_1,\dots$ and priorities $k<i$ above all the bounds, and let $X$ hold of everything except of $y_n$ after a letter $(i,n)$ and a function that fixes $S$. As in [[ordinal-priority-cofinite-full]], each instance meets its exception in at most one column, but $P$ does not entail $X$. *At $r$*, when there is such an object, one uses the return in place of this: at the $n$-th arrow to $q$ omit everything that returns to a chosen instance, a different one for each $n$. *□Finite Inextensibility fails at $q$.* The property that holds at every arrow of the isolated points (and on return of the one individual) is infinite. Suppose they all necessarily have $X$. Given any isolated point $y$ and any function $h$, choose an isolated point $x$ above $y$ on which $X$ does not depend, and change $h$ so that $x$ goes to $y$. This does not change $X$, so $X$ holds of $y$; one $x$ serves for countably many columns. So the property is inextensible.

*Write-up: [three-point-stars-ordinal-priority](three-point-stars-ordinal-priority.html). Address: `star-return-plain-markers-cohen#pinning`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Fails Finite Inextensibility.

The property that holds at every arrow of the isolated points is infinite. Suppose that all isolated points necessarily have $X$. For given isolated points $y_n$ and functions $h_n$, one for each column at some priority, choose an isolated point $x$ above all the $y_n$ on which $X$ does not depend; there is one, since there are uncountably many blocks. Change each $h_n$ so that $x$ goes to $y_n$. This is allowed, since $y_n$ is below $x$ and is adjacent to nothing, and it does not change $X$. So $X$ holds of $y_n$ in almost all columns. So the property entails $X$. No arrow changes the property, so it is inextensible.

*Write-up: [three-point-stars-ordinal-priority](three-point-stars-ordinal-priority.html). Address: `star-return-plain-markers-cohen#unpaired`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds Second-Order Analytic Necessitism.

Countable support in the Cohen interpretation excludes a real structure.

*Write-up: [three-point-stars-cohen](three-point-stars-cohen.html). Address: `star-return-plain-markers-cohen#cohen`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds No Contingency (signature Σ), □Axiom of Infinity (type e), □Axiom of Infinity (type t).

There is one object, and the constants denote entities that neither an arrow nor a permutation of the labels changes. So the Boolean value of a closed sentence is the same at every arrow and is fixed by all the permutations, and such a value is $0$ or $1$. So a true closed sentence is necessary. The standard numerals form an admitted property, so the finite cardinalities are the standard ones. The points are infinitely many individuals, and there are infinitely many propositions: for each priority, the one with value $1$ at the letters of that priority and $0$ elsewhere. So both Axioms of Infinity are true, and so necessary.

*Write-up: [three-point-stars-cohen](three-point-stars-cohen.html). Address: `star-return-plain-markers-cohen#cohen-closed-sentences`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails McKinsey, Irrecoverability.

Let $b$ be the Boolean value that the first bit of the real of some label's class is one; neither $b$ nor $\neg b$ is $0$. Let $p$ be the proposition with value $b$ at every arrow; it or its negation is true, and what follows applies to both. A proposition is necessary only if it has value $1$ throughout. So after every arrow neither $p$ nor $\neg p$ is necessary, and both are possible. *McKinsey* fails, since $p$ is necessarily possible and not possibly necessary. *Irrecoverability.* After any arrow, choose an isolated point $z$ other than the least, and let $q$ have value $1$ where $z$ has not been moved since and $0$ elsewhere. It is true. Sending $z$ to the least point makes $q$ impossible. There $p\to\Diamond q$ has the same value as $\neg p$, so it is not necessary; and $\neg p$ does not have value $0$, so $\neg p\to\Box(p\to\Diamond q)$ does not have value $1$. So there is no way for $p$ to be true of the kind that Irrecoverability requires.

*Address: `star-return-plain-markers-cohen#cohen-unsettled-values`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Countable Boolean Completeness (type t).

As in the version with one object. Let $z_0,z_1,\dots$ be distinct isolated points other than the least point $s$, and let $p_k$ have value $1$ where $z_0,\dots,z_{k-1}$ are fixed and $z_k$ is not, whatever the word, and value $0$ elsewhere. The property whose instances are the $p_k$ with $k$ even, and the relation that pairs them with the standard numerals, are fixed by all permutations of the labels; so they are admitted, and the property is countable. Let $u$ be an upper bound. Since $p_k$ entails $u$, $u$ has value $1$, at the empty word, at the function that sends just $z_k$ to $s$, for each even $k$. It depends on finitely many points, so for some even $k$ it also has value $1$ at the function that sends just $z_{k+1}$ to $s$. So the conjunction of $u$ with the negation of $p_{k+1}$ is strictly below $u$, and it is still an upper bound.

*Address: `star-return-plain-markers-cohen#cohen-first-moved-point`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the other versions; carried over by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds .2.

Let $r$ be the function that sends every point to the least one; $r\circ h=r$ for every $h$. If a proposition $p$ can become necessary, then it has value $1$ at $r$ after $(0,n)$ for almost all $n$: this is so whether it becomes necessary after a letter of priority $0$ or after an arrow that leaves the letters of priority $0$ free to act. In the same way, if $\neg p$ can become necessary, $p$ has value $0$ there for almost all $n$. Not both are so.

*Address: `star-return-plain-markers-cohen#cohen-least-function`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the version with one object; carried over by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Relational Choice.

For a label $a$ let $p_a$ be the proposition whose value at every arrow is that the first bit of the real of $a$'s class is one. Different labels give different propositions, since a condition can put them in different classes with opposite bits. Let $X_{ab}$ hold at every arrow, with value $1$, of just $p_a$ and $p_b$. Let $R$ relate each $X_{ab}$ with $a\ne b$ to $p_a$ and $p_b$, and every other property of propositions to $\top$. All permutations of the labels fix $R$, so it is admitted; and it is serial. Suppose that $G$ is a functional relation included in it, fixed by the permutations that fix each member of a countable set $F$ of labels. By genericity some class contains two labels $a$ and $b$ outside $F$. Exchanging them preserves the partition and all the reals, so it preserves the truth of what is said about $G$; it fixes $G$ and $X_{ab}$ and exchanges $p_a$ and $p_b$. So $G$ relates $X_{ab}$ to both or to neither.

*Address: `star-return-plain-markers-cohen#cohen-two-labels-in-one-class`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for cohen-classes-on-priority-profiles; carried over by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Truths are 5-necessary.

Let $X$ be the property that holds at every arrow, with value $1$, of the propositions whose value at the identity there is $1$, and has value $0$ of all others. All permutations of the labels fix it. It satisfies the S5 laws at every arrow: what is necessary has value $1$; value $1$ is preserved by modus ponens; and if the value of $p$ is not $0$, then $\neg p$ does not have $X$, and $X$ holds of the proposition that it does not, so $p$ entails $X\neg X\neg p$. Now let $b$ be the Boolean value that the first bit of the real of some label's class is one. Of the propositions with constant values $b$ and $\neg b$ one is true, and neither has $X$. So some truth is not 5-necessary.

*Address: `star-return-plain-markers-cohen#cohen-testing-for-value-one`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for cohen-classes-on-priority-profiles; carried over by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Analytic Necessitism, □5-necessities are ND-necessary, □Potential Infinity (type e), □Potential Infinity (type t).

*Write-up: [proof-cohen-priority-parity](proof-cohen-priority-parity.html). By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2027-01-01.*

### Fails Countable Boolean Completeness (type t).

Let $F$ be the property whose actual extension is $\{p_0,p_1,\dots\}$. The relation given with it maps its instances one to one into the numerals, so $F$ is countable. Let $z$ be any upper bound of $F$, that is, a proposition entailed by every $p_n$, and let $r$ be a proposition compatible with $z$ and incompatible with every $p_n$. Then every $p_n$ entails $z\wedge\neg r$, which is therefore an upper bound; and $z$ does not entail it, since $z$ is compatible with $r$. So no upper bound is least.

*General argument `arguments/countable-family-without-join`. It requires that At the evaluation object there are pairwise distinct propositions $p_0,p_1,\dots$ such that every proposition there entailed by all of them is compatible with some proposition $r$ that is incompatible with each of them. Some property in the domain has $\{p_0,p_1,\dots\}$ as its actual extension, and some relation in the domain has as its actual extension a pairing of these propositions with numerals of some type, different propositions being paired with different numerals. (Where a model is obtained by compactness, this is asked of the models it is obtained from: no constant of Σ occurs in the principle.) Here: At the evaluation object $q$, let $e_0,e_1,\dots$ be the isolated points, other than the least point, of the first infinitely many blocks, in order, and let $p_n$ be true at the functions, with any word, that move $e_{2n}$ but no earlier $e_i$. A proposition $z$ entailed by every $p_n$ has a finite pin; for some $m$ it does not contain $e_i$ for $i>2m$, and then a function that moves $e_{2m+1}$ and fixes every other point of the pin agrees on the pin with one that moves $e_{2m+2}$ instead, so $z$ is true at it. Let $r$ be true at the functions that move $e_{2m+1}$ but no earlier $e_i$. In the Boolean-valued version these propositions take only the values zero and one. All are fixed by every permutation. The symmetries and the restrictions on tables do not affect these propositions, so the property that holds of just the $p$'s, and the pairing with numerals, continued unchanged wherever those restrictions require, are admitted. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails McKinsey.

Let $p$ have the value $b$ at every world, with $b$ neither zero nor one. At every world $\neg p$ does not have value one throughout any admissible set of worlds, so $\Box\neg p$ has value zero and $\Diamond p$ value one; hence $\Box\Diamond p$ has value one. Likewise $\Box p$ has value zero at every world, so $\Diamond\Box p$ has value zero. So the instance of McKinsey for $p$ has value zero.

*General argument `arguments/intermediate-value-mckinsey`. It requires that The model is Boolean-valued. Equality and necessity take only the values zero and one, a proposition being necessary when it has value one throughout some admissible set of worlds; and some proposition has at every world reachable from the evaluation point one and the same value, neither zero nor one. Here: Fix a label, and let $b$ be the Boolean value that the first bit of the real assigned to its class is one. The table with value $b$ at every arrow is pinned by the empty set and fixed by the permutations that fix that label. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Atomlessness, □Atoms are self-atoms, □Atoms are strong atoms, □Self-atoms are atoms, □Self-atoms are strong atoms. Fails Self-Atomicity (type t).

An atom of a relational type at a reachable object would give, by existential projection, an atom of type $t$ there (as in the argument no-actuality-no-self-atoms), which the condition excludes; so no reachable object has an atom of any relational type, nor a self-atom, since a self-atom is an atom where it is instantiated. All four bridge principles therefore hold vacuously at every type and every reachable object, and Self-Atomicity (type t) fails at the evaluation point.

*General argument `arguments/no-atoms-no-self-atoms`. It requires that At every object reachable from the evaluation point, no proposition in the domain is an atom. Here: Checked for tables compared in almost all columns, and for Boolean values. Let $p$ be true (or have a value other than $0$) at a word and a function $h$, and let $z$ be an isolated point, not the least, outside a finite set of points on which $p$ depends. Changing $h$ at $z$ alone, to send $z$ to itself or to the least point, gives an admitted function at which $p$ is still true (or has the same value). So $p$ is split by the proposition that $z$ is fixed. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, 25 October 2026.*

*Revised 2026-10-29 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr:* Now also gives □Atomlessness, which the condition states: a reachable object with no atom of type $t$ satisfies Atomlessness. The bridge verdicts and the failure of Self-Atomicity are now also consequences of □Atomlessness by recorded results.

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds B for pure sentences.

Let $\varphi$ be a closed pure sentence true at the evaluation point. Every world seen sees a world at which $\varphi$ is true, so $\Diamond\varphi$ is true at every world seen; that is, $\Box\Diamond\varphi$.

*General argument `arguments/pure-truths-recur-pure-b`. It requires that Every world seen from the evaluation point sees a world at which the same closed pure sentences are true as at the evaluation point: for instance one of the same object, or, where the later domains are ultrapowers, one of an ultrapower of that object. This is so in an action model if from the target of every arrow out of the evaluation object there is an arrow back to the evaluation object. (The model need not be an action model.) Here: In the version `single`: There is only one object, and a closed pure sentence has the same truth value at every arrow. In the version `cohen`: There is only one object, and a closed pure sentence has the same Boolean value at every arrow. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, A retraction over the descending maps, 24 December 2026.
- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Suppressing the entrance atoms, 24 December 2026.
- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Descending maps with three-point stars, 24 December 2026.
- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Descending maps in the Cohen interpretation, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/star-return-plain.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
