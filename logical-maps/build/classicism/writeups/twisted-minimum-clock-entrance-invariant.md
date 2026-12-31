# Minimum clock with varying entrance [invariant entrance]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI) via Codex and the API, prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **□Grz.** Necessarily, every truth could be true and necessarily impossible if false.
- **□.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **□Atomicity.** Necessarily, every non-bottom entity of each relational type has an atom below it.
- **□Weakly Rigid Power.** Necessarily, if a relation is weakly rigid, so is the property of being a weakly rigid relation that entails it.
- **Transversal Choice.** Every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **Boolean Completeness.** Every property of entities of a relational type has a greatest lower bound in that type.
- **Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **Possible Infinity (type t).** Possibly there are not finitely many propositions: the Axiom of Infinity at this type, under a diamond.
- **Relational Choice.** Every serial binary relation has a functional subrelation.
- **Well-Ordering.** Every type, including e, is well-ordered by some relation.
- **McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **□McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.
- **Rigid Comprehension.** Every relation, including a proposition, is coextensive with a rigid one.
- **Tame Rigidity.** Every weakly rigid relation, including a proposition, is rigid.
- **Weakly Rigid Power.** If a relation is weakly rigid, so is the property of being a weakly rigid relation that entails it.
- **Strong Actuality.** There is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **Vanishing Actuality.** There is an actual-world proposition that is, necessarily, impossible if false: a true proposition that entails every true proposition and that is true at every world from which it is possible.
- **Truths are ND-necessary.** Every truth is ND-necessary, that is, necessary under the distinctness-preserving modality.
- **Inextensible Comprehension.** Every relation, including a proposition, is coextensive with a inextensible one.
- **Persistent Comprehension.** Every relation, including a proposition, is coextensive with a persistent one.
- **Transversal.** There is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.
- **□Potential Infinity (type e).** Necessarily, for every natural number there could be at least that many individuals.
- **□Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.
- **Atomicity.** Every non-bottom entity of each relational type has an atom below it.
- **¬ □Transversal.** Necessarily, there is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.
- **¬ □Relational Choice.** Necessarily, every serial binary relation has a functional subrelation.
- **¬ Intensional Choice.** If a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **¬ □Countable Boolean Completeness (type t).** Necessarily, every countable property of propositions has a least upper bound, with countability relative to a type $\sigma$ as in Countable Boolean Completeness (type t); one instance for each $\sigma$.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Infinity Schema (type t).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ ND (type t).** Distinct propositions are necessarily distinct.
- **¬ Plenitude.** Every total single-valued binary relation is represented by an operation. Its output type is relational, as required by the type system.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

There is an object $v$ whose loops $h_i$, for $i\in\mathbb N\cup\{\infty\}$, compose by minimum; $h_\infty$ is the identity. Fix a countably infinite set $D$ with a distinguished element $*$. An individual at $v$ is a sequence of elements of $D$ indexed by $\mathbb N\cup\{\infty\}$ whose terms equal the last, the one at $\infty$, from some finite point on. The loop $h_i$ replaces every term after the $i$th by the $i$th. An entity of relational type is likewise a sequence, eventually equal to its last term, whose $i$th term is its extension at $h_i$; $h_i$ acts on it in the same way.

Let $G$ be the group of eventually constant sequences of permutations of $D$ fixing $*$, acting term by term on individuals. In the action of $g\in G$ on a relation, the $i$th extension is moved by $g$ stopped at $i$. Every extension must have a finite [[external-support|support]] in $D$: it is unchanged by every member of $G$ all of whose terms fix some finite subset of $D$. The members of $G$ are not arrows.

Add a root $r'$ with one arrow $j:r'\to v$, so that $h_i\circ j=j$ for every $i$. There is one individual at $r'$, sent to the constant sequence $*$. A root entity consists of an arbitrary actual extension and an entity at $v$ whose extensions are all the same and invariant under the whole of $G$. Evaluate at $r'$. Relational constants denote top, and individual constants the constant sequence $*$ or its counterpart at the root.

*A member of the group A clock that can be stopped, with and without a root, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Grz, □.3, □Atomicity, □Weakly Rigid Power.

Minimum truncations linearly compare arrows and give the last possible change test for Grz. A finite occupied row supplies atoms at the clock. At an entrance use singletons or orbits according to the restriction. Weakly rigid fields have exact images, so their power fields can be lifted row by row.

*Write-up: [return-series-clock](return-series-clock.html). Address: `twisted-minimum-clock-entrance-invariant#common`. By GPT-6.3 Astra (OpenAI) via Codex and the API, prompted by Daniel Kodsi, 2026-12-24.*

### Holds Transversal Choice, Boolean Completeness. Fails □Transversal, □Relational Choice, Intensional Choice.

Invariant subsets admit arbitrary intersections and orbit atoms. Pointwise fixed images give rigid comprehension and exact lifts. The clock supplies the modal laws and possible failures of choice and comprehension. The invariant set of nondummy streams admits no invariant singleton, defeating Intensional Choice.

*Write-up: [return-series-clock](return-series-clock.html). Address: `twisted-minimum-clock-entrance-invariant#invariant`. By GPT-6.3 Astra (OpenAI) via Codex and the API, prompted by Daniel Kodsi, 2026-12-24.*

### Fails □Countable Boolean Completeness (type t).

At $v$ let $q_n$ be true at $h_n$ alone. The group fixes every proposition, so there is a property at $v$ whose instances are the $q_n$ with $n$ even, and it is countable, the numbering being invariant under the group. An upper bound $u$ is true at $h_n$ for every even $n$, and it is eventually constant, so it is true at $h_n$ for every large $n$. Make it false at $h_n$ for one large odd $n$: the result is an upper bound strictly below $u$. So there is no least upper bound at $v$.

*Address: `twisted-minimum-clock-entrance-invariant#no-join-of-times-later`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Possible Infinity (type e), Possible Infinity (type t). Fails Infinity Schema (type e), Infinity Schema (type t).

At the root there is one individual, and there are four propositions, given by a truth value at the root and one at $j$. So the Infinity schemas fail there. At $v$ there are infinitely many individuals and infinitely many propositions, and some property of properties holds of exactly those with finite actual extension. So every finite cardinality at $v$ holds only of properties with finite actual extension, and the Axioms of Infinity hold at $v$.

*Address: `twisted-minimum-clock-entrance-invariant#small-root`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Transversal Choice, Relational Choice, Well-Ordering.

Let $M$ be the universe of the condition; it satisfies Choice, and the domains at the evaluation object are sets in it. Transversal Choice: the extension of an equivalence relation on a type is a set in $M$, so $M$ has a set with exactly one member in each class. That set is the extension of some property, and this property is a transversal. Relational Choice: the extension of a serial relation is a set in $M$ in which every input has an output, so $M$ has a subset of it that is a function defined on every input, and this is the extension of some relation. Well-Ordering: $M$ has a well-order of the domain of the type, and this is the extension of some relation $R$; the extension of any property is a set in $M$, so it has an $R$-least member if it is not empty. None of the three principles contains a modal operator, so extensions at the evaluation object are all that matters. The identity in the definition of a functional relation is genuine identity there: singletons are extensions, so distinct entities at the evaluation object differ in some property. In a Boolean-valued universe these are theorems of set theory about the sets of that universe, so they have value one. In an ultraproduct the principles hold because they hold in each factor.

*General argument `arguments/choice-full-actual-extensions`. It requires that At the evaluation object every set of tuples from the domains there is the extension of some entity there. More generally, the sets may be taken in a universe $M$ that satisfies Zermelo set theory with Choice (the universe of sets, a set model of the theory, or a forcing extension read through names or Boolean values): the domains are then sets of $M$, and the extensions of the relational entities are exactly the sets of tuples in $M$. If the model is an ultraproduct or is obtained by compactness, this is required of each factor. (Unlike extensionally-full, the model need not be an action model.) Here: An entity at the root is an arbitrary extension together with an entity at $v$. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □.3.

The argument comparable-dot-three at the identity of every reachable object gives .3 there, so .3 is necessary.

*General argument `arguments/comparable-necessary-dot-three`. It requires that At every object reachable from the evaluation point, any two arrows out of it are comparable, one a left multiple of the other. Here: Loops at $v$ compose by minimum, so the one with the lesser index is the other followed by it. The arrow $j$ out of a root factors through the identity, and there are no others. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds McKinsey.

At a dead end $h$ the only world seen is $h$ itself, so for every proposition $p$ at the evaluation object, $\Box p$ holds at $h$ if $p$ does and $\Box\neg p$ if not. So $\Diamond(\Box p\lor\Box\neg p)$ holds at the evaluation point for every $p$: the settled form of McKinsey. No fullness is needed.

*General argument `arguments/dead-end-mckinsey`. It requires that Some arrow $h$ out of the evaluation object is a dead end, a world that sees only itself: $m\circ h=h$ for every arrow $m$ out of its target. Here: At $v$ the loop $h_0$, since $h_i\circ h_0=h_0$; at a root the arrow $j$, since $h_i\circ j=j$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Holds □McKinsey, McKinsey.

The argument dead-end-mckinsey at the identity of every reachable object gives McKinsey there; a closed sentence holds at an arrow out of the evaluation object just when it holds at the identity of the arrow's target, so McKinsey is necessary, and in particular true.

*General argument `arguments/dead-end-necessary-mckinsey`. It requires that Out of every object reachable from the evaluation point there is a dead-end arrow $h$, with $m\circ h=h$ for every arrow $m$ out of its target. Here: At $v$ the loop $h_0$, since $h_i\circ h_0=h_0$; at a root the arrow $j$, since $h_i\circ j=j$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Holds Rigid Comprehension, Tame Rigidity, Weakly Rigid Power.

Write $X_E$ for the intension $h\mapsto h\cdot E$.

*Rigid Comprehension.* A relation with actual extension $E$ is coextensive with $X_E$. After an arrow $h$, $X_E$ is carried to $X_{h\cdot E}$, whose extension at every later arrow $k$ is $k\cdot(h\cdot E)$; so it is persistent, and it entails any relation that is necessarily true of every member of $h\cdot E$. So $X_E$ is rigid.

*Tame Rigidity.* Let $F$ be weakly rigid with actual extension $E$. By weak persistence $F$ is necessarily true of each member of $E$, so $X_E\le F$. $X_E$ is in the domain and is necessarily true of each member of $E$, so by weak inextensibility $F\le X_E$. So $F=X_E$, which is rigid.

*Weakly Rigid Power.* Let $F=X_E$ be weakly rigid, and let $Q$ be the property of being a weakly rigid relation that entails $F$. By the above its actual extension is $\{X_L:L\subseteq E\}$. We show that $Q$ is the intension $h\mapsto h\cdot\{X_L:L\subseteq E\}$, which is weakly rigid. Each $h\cdot X_L$ is rigid and entails $h\cdot F$, so it is in the extension of $Q$ at $h$. Conversely let $Y$ be in that extension, with actual extension $K$ at the target of $h$. Then $K\subseteq h\cdot E$. Let $L$ be the set of members of $E$ that $h$ carries into $K$. Then $h\cdot L=K$, so $h\cdot X_L$ is a rigid relation in the domain there with the same actual extension as $Y$. Weakly rigid relations with the same actual extension are identical ([[coextensive-weakly-rigid-identical]]). So $Y=h\cdot X_L$.

*General argument `arguments/haecceity-disjunctions-here`. It requires that The model is an action model, its domains perhaps restricted. For every relational type and every set $E$ of tuples from the domains at the evaluation object, the domain there contains the intension $h\mapsto h\cdot E$, the disjunction of the haecceities of the members of $E$. Here: The one arrow $j$ satisfies $h_i\circ j=j$ and carries the individual to the constant sequence $*$. So $j\cdot E$, taken at every $h_i$, is a constant sequence of extensions, and it is invariant under $G$, since every entity that $j$ carries over is. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails ND (type t), Plenitude.

Let $h$ be an arrow other than the identity, and $p$ the proposition true at the identity only. Then $p\ne\bot$, but $h$ carries both to $\bot$. So Distinctness is Necessary (type t) fails. Plenitude fails for the relation $U$, of type $ttt$, whose actual extension relates $p$ to $\top$ and every other proposition to $\bot$; the condition provides it, and it is functional. An operation $X$ of type $tt$ with $Xp=\top$ and $X\bot=\bot$ would give, applying its transport along $h$ to $\bot$, both $\top$ and $\bot$, which are distinct at the target of $h$.

*General argument `arguments/isolated-free-root-nonidentity`. It requires that The model is an action model, its domains perhaps restricted. No arrow out of the evaluation object, other than its identity, can be followed by an arrow that makes the composite the identity. For every relational type and every set $E$ of tuples from the domains there, the domain contains the entity $E^\circ$ whose actual extension is $E$ and whose extension at every other arrow is empty. Here: There are no arrows back to the root, whose only loop is its identity. An entity at the root is an arbitrary extension together with an entity at $v$ whose extensions are all the same; take them empty. It requires that Some arrow out of the evaluation object is not its identity. Here: There is an arrow to another object. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Strong Actuality, Vanishing Actuality, Truths are ND-necessary, Inextensible Comprehension, Persistent Comprehension, Transversal.

By the first part of the condition, the transport of $E^\circ$ along any arrow $h$ other than the identity has an empty extension at every arrow, so it is the bottom element; for the extension of $h\cdot E^\circ$ at $k$ is that of $E^\circ$ at $k\circ h$, which is not the identity. Let $p$ be the proposition true at the identity only.

*Strong Actuality, Vanishing Actuality.* $p$ is true, and it entails every truth. After any other arrow it is bottom, so there it entails everything, and $\Diamond p\to p$ holds. So necessarily $p$ entails every proposition or its negation, and necessarily it is true if possible.

*Truths are ND-necessary.* If $q$ is true, then $\Box(\Diamond p\to q)$, since $\Diamond p$ is true at the identity only; and $p$ is true.

*Inextensible and Persistent Comprehension.* Let $X$ have actual extension $E$. $E^\circ$ is coextensive with $X$. It is inextensible: if $Y$ is necessarily true of each member of $E$, then $E^\circ\le Y$, since the extension of $E^\circ$ is empty except at the identity; and after any other arrow $E^\circ$ is bottom. The complement of $D^\circ$, where $D$ is the complement of $E$, is also coextensive with $X$; it is true of everything after every other arrow, so it is persistent.

*Transversal.* Let $\mathcal F$ be the set of all $E^\circ$ for $E$ a set of entities of type $\sigma$. By the condition some property, $\mathcal F^\circ$, has $\mathcal F$ as its actual extension. Any property with actual extension $E$ is coextensive with $E^\circ$ and with no other member of $\mathcal F$.

*General argument `arguments/isolated-free-root`. It requires that The model is an action model, its domains perhaps restricted. No arrow out of the evaluation object, other than its identity, can be followed by an arrow that makes the composite the identity. For every relational type and every set $E$ of tuples from the domains there, the domain contains the entity $E^\circ$ whose actual extension is $E$ and whose extension at every other arrow is empty. Here: There are no arrows back to the root, whose only loop is its identity. An entity at the root is an arbitrary extension together with an entity at $v$ whose extensions are all the same; take them empty. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Potential Infinity (type e).

Let $v$ be an object reachable from the evaluation point, and $u$ an object with infinitely many individuals to which $v$ has an arrow. The Axiom of Infinity at type $e$ holds at the identity arrow of $u$, by the argument necessary-axiom-of-infinity-individuals at the reachable object $u$: the entity of type $(et)t$ holding of exactly the properties with finite extension there confines the finite cardinalities to such properties, and the universal property has infinite extension. A closed sentence holds at an arrow exactly when it holds at the identity arrow of the arrow's target, so the Axiom holds at the arrow from $v$ to $u$, and Possible Infinity (type $e$) holds at the identity arrow of $v$. Potential Infinity (type $e$) follows from it in C ([[possible-infinity-e-implies-potential-infinity-e]]), and the model is a model of C. So Potential Infinity holds at the identity arrow of every reachable object, and its necessitation at the evaluation point. No choice is used.

*General argument `arguments/necessary-potential-infinity-individuals`. It requires that At every object $v$ reachable from the evaluation point, and for $\sigma=e$ and $\sigma=t$: identity at type $\sigma$ is literal at the identity arrow of $v$, and some entity of type $(\sigma t)t$ in the domain at $v$ holds, at the identity arrow of $v$, of exactly those entities of type $\sigma t$ in the domain there whose extension at that arrow is finite. Extensional fullness at every object gives this, and so does codomain-intensions, the intension with value $S_U$ at every arrow into $U$ being in the domain for any sets $S_U$. Here: Identity is literal. At $v$, take at every time the set of properties whose actual extension is finite; the group preserves it. At a root, take the set of properties with finite actual extension there, and at $v$ the entity just described, whose extensions are all the same and invariant under $G$. It requires that Every object reachable from the evaluation point has an arrow to an object with infinitely many individuals. Here: Every object has an arrow to $v$, whose individuals include all the constant sequences. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Holds □Potential Infinity (type t).

As for individuals (the argument necessary-potential-infinity-individuals), at type $t$. Let $v$ be an object reachable from the evaluation point, and $u$ an object with infinitely many propositions to which $v$ has an arrow. The Axiom of Infinity at type $t$ holds at the identity arrow of $u$, by the argument necessary-axiom-of-infinity-propositions at the reachable object $u$; so it holds at the arrow from $v$ to $u$, and Possible Infinity (type $t$) holds at the identity arrow of $v$. Potential Infinity (type $t$) follows from it in C ([[possible-infinity-t-implies-potential-infinity-t]]), and the model is a model of C. So Potential Infinity holds at the identity arrow of every reachable object, and its necessitation at the evaluation point. No choice is used.

*General argument `arguments/necessary-potential-infinity-propositions`. It requires that At every object $v$ reachable from the evaluation point, and for $\sigma=e$ and $\sigma=t$: identity at type $\sigma$ is literal at the identity arrow of $v$, and some entity of type $(\sigma t)t$ in the domain at $v$ holds, at the identity arrow of $v$, of exactly those entities of type $\sigma t$ in the domain there whose extension at that arrow is finite. Extensional fullness at every object gives this, and so does codomain-intensions, the intension with value $S_U$ at every arrow into $U$ being in the domain for any sets $S_U$. Here: Identity is literal. At $v$, take at every time the set of properties whose actual extension is finite; the group preserves it. At a root, take the set of properties with finite actual extension there, and at $v$ the entity just described, whose extensions are all the same and invariant under $G$. It requires that Every object reachable from the evaluation point has an arrow to an object with infinitely many propositions. Here: Every object has an arrow to $v$, where every eventually constant sequence of truth values is a proposition. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Holds Possible Infinity (type e).

The evaluation object has an arrow to an object $u$ with infinitely many individuals. By the argument necessary-axiom-of-infinity-individuals, applied at $u$ alone, the Axiom of Infinity at type $e$ holds at the identity arrow of $u$, and with it the Infinity schema. So it is possible at the evaluation point that they hold.

*General argument `arguments/possible-infinity-individuals-eventually-everywhere`. It requires that At every object $v$ reachable from the evaluation point, and for $\sigma=e$ and $\sigma=t$: identity at type $\sigma$ is literal at the identity arrow of $v$, and some entity of type $(\sigma t)t$ in the domain at $v$ holds, at the identity arrow of $v$, of exactly those entities of type $\sigma t$ in the domain there whose extension at that arrow is finite. Extensional fullness at every object gives this, and so does codomain-intensions, the intension with value $S_U$ at every arrow into $U$ being in the domain for any sets $S_U$. Here: Identity is literal. At $v$, take at every time the set of properties whose actual extension is finite; the group preserves it. At a root, take the set of properties with finite actual extension there, and at $v$ the entity just described, whose extensions are all the same and invariant under $G$. It requires that Every object reachable from the evaluation point has an arrow to an object with infinitely many individuals. Here: Every object has an arrow to $v$, whose individuals include all the constant sequences. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-31.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Boolean Completeness, Atomicity.

Under this description entailment is inclusion, and the domain of a relational type $\tau$ is closed under complements, so by the condition under arbitrary intersections as well.

*Boolean Completeness.* The intersection of the members of the actual extension of a property $X$ is in the domain; an entity entails it just when it entails every member. So it is the greatest lower bound of $X$.

*Atomicity.* Let $x$ be an entity of type $\tau$ that is not bottom, and $s$ a member of the corresponding set. Let $y$ be the intersection of all the sets in the domain that contain $s$. It is in the domain, contains $s$ and is included in $x$. If $z$ in the domain is included in $y$, then either $z$ contains $s$, and $y$ is included in $z$, or the complement of $z$ contains $s$, and $y$ is included in it, so that $z$ is empty. So $y$ is an atom.

*General argument `arguments/union-closed-domains-here`. It requires that The model is an action model, its domains perhaps restricted. At the evaluation object, regard an entity of relational type $\tau$ as the set of pairs of an arrow and a tuple in its extension at that arrow. The union of any set of entities of type $\tau$ is again in the domain. Here: An entity at the root is an arbitrary extension together with one extension at $v$, repeated, that is invariant under $G$; unions preserve this. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI) via Codex and the API, prompted by Daniel Kodsi, A minimum clock with time-dependent permutations, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/twisted-minimum-clock.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
