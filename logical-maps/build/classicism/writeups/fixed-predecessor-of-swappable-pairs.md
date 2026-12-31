# A root whose individuals cannot be swapped, before the swappable pairs

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi.</p>

## Package

- **□Boolean Completeness (type t).** Necessarily, every property of propositions has a greatest lower bound.
- **Rigid Comprehension.** Every relation, including a proposition, is coextensive with a rigid one.
- **Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.
- **□Strong Atomicity (type t).** Necessarily, every possible proposition is entailed by a strong atom, one that is possible and necessarily entails every proposition or its negation.
- **□BF (type t).** Necessarily, if every proposition necessarily has a property, then necessarily every proposition has it.
- **Transversal Choice.** Every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **Relational Choice.** Every serial binary relation has a functional subrelation.
- **Well-Ordering.** Every type, including e, is well-ordered by some relation.
- **.3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **□.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **.2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **□.2.** Necessarily, whatever is possibly necessary is necessarily possible.
- **□Actuality.** Necessarily, there is a true proposition that entails every true proposition.
- **Strong Actuality.** There is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **Vanishing Actuality.** There is an actual-world proposition that is, necessarily, impossible if false: a true proposition that entails every true proposition and that is true at every world from which it is possible.
- **Truths are ND-necessary.** Every truth is ND-necessary, that is, necessary under the distinctness-preserving modality.
- **Inextensible Comprehension.** Every relation, including a proposition, is coextensive with a inextensible one.
- **Persistent Comprehension.** Every relation, including a proposition, is coextensive with a persistent one.
- **Transversal.** There is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.
- **Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **□Grz.** Necessarily, every truth could be true and necessarily impossible if false.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **□Strong Actuality.** Necessarily, there is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **□Irrecoverability.** Necessarily, every truth could be true in such a way that, once it has been given up, it can be regained only at worlds from which everything then true is still possible.
- **□Tame Rigidity.** Necessarily, every weakly rigid relation, including a proposition, is rigid.
- **¬ □Countable Boolean Completeness.** Necessarily, every countable property of entities of a relational type has a least upper bound in that type, with countability relative to a type $\sigma$ as in Countable Boolean Completeness; one instance for each $\sigma$.
- **¬ Infinity Schema (type t).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ □Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.
- **¬ B for pure sentences.** The B instance for every closed sentence in the pure language.
- **¬ Possible Infinity (type t).** Possibly there are not finitely many propositions: the Axiom of Infinity at this type, under a diamond.
- **¬ ND (type t).** Distinct propositions are necessarily distinct.
- **¬ Plenitude.** Every total single-valued binary relation is represented by an operation. Its output type is relational, as required by the type system.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.
- **¬ □Relational Choice.** Necessarily, every serial binary relation has a functional subrelation.
- **¬ □Transversal Choice.** Necessarily, every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **¬ □Well-Ordering.** Necessarily, every type, including e, is well-ordered by some relation.

## Definition

In [[coalesced-swappable-pairs-root]] a root $R$ is followed by an object $H$ with a single world. The individuals of both are labels $L_i$ and pairs $\{A_i^0,A_i^1\}$, for each natural number $i$, and entities of $H$ are unchanged by the swaps of the members of all pairs outside some finite set. Put a new root $Q$ before $R$. Its only loop is its identity, one arrow leads from it to $R$, and one, through $R$, to $H$. The individuals of $Q$ are the labels $L_i$, which its arrow to $R$ leaves as they are. An entity of relational type at $Q$ consists of an arbitrary extension there and an entity of $R$ that is unchanged by every swap; a swap acts on entities of $R$ through their arguments. Evaluate at $Q$. Individual constants denote $L_0$ and relational constants the top elements.

*A member of the group Later objects seen only up to symmetry, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Boolean Completeness (type t), Rigid Comprehension, Second-Order Analytic Necessitism. Fails □Countable Boolean Completeness.

The write-up shows, in its first section, that an entrance of this kind gives a model: what a term denotes at $R$ is unchanged by every swap when its parameters are, even though its quantifiers range over entities that the swaps change. *□Boolean Completeness (type t)*: there are finitely many propositions at each object. *Rigid Comprehension*: given a set of tuples at $Q$, take the relation that holds at $R$ and at $H$ of just what its members have become. Each of these is unchanged by every swap, so the relation is available, and it is rigid. *□Countable Boolean Completeness* fails because at $R$ the relations that hold of nothing there and just of $A_i^0$ at $H$, for the natural numbers $i$, have no least upper bound ([[coalesced-swappable-pairs-root]]). *Second-Order Analytic Necessitism*: the types at which there can be a real number structure are the relational types that involve $e$, as for [[coalesced-swappable-pairs-root]], since $Q$ too has countably many individuals and finitely many entities of each type built from $t$ alone. At such a type take the entities of $R$ used there, which hold of nothing at $R$ and are unchanged by every swap, and the entities of $Q$ that hold of nothing at $Q$ and become these. The relations that hold at each object of the images of given tuples of them are again available, and give a rigid structure with rigid represented powers.

*Write-up: [indistinguishable-pairs-at-an-exit](indistinguishable-pairs-at-an-exit.html). Address: `fixed-predecessor-of-swappable-pairs#fixed-images`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Holds □Strong Atomicity (type t), □BF (type t). Fails Infinity Schema (type t).

A proposition at $Q$, $R$ or $H$ is any set of the objects that can be reached. There are finitely many at each object. Those true at one object only are atoms, every other but $\bot$ is entailed by one of them, and after any arrow such a proposition is again true at one object only or is $\bot$; so they are strong atoms. And every proposition at a later object is what some proposition at the earlier one becomes. So if everything at the one necessarily has a property, then everything at the other has it.

*Address: `fixed-predecessor-of-swappable-pairs#eight-propositions`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-27.*

### Fails □Potential Infinity (type t).

As for individuals (the argument boundedly-many-individuals-somewhere), at type $t$. With $v$ and $n$ as the condition says, the numeral $\operatorname{Suc}^{n+1}_t\mathbf 0_t$ is a finite cardinality at $v$ and holds of no property of propositions at the identity arrow of any object reachable from $v$, so Potential Infinity (type $t$) fails at the identity arrow of $v$, and at the arrow into $v$; its necessitation fails at the evaluation point. No choice is used.

*General argument `arguments/boundedly-many-propositions-somewhere`. It requires that There are an object $v$ reachable from the evaluation point and a natural number $n$ such that every object reachable from $v$ has at most $n$ propositions. Here: $H$ has two propositions and sees only itself. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Holds Transversal Choice, Relational Choice, Well-Ordering.

Let $M$ be the universe of the condition; it satisfies Choice, and the domains at the evaluation object are sets in it. Transversal Choice: the extension of an equivalence relation on a type is a set in $M$, so $M$ has a set with exactly one member in each class. That set is the extension of some property, and this property is a transversal. Relational Choice: the extension of a serial relation is a set in $M$ in which every input has an output, so $M$ has a subset of it that is a function defined on every input, and this is the extension of some relation. Well-Ordering: $M$ has a well-order of the domain of the type, and this is the extension of some relation $R$; the extension of any property is a set in $M$, so it has an $R$-least member if it is not empty. None of the three principles contains a modal operator, so extensions at the evaluation object are all that matters. The identity in the definition of a functional relation is genuine identity there: singletons are extensions, so distinct entities at the evaluation object differ in some property. In a Boolean-valued universe these are theorems of set theory about the sets of that universe, so they have value one. In an ultraproduct the principles hold because they hold in each factor.

*General argument `arguments/choice-full-actual-extensions`. It requires that At the evaluation object every set of tuples from the domains there is the extension of some entity there. More generally, the sets may be taken in a universe $M$ that satisfies Zermelo set theory with Choice (the universe of sets, a set model of the theory, or a forcing extension read through names or Boolean values): the domains are then sets of $M$, and the extensions of the relational entities are exactly the sets of tuples in $M$. If the model is an ultraproduct or is obtained by compactness, this is required of each factor. (Unlike extensionally-full, the model need not be an action model.) Here: The extension of an entity at $Q$ is arbitrary, whatever its image at $R$. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds .3.

Suppose $\Box p\land\neg q$ holds at an arrow $h$ and $\Box q\land\neg p$ at $h^{\prime}$. They are comparable; if $h^{\prime}=m\circ h$, then $\Box p$ at $h$ gives $p$ at $h^{\prime}$, and if $h=m\circ h^{\prime}$, then $\Box q$ at $h^{\prime}$ gives $q$ at $h$. Either way a contradiction, so the no-branching form of .3 holds. No fullness is needed.

*General argument `arguments/comparable-dot-three`. It requires that Any two arrows $h,h^{\prime}$ out of the evaluation object are comparable: $h^{\prime}=m\circ h$ or $h=m\circ h^{\prime}$ for some arrow $m$. Here: One arrow leads to $R$, and the one to $H$ passes through $R$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds □.3.

The argument comparable-dot-three at the identity of every reachable object gives .3 there, so .3 is necessary.

*General argument `arguments/comparable-necessary-dot-three`. It requires that At every object reachable from the evaluation point, any two arrows out of it are comparable, one a left multiple of the other. Here: The objects form a line, $Q$, $R$, $H$, with one arrow from each to itself and each later one. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds .2.

Suppose $\Box p$ holds at an arrow $h$, so $p$ holds at every $m\circ h$. Every arrow $h^{\prime}$ has a later world $m^{\prime}\circ h^{\prime}=m\circ h$ in common with $h$, at which $p$ holds; so $\Box\Diamond p$ holds at the evaluation point. This is .2, and no fullness is needed.

*General argument `arguments/directed-dot-two`. It requires that Any two arrows $h,h^{\prime}$ out of the evaluation object have a common later world: $m\circ h=m^{\prime}\circ h^{\prime}$ for some arrows $m,m^{\prime}$. Here: Every arrow can be continued to $H$, to which there is one arrow. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Holds □.2.

The argument directed-dot-two at the identity of every reachable object gives .2 there, so .2 is necessary.

*General argument `arguments/directed-necessary-dot-two`. It requires that At every object reachable from the evaluation point, any two arrows $h,h^{\prime}$ out of it have a common later world, $m\circ h=m^{\prime}\circ h^{\prime}$ for some arrows $m,m^{\prime}$. Here: From each object there is one arrow to $H$, and every arrow can be continued to it. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Fails B for pure sentences.

The pure sentence $\exists p_1\ldots p_n\bigwedge_{i<j}p_i\ne p_j$ is true at the evaluation object and false at the world $V$ after it and at every world after $V$; so $\Diamond$ of it is false at $V$, and $\Box\Diamond$ of it false at the evaluation object. (The chain's own argument of 25 September, stated once.)

*General argument `arguments/fewer-propositions-after`. It requires that For some $n$, the evaluation object has $n$ distinct propositions, while some world after it, and every world after that one, has fewer. Here: There are eight propositions at $Q$, four at $R$ and two at $H$. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-06.*

### Fails Possible Infinity (type t).

At a world with $n$ propositions, the numeral $\operatorname{Suc}^n_t\mathbf{0}_t$, a finite cardinality, holds of the universal property of propositions, so the Axiom of Infinity at type $t$ fails there. It fails at every world, so Possible Infinity at type $t$ fails.

*General argument `arguments/finitely-many-propositions-everywhere`. It requires that There are finitely many propositions at every object reachable from the evaluation point. Here: There are eight at $Q$, four at $R$ and two at $H$. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-06.*

### Holds □Actuality.

At the evaluation object, and at the target $V$ of any arrow out of it, the proposition $\{1_V\}$ is in the domain. It is true, and every proposition true at $1_V$ contains $1_V$, so it entails every truth. So Actuality holds at every such object, and is necessary.

*General argument `arguments/identity-singletons-actuality`. It requires that At the evaluation object, and at the target of every arrow out of it, the singleton of the identity arrow is in the domain. Here: At $Q$ and $R$ actual extensions are arbitrary and independent of what comes later, and $H$ has one world. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails ND (type t), Plenitude.

Let $h$ be an arrow other than the identity, and $p$ the proposition true at the identity only. Then $p\ne\bot$, but $h$ carries both to $\bot$. So Distinctness is Necessary (type t) fails. Plenitude fails for the relation $U$, of type $ttt$, whose actual extension relates $p$ to $\top$ and every other proposition to $\bot$; the condition provides it, and it is functional. An operation $X$ of type $tt$ with $Xp=\top$ and $X\bot=\bot$ would give, applying its transport along $h$ to $\bot$, both $\top$ and $\bot$, which are distinct at the target of $h$.

*General argument `arguments/isolated-free-root-nonidentity`. It requires that The model is an action model, its domains perhaps restricted. No arrow out of the evaluation object, other than its identity, can be followed by an arrow that makes the composite the identity. For every relational type and every set $E$ of tuples from the domains there, the domain contains the entity $E^\circ$ whose actual extension is $E$ and whose extension at every other arrow is empty. Here: Nothing returns to $Q$, whose only loop is its identity. The extension at $Q$ is arbitrary, and the bottom element of $R$ is unchanged by every swap. It requires that Some arrow out of the evaluation object is not its identity. Here: The arrow to $R$. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Strong Actuality, Vanishing Actuality, Truths are ND-necessary, Inextensible Comprehension, Persistent Comprehension, Transversal.

By the first part of the condition, the transport of $E^\circ$ along any arrow $h$ other than the identity has an empty extension at every arrow, so it is the bottom element; for the extension of $h\cdot E^\circ$ at $k$ is that of $E^\circ$ at $k\circ h$, which is not the identity. Let $p$ be the proposition true at the identity only.

*Strong Actuality, Vanishing Actuality.* $p$ is true, and it entails every truth. After any other arrow it is bottom, so there it entails everything, and $\Diamond p\to p$ holds. So necessarily $p$ entails every proposition or its negation, and necessarily it is true if possible.

*Truths are ND-necessary.* If $q$ is true, then $\Box(\Diamond p\to q)$, since $\Diamond p$ is true at the identity only; and $p$ is true.

*Inextensible and Persistent Comprehension.* Let $X$ have actual extension $E$. $E^\circ$ is coextensive with $X$. It is inextensible: if $Y$ is necessarily true of each member of $E$, then $E^\circ\le Y$, since the extension of $E^\circ$ is empty except at the identity; and after any other arrow $E^\circ$ is bottom. The complement of $D^\circ$, where $D$ is the complement of $E$, is also coextensive with $X$; it is true of everything after every other arrow, so it is persistent.

*Transversal.* Let $\mathcal F$ be the set of all $E^\circ$ for $E$ a set of entities of type $\sigma$. By the condition some property, $\mathcal F^\circ$, has $\mathcal F$ as its actual extension. Any property with actual extension $E$ is coextensive with $E^\circ$ and with no other member of $\mathcal F$.

*General argument `arguments/isolated-free-root`. It requires that The model is an action model, its domains perhaps restricted. No arrow out of the evaluation object, other than its identity, can be followed by an arrow that makes the composite the identity. For every relational type and every set $E$ of tuples from the domains there, the domain contains the entity $E^\circ$ whose actual extension is $E$ and whose extension at every other arrow is empty. Here: Nothing returns to $Q$, whose only loop is its identity. The extension at $Q$ is arbitrary, and the bottom element of $R$ is unchanged by every swap. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Necessity of Arithmetic, Necessity of Second-Order Analysis.

Fix a reachable object $v$, and argue in $M_v$, where "set", "finite" and "number" have the sense of $M_v$. For any finite number of entities at $v$ some subgroup $H$ in the family fixes them all. If a relation is fixed by $H$ then so is its actual extension, and a set of tuples each of whose members is fixed by $H$ is an actual extension, as are all its subsets.

*Arithmetic.* Let $H$ fix the entities $\mathbf 0_\sigma$ and $\lambda YZ\, .\,Z=\operatorname{Suc}_\sigma Y$. The second relates each $Y$ to $\operatorname{Suc}_\sigma Y$ alone, identity being literal, so if $H$ fixes $Y$ it fixes $\operatorname{Suc}_\sigma Y$. The recursion $s_0=\mathbf 0_\sigma$, $s_{n+1}=\operatorname{Suc}_\sigma s_n$ is carried out in $M_v$, since the actual extension of that relation is a set of $M_v$, and by induction $H$ fixes every $s_n$. So the set of all $s_n$ is an actual extension; it contains $\mathbf 0_\sigma$ and is closed under $\operatorname{Suc}_\sigma$, and it is included in every actual extension with these two properties. It is therefore the extension of $\mathbb N_\sigma$ at $v$. All relations among the $s_n$ are actual extensions too, so $\operatorname{Sum}_\sigma$ and $\operatorname{Prod}_\sigma$ are given by the recursions of $M_v$. If $I_\sigma$ is true at $v$, then so is $I^*_\sigma$ ([[potential-infinity-forms]]), the $s_n$ are all different, and an arithmetical sentence at $\sigma$ is true at $v$ just in case it is true of the natural numbers of $M_v$. An arithmetical sentence is in particular an analytical one, so all the $M_v$ agree about it. Hence it is true at every reachable object where $I_\sigma$ is true, or false at every such object, and the Necessity of Arithmetic holds.

*Analysis.* Let $(N,0,S,X,E)$ be a real number structure at type $\sigma$ at $v$, and let $H$ fix its five members. Since $S$ gives each number one successor, $H$ fixes each term of the sequence that starts from $0$ and follows $S$; the set of these terms is an actual extension, so by leastness it is all of $N$. If $x$ is in $X$ and $h\in H$, then $hx$ is in $X$ and has the same members as $x$, so $hx=x$ by extensionality. Every set of numbers is an actual extension, so by fullness $X$ has exactly one member for each set, in $M_v$, of its numbers. The structure is thus isomorphic to the natural numbers of $M_v$ with all their sets. And every set in $M_v$ of tuples from $N$ and $X$ is an actual extension, so the second-order quantifiers of an analytical sentence range over all relations among the elements of the structure that $M_v$ contains. So the sentence is true of the structure at $v$ just in case it is true of the real numbers of $M_v$, whatever the structure and its type, and all the $M_v$ agree. So the Necessity of Second-Order Analysis holds. No choice is used, in the universe or in the $M_v$.

*General argument `arguments/mathematics-fixed-by-supported-extensions`. It requires that For each object $v$ reachable from the evaluation point there is a model $M_v$ of Zermelo set theory, which may be the universe of sets itself or an internal, even nonstandard, one, such that identity is literal at $v$ and, for any finite number of types, the domains of those types at $v$ are sets of $M_v$ and $M_v$ contains a group acting on them, and a nonempty family of its subgroups any two of which include a third, for which: (a) application at $v$ is preserved, $\bar x$ being in the actual extension of $R$ just in case $g\bar x$ is in that of $gR$; (b) every entity in these domains is fixed by all members of some subgroup in the family; (c) actual extensions are sets of $M_v$, and every set in $M_v$ of tuples from the domains that is fixed by all members of some subgroup in the family is the actual extension of an entity at $v$. Any two of the $M_v$ verify the same second-order analytical sentences of their own real numbers. The simplest case has the universe itself for every $M_v$ and a trivial group: every set of tuples is an actual extension at every reachable object. A closed sentence that is true at every reachable object is necessary at the evaluation point; in a model that is not literally an action model the reachable objects are to be so understood. Here: Take the universe itself at each object. At $Q$ and $R$ every set of tuples is an actual extension, and the group is trivial. At $H$ take the group of all swaps, with the subgroups of those that leave some finite set of pairs alone. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Grz.

The argument maximal-partial-order-grz at the identity of every reachable object gives Grz there, so Grz is necessary.

*General argument `arguments/maximal-partial-order-necessary-grz`. It requires that At every object reachable from the evaluation point, the arrows out of it form a partial order in which every nonempty set has a maximal member, as in maximal-partial-order. Here: At most three arrows, from $Q$ to itself, $R$ and $H$, in a line. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Holds Truths are ND-necessary, Vanishing Actuality.

Let $a$ be the proposition of the condition. It is true and entails every truth. No world outside $a$ sees a world in $a$, so $\Box(\Diamond a\to a)$. That is Vanishing Actuality. If $p$ is true, $a$ entails $p$, so $\Box(\Diamond a\to p)$, and $a$ witnesses that $p$ is ND-necessary.

*General argument `arguments/nd-necessity-isolated-actual-world`. It requires that The actual-world proposition $a$ is in the domain and entails every truth, and no world outside $a$ sees a world in $a$. Here: The proposition true just at $Q$ is available, and nothing returns to $Q$. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr; clause for Vanishing Actuality, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-09-23.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The finite-support, symmetric and full action models' copies (eight records) stated once for the topic; what varied, why no world outside the actual world sees back into it, is each record's reason for meeting actual-world-isolated.

*Revised 2026-12-26 by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr:* Clause for Vanishing Actuality added, and the proof stated so as to give both. The Lean proof covers only the first clause.

### Holds □Axiom of Infinity (type e).

In an action model a closed sentence holds at an arrow out of the evaluation object exactly when it holds at the identity arrow of the arrow's target, closed terms denoting entities that every arrow carries to the corresponding denotations at its target (in a one-world or Kripke-style model, the reachable objects are the worlds the evaluation point sees); so it suffices that the Axiom of Infinity at type $e$ holds at the identity arrow of every reachable object $v$. Fix such a $v$, and let $\Phi$ be the entity of type $(et)t$ in the domain at $v$ that holds there of exactly the properties with finite extension. The domain is closed under the operations defined by closed terms, so it contains $W:=\lambda Y^{(et)t}\, .\,\forall X^{et}\, .\,YX\to\Phi X$, which holds at $1_v$ of exactly the cardinalities holding there only of properties with finite extension. $W$ holds of $\mathbf 0_e$, which holds only of properties with empty extension. It passes from $Y$ to $\operatorname{Suc}_e Y$: if $\operatorname{Suc}_e Y$ holds of $X$, then $Xy$ and $Y(\lambda u\, .\,Xu\land u\ne y)$ for some $y$, and since identity at $e$ is literal at $1_v$ the extension of $\lambda u\, .\,Xu\land u\ne y$ is that of $X$ less $y$, which is finite as $W$ holds of $Y$; so $X$ has finite extension. Hence every $Z$ that is a finite cardinality at $1_v$ falls under $W$, and does not hold of $\lambda u\, .\,\top$, whose extension, all the individuals at $v$, is infinite. The step from the domain's entity $\Phi$ is what rules out a nonstandard finite cardinality: without it the impredicative ancestral ranges only over the domain's properties of cardinalities, which need not include one that excludes the universal property. No choice is used: "finite" means in bijection with a natural number, and an infinite set need not be Dedekind infinite.

*General argument `arguments/necessary-axiom-of-infinity-individuals`. It requires that At every object $v$ reachable from the evaluation point, and for $\sigma=e$ and $\sigma=t$: identity at type $\sigma$ is literal at the identity arrow of $v$, and some entity of type $(\sigma t)t$ in the domain at $v$ holds, at the identity arrow of $v$, of exactly those entities of type $\sigma t$ in the domain there whose extension at that arrow is finite. Extensional fullness at every object gives this, and so does codomain-intensions, the intension with value $S_U$ at every arrow into $U$ being in the domain for any sets $S_U$. Here: In $H$ the property of having finite extension is unchanged by every swap, so it is available. At $R$ and $Q$ take the entity with the corresponding actual extension that becomes this one. Singletons are available at each object: in $H$ one of $\{A_i^0\}$ is unchanged by the swaps outside $\{i\}$, and at $Q$ and $R$ extensions are arbitrary. It requires that There are infinitely many individuals at every object reachable from the evaluation point. Here: The labels $L_i$ are individuals at every object. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Strong Actuality, □Strong Actuality.

Let $V$ be the evaluation object or the target of an arrow out of it, and $w:=\{1_V\}$, in the domain at $V$. It is true at $1_V$. Under an arrow $f$ out of $V$ it becomes $\{k : k\circ f=1_V\}$, the set of retractions of $f$, which has at most one member and so lies below $q$ or below $\neg q$ for every proposition $q$ at $f$'s target. So Strong Actuality holds at $1_V$. A closed sentence holds at an arrow iff it holds at the identity of the arrow's target, so Strong Actuality holds at every world after the evaluation point, and □Strong Actuality holds there.

*General argument `arguments/strong-actuality-unique-retractions`. It requires that At the evaluation object, and at the target of every arrow out of it, the singleton of the identity arrow is in the domain. Here: At $Q$ and $R$ actual extensions are arbitrary and independent of what comes later, and $H$ has one world. It requires that At the evaluation object, and at the target of every arrow out of it, every arrow out of that object has at most one retraction. Here: Only identity arrows can be undone. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-06.*

### Holds □Irrecoverability.

Let $p$ be true at a world $u$ that can be reached. Among the ranks of $u$ and of the worlds seen from it at which $p$ is true there is a least one, $r$; let $w$ be such a world of rank $r$. Let $q$ be any proposition true at $w$. If from $w$ one sees a world at which $p$ is false, and from there a world $x$ at which $p$ is true, then $x$ has at most the rank of $w$, and at least the rank $r$; so it has the same rank as $w$, and $q$ is possible at $x$. Thus every truth $q$ at $w$ is such that $\Box(\neg p\to\Box(p\to\Diamond q))$. So Irrecoverability holds for $p$ at $u$. As $u$ was arbitrary, it is necessary. In an ultraproduct, each factor satisfies this sentence, and so the ultraproduct does.

*General argument `arguments/well-founded-layers-irrecoverability`. It requires that The evaluation point and the worlds that can be reached from it have ordinals as ranks. A world never sees one of higher rank. And if a world $w$ sees a world $v$ of the same rank, then every proposition true at $w$ is possible at $v$, as it is if the arrow from $w$ to $v$ has a left inverse. The usual case: finitely many objects, or clusters of objects, passed in one order, with invertible loops. (The model need not be an action model. If it is an ultraproduct, this is required of each factor.) Where entities are compared up to a filter or on trees, worlds are counted as they count for necessity: a set of arrows that necessity disregards is left out. In a Boolean-valued model a world includes a generic filter. Here: Give $Q$, $R$ and $H$ the ranks 2, 1 and 0. Each has only its identity as a loop. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Tame Rigidity. Fails □Relational Choice, □Transversal Choice, □Well-Ordering.

[[coalesced-swappable-pairs-root]] is seen from this model: The arrow from $Q$ leads to $R$, the root of [[coalesced-swappable-pairs-root]]. Only entities that no swap changes come from $Q$, but the quantifiers at $R$ and $H$ range over all the entities there. So every pure sentence necessary here is true there. Not necessary here, since they or their necessitations fail there: [[relational-choice-r]], [[transversal-choice-r]], [[well-ordering-r]]. Necessary here, since they are true here and necessary at the evaluation point of each model this one is recorded as seeing, and every other object here belongs to one of those: [[necessary-tame-rigidity-r]].

*Address: `fixed-predecessor-of-swappable-pairs#sees-coalesced-swappable-pairs-root`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-27.*


## Sources

- **Astra via Kodsi, 26 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, A fixed predecessor of the swappable pairs, 26 December 2026.
- **Swappable pairs** — GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, free root over a Henkin leaf with independently swappable pairs, 26 October 2026. The countable join argument is due to Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 28 October 2026.

<p class='cert'>Record: <code>topics/classicism/models/fixed-predecessor-of-swappable-pairs.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
