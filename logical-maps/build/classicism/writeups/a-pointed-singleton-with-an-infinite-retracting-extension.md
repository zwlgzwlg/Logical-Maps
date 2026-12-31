# Symmetric maps between finite and infinite bases

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 25 December 2026, GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **Functional Choice.** Every serial binary relation admits a selecting operation. Its output type is relational, as required by the type system.
- **□Inextensible Comprehension.** Necessarily, every relation, including a proposition, is coextensive with an inextensible one.
- **Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.
- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **.3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **□.2.** Necessarily, whatever is possibly necessary is necessarily possible.
- **□Potential Infinity (type e).** Necessarily, for every natural number there could be at least that many individuals.
- **□Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.
- **Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **Actuality.** There is a true proposition that entails every true proposition.
- **Truths are two-hat necessary.** Every truth is two-hat necessary.
- **ND.** Distinct things of any type are necessarily distinct.
- **¬ □Vicinity.** Necessarily, there is a true proposition that entails the possibility of each true proposition.
- **¬ □.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ □Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type t).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Axiom of Infinity (type t).** There are not finitely many propositions. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **¬ Grz.** The Grzegorczyk axiom: every truth could be true and necessarily impossible if false.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.

## Definition

A [[symmetry-constraint|symmetric ideally-full]] model with finite pinning sets: each object carries a group of arrows to itself, its symmetries, the arrows act on points, and the relational domains hold exactly the symmetric entities [[pinning|pinned down]] by a finite set of points.

There are two objects, one with a finite set of points and the other with a countably infinite set of points. The arrows are maps between these sets, composed as maps.

What the individuals are depends on the version, as stated below.

The interpretation of Σ depends on the version, as stated below.

The finite object has one point and each object has a distinguished point. The arrows are all the maps that send distinguished point to distinguished point, so there is just one arrow from the singleton to the infinite object and one back, and going there and back is the identity of the singleton. The symmetries are all permutations of the infinite set that fix its distinguished point. The individuals are the points. The evaluation point is the identity arrow of the singleton. The constants of Σ may denote any entities there; no recorded verdict depends on the choice.

*A member of the group Symmetric ideally-full models, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Functional Choice, □Inextensible Comprehension. Fails □Vicinity.

The split entrance permits arbitrary current functional selections, but at the infinite object every true finitely pinned proposition admits a fresh collapse.

*Write-up: [bicyclic-stages-with-branching-entrances](bicyclic-stages-with-branching-entrances.html). Address: `a-pointed-singleton-with-an-infinite-retracting-extension#pointed`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds Analytic Necessitism, Second-Order Analytic Necessitism.

Every instance; the several-object form of analytic-necessitism-symmetric-few-fixed-entities (write-up, §§1, 4 and 6). At types $e$, $t$ and $e^mt$ the instances are vacuous by the second condition. Every other type is $\bar\sigma t$ with an argument type $\sigma_i$ that is $t$ or relational. At an object $U$ with a sequence $p^U_n$ as in the third condition, the entities $\lambda\bar x\,.\,p^U_n$ of type $\sigma_i$ lie in pairwise distinct orbits $O^U_n$ under transport by $G_U$; let $S^U_A$ be the set of $\bar\sigma$-tuples at $U$ whose $i$th entry lies in $O^U_n$ for some $n\in A$, and at the other objects let $S^U_A$ be empty. Each $S^U_A$ is closed under transport by $G_U$, so the intension $d_A$ whose extension at every arrow into $U$ is $S^U_A$ is in the domain. Its transport along an arrow into $U'$ is the like intension at $U'$; these are pairwise distinct for distinct $A$, an object with a sequence being reachable from $U'$. The relations whose extension at an arrow into $U$ is a set of tuples of the $d_A$ of $U$, and the properties of those relations, depend only on the codomain, with values closed under $G_U$ (a member of $G_U$ carries the $d_A$ of $U$ to itself), so they are in the domain. The $d_A$ thus carry a structure that is at every arrow an isomorphic copy of the numbers and their sets, a real number structure there, rigid, with necessarily distinct numbers and reals and with represented powers of every arity. So Analytic Necessitism and its second-order form hold. No choice is used.

*Write-up: [analytic-necessitism-instance-by-instance](analytic-necessitism-instance-by-instance.html). General argument `arguments/analytic-necessitism-invariant-codomain-intensions`. It requires that The model is an action model, its domains perhaps restricted, with tables compared exactly (not only up to a filter). Write $G_U$ for the symmetry group of an object $U$ (its identity alone in a model without symmetries), a group of arrows $U\to U$ acting on the domains at $U$ by transport. At every object reachable from the evaluation point the domain of each relational type holds every intension whose value at an arrow depends only on the arrow's codomain $U$ and is a set of tuples of entities at $U$ closed under transport by $G_U$; and identity at every type is literal at the identity arrow of the evaluation object. Here: Every pinning ideal contains $\varnothing$, and an intension whose value at an arrow depends only on the arrow's codomain is pinned down by $\varnothing$; if its value at each arrow into $U$ is closed under transport by $G_U$ it is symmetric, so it is in the domain at every object. The haecceity $j\mapsto\{j\cdot x\}$ of an entity of any type is symmetric and pinned down by the set pinning $x$, and two entities are identical at an identity arrow only if equal, so identity is literal there. It requires that At no object reachable from the evaluation point is there a real number structure at type $e$, at type $t$, or at a type $e^mt$ with $m\ge1$: as at an object with finitely many entities of these types, or at one whose entities are symmetric and finitely pinned and where only finitely many entities of each of these types are fixed by the symmetries fixing any given finite set of points (including some fixed finite set) pointwise (write-up analytic-necessitism-instance-by-instance, Lemma 6). Here: At the finite object these types have finitely many entities. At the infinite one the entities are symmetric and finitely pinned; an entity fixed by all the symmetries that fix a finite set $F$ pointwise is pinned by $F$, since a pin can be moved off itself outside $F$, and these symmetries have finitely many orbits on $m$-tuples of points, so only finitely many entities of each of these types are fixed (write-up analytic-necessitism-instance-by-instance, Lemma 6). It requires that Write $G_U$ for the symmetry group of an object $U$. At some of the objects $U$ reachable from the evaluation point a sequence $p^U_1,p^U_2,\dots$ of propositions is given no two of which are carried to one another by transport along a member of $G_U$, and from every reachable object such an object is reachable. Here: At the infinite object, which can be reached from both, let $p_n$, for $n\ge2$, be the proposition that $n$ given points (none of them distinguished) are all sent to one point. Its least pin has $n$ members, so symmetries carry no two of these to one another. By Claude Fable 5.2 (Anthropic), prompted by Cian Dorr; the codomain-intension construction at the relational types with rich argument tuples was suggested by Cian Dorr, 2026-12-12.*

### Holds Arithmetic Necessitism.

As the argument arithmetic-necessitism-extensionally-full, with the property of being a numeral supplied by pinning. The intension $Z$ whose value at each arrow $k$ out of the evaluation object is the set of numerals $\mathbf 0_\sigma,\operatorname{Suc}_\sigma\mathbf 0_\sigma,\ldots$ at the target of $k$ is pinned down by the empty set, its value depending on the arrow only through its target, and is symmetric, transport along a permutation of the points carrying numerals to numerals, as transport along any arrow does, numerals being closed terms; so it is in the domain, and so is its transport $k\cdot Z$ to any reachable object, whose extension there is exactly the numerals. Hence at every reachable object the numbers at $\sigma$, the instances of the least inductive property, are exactly the numerals, which transport to numerals; persistence and, given $\Box I^*_\sigma$, necessary distinctness are theorems of C, and inextensibility follows as in that argument. So Arithmetic Necessitism holds at every type. No choice is used.

*General argument `arguments/arithmetic-necessitism-finitely-pinned`. It requires that Write an entity of relational type at the evaluation object as its intension $k\mapsto Y_k$ over the arrows $k$ out of it, so that $Y\bar a$ holds at $k$ iff $k\cdot\bar a\in Y_k$; $Y$ is pinned down by a finite set $N$ of the points the arrows act on when $Y_k=Y_{k^{\prime}}$ for any arrows $k,k^{\prime}$ agreeing on $N$. Every entity in a domain is pinned down by a finite set, in the sense that $k\cdot x=k^{\prime}\cdot x$ for arrows agreeing on it, and the domain of each relational type at the evaluation object holds every intension pinned down by a finite set (in a symmetric model, every symmetric one). Here: The domains hold exactly the symmetric entities pinned down by a finite set of points; arrows agreeing on such a set transport the entity alike, since they still agree on it after any further arrow. By Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-23.*

### Holds .3.

Suppose $\Box p\land\neg q$ holds at an arrow $h$ and $\Box q\land\neg p$ at $h^{\prime}$. They are comparable; if $h^{\prime}=m\circ h$, then $\Box p$ at $h$ gives $p$ at $h^{\prime}$, and if $h=m\circ h^{\prime}$, then $\Box q$ at $h^{\prime}$ gives $q$ at $h$. Either way a contradiction, so the no-branching form of .3 holds. No fullness is needed.

*General argument `arguments/comparable-dot-three`. It requires that Any two arrows $h,h^{\prime}$ out of the evaluation object are comparable: $h^{\prime}=m\circ h$ or $h=m\circ h^{\prime}$ for some arrow $m$. Here: The identity of the singleton and the one arrow to the infinite object each come after the other. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □.3.

The argument crossing-persistent-dot-three at the identity of that object refutes .3 there; an arrow into it is a world at which .3 fails.

*General argument `arguments/crossing-persistent-necessary-dot-three`. It requires that At some object reachable from the evaluation point, two persistent propositions neither of which includes the other, as in crossing-persistent-propositions. Here: At the infinite object, for four distinct points $a,b,c,d$ (none of them distinguished), the propositions that $f(a)=f(b)$ and that $f(c)=f(d)$: points once identified stay so, and neither proposition includes the other. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds □.2.

The argument directed-dot-two at the identity of every reachable object gives .2 there, so .2 is necessary.

*General argument `arguments/directed-necessary-dot-two`. It requires that At every object reachable from the evaluation point, any two arrows $h,h^{\prime}$ out of it have a common later world, $m\circ h=m^{\prime}\circ h^{\prime}$ for some arrows $m,m^{\prime}$. Here: If the singleton with its distinguished point is the finite object, any two arrows out of one object become equal on going on to it. If all maps are arrows, follow any two by functions with the same constant value. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Fails □Axiom of Infinity (type e).

At the identity arrow of a reachable object $v$ with $n$ individuals there are not $n+1$ individuals any two of which are distinct, distinctness implying literal distinctness, identity being reflexive. So the Infinity schema at type $e$ fails there, and with it the Axiom of Infinity at type $e$, which implies it in C (axiom-of-infinity-e-implies-infinity-e). A closed sentence holds at an arrow out of the evaluation object exactly when it holds at the identity arrow of the arrow's target (at the world seen, in a Kripke-style model), so the arrow into $v$ is a world at which the Axiom fails, and its necessitation fails at the evaluation point.

*General argument `arguments/finitely-many-individuals-somewhere`. It requires that Some object reachable from the evaluation point has finitely many individuals. Here: The singleton has one individual. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Fails Infinity Schema (type e), Axiom of Infinity (type e).

Let there be $n$ individuals at the evaluation object. The instance of the Infinity schema at type $e$ that asks for $n+1$ individuals, any two of them distinct, is false there: an individual is identical to itself, so individuals that are distinct in the sense of the object language are different members of the domain. The Axiom of Infinity at type $e$ implies every instance of the schema in C ([[axiom-of-infinity-e-implies-infinity-e]]), so it is false too. Nothing is assumed about the relational domains or about later objects, where there may be infinitely many individuals.

*General argument `arguments/infinity-fails-with-finitely-many-actual-individuals`. It requires that There are finitely many individuals at the evaluation object. (Later objects may have more.) Here: The evaluation object is the singleton, and its individuals are its points. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Infinity Schema (type t), Axiom of Infinity (type t).

Let there be $n$ propositions at the evaluation object. The instance of the Infinity schema at type $t$ that asks for $n+1$ propositions, any two of them distinct, is false there, since a proposition is identical to itself and so propositions that are distinct in the sense of the object language are different members of the domain. The Axiom of Infinity at type $t$ implies every instance of the schema in C ([[axiom-of-infinity-t-implies-infinity-t]]), so it is false too. The domains need not be full. (For full action models this is the argument [[finitely-many-propositions]].)

*General argument `arguments/infinity-fails-with-finitely-many-actual-propositions`. It requires that There are finitely many propositions at the evaluation object. (Later objects may have more, and the model need be neither full nor literally an action model.) Here: The arrows out of the singleton are its identity and one arrow to the infinite object, so there are four propositions. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Mathematical Possibilism.

Suppose there are $m$ propositional atoms at the evaluation object, and let $k=m+1$. First, there are $k$ closed terms of one type that denote different entities there: start from $\bot$ and $\top$, and pass from a list $c_1,\dots,c_j$ of a type $\tau$ to the $2^j$ terms $\lambda x^\tau\, .\,x=c_{i_1}\lor\dots\lor x=c_{i_l}$, whose actual extensions are all different; repeat until there are at least $k$. One step more gives a list $B$ of $2^k$ terms of one type with exactly the subsets of a set of $k$ entities as their actual extensions. The property of being one of these $2^k$ entities, ordered by inclusion of actual extensions, is a complete Boolean algebra with $k$ atoms: every subfamily is finite, and its union is on the list. It is small in the sense of the principle, since a power-closed subcollection strictly larger than the ordinal benchmark would be nonempty and finite, and a nonempty finite collection $Y$ is not power-closed: a part of $Y$ with one member fewer has at least as many subcollections as $Y$ has members, too many for a proper part of $Y$ to code. Mathematical Possibilism then gives a proposition $p$ such that the propositions entailing $p$, ordered by entailment, are isomorphic to this algebra. So there are $k$ atoms among the propositions entailing $p$. Each is an atom outright, since whatever entails it entails $p$. That makes more than $m$ propositional atoms, a contradiction. The number $m$ is a number of the metatheory and all the terms are closed, so nothing is assumed about the domains.

*Write-up: [finite-scalar-atoms-exclude-mathematical-possibilism](finite-scalar-atoms-exclude-mathematical-possibilism.html). General argument `arguments/mathematical-possibilism-finitely-many-atoms`. It requires that There are finitely many propositional atoms at the evaluation object: propositions $p$ other than $\bot$ that are entailed by no proposition except $p$ and $\bot$. Here: There are two arrows out of the singleton, its identity and one other, and so two atoms. By OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Potential Infinity (type e).

Let $v$ be an object reachable from the evaluation point, and $u$ an object with infinitely many individuals to which $v$ has an arrow. The Axiom of Infinity at type $e$ holds at the identity arrow of $u$, by the argument necessary-axiom-of-infinity-individuals at the reachable object $u$: the entity of type $(et)t$ holding of exactly the properties with finite extension there confines the finite cardinalities to such properties, and the universal property has infinite extension. A closed sentence holds at an arrow exactly when it holds at the identity arrow of the arrow's target, so the Axiom holds at the arrow from $v$ to $u$, and Possible Infinity (type $e$) holds at the identity arrow of $v$. Potential Infinity (type $e$) follows from it in C ([[possible-infinity-e-implies-potential-infinity-e]]), and the model is a model of C. So Potential Infinity holds at the identity arrow of every reachable object, and its necessitation at the evaluation point. No choice is used.

*General argument `arguments/necessary-potential-infinity-individuals`. It requires that At every object $v$ reachable from the evaluation point, and for $\sigma=e$ and $\sigma=t$: identity at type $\sigma$ is literal at the identity arrow of $v$, and some entity of type $(\sigma t)t$ in the domain at $v$ holds, at the identity arrow of $v$, of exactly those entities of type $\sigma t$ in the domain there whose extension at that arrow is finite. Extensional fullness at every object gives this, and so does codomain-intensions, the intension with value $S_U$ at every arrow into $U$ being in the domain for any sets $S_U$. Here: Every object's domains hold the symmetric intensions pinned down by a finite set. The intension holding at each arrow, into $U$, of exactly the entities of type $\sigma t$ at $U$ with finite extension at $1_U$ depends only on the codomain and is preserved by the symmetries, which preserve finiteness, so it is symmetric and pinned down by $\emptyset$; the haecceity of an entity is symmetric and pinned down by the set pinning the entity, so identity is literal. It requires that Every object reachable from the evaluation point has an arrow to an object with infinitely many individuals. Here: The infinite object has infinitely many individuals and can be reached from both. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Holds □Potential Infinity (type t).

As for individuals (the argument necessary-potential-infinity-individuals), at type $t$. Let $v$ be an object reachable from the evaluation point, and $u$ an object with infinitely many propositions to which $v$ has an arrow. The Axiom of Infinity at type $t$ holds at the identity arrow of $u$, by the argument necessary-axiom-of-infinity-propositions at the reachable object $u$; so it holds at the arrow from $v$ to $u$, and Possible Infinity (type $t$) holds at the identity arrow of $v$. Potential Infinity (type $t$) follows from it in C ([[possible-infinity-t-implies-potential-infinity-t]]), and the model is a model of C. So Potential Infinity holds at the identity arrow of every reachable object, and its necessitation at the evaluation point. No choice is used.

*General argument `arguments/necessary-potential-infinity-propositions`. It requires that At every object $v$ reachable from the evaluation point, and for $\sigma=e$ and $\sigma=t$: identity at type $\sigma$ is literal at the identity arrow of $v$, and some entity of type $(\sigma t)t$ in the domain at $v$ holds, at the identity arrow of $v$, of exactly those entities of type $\sigma t$ in the domain there whose extension at that arrow is finite. Extensional fullness at every object gives this, and so does codomain-intensions, the intension with value $S_U$ at every arrow into $U$ being in the domain for any sets $S_U$. Here: Every object's domains hold the symmetric intensions pinned down by a finite set. The intension holding at each arrow, into $U$, of exactly the entities of type $\sigma t$ at $U$ with finite extension at $1_U$ depends only on the codomain and is preserved by the symmetries, which preserve finiteness, so it is symmetric and pinned down by $\emptyset$; the haecceity of an entity is symmetric and pinned down by the set pinning the entity, so identity is literal. It requires that Every object reachable from the evaluation point has an arrow to an object with infinitely many propositions. Here: The infinite object can be reached from both objects, and has the propositions that $f(a)=f(b)$ for its various pairs of points. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Holds Possible Infinity (type e).

The evaluation object has an arrow to an object $u$ with infinitely many individuals. By the argument necessary-axiom-of-infinity-individuals, applied at $u$ alone, the Axiom of Infinity at type $e$ holds at the identity arrow of $u$, and with it the Infinity schema. So it is possible at the evaluation point that they hold.

*General argument `arguments/possible-infinity-individuals-eventually-everywhere`. It requires that At every object $v$ reachable from the evaluation point, and for $\sigma=e$ and $\sigma=t$: identity at type $\sigma$ is literal at the identity arrow of $v$, and some entity of type $(\sigma t)t$ in the domain at $v$ holds, at the identity arrow of $v$, of exactly those entities of type $\sigma t$ in the domain there whose extension at that arrow is finite. Extensional fullness at every object gives this, and so does codomain-intensions, the intension with value $S_U$ at every arrow into $U$ being in the domain for any sets $S_U$. Here: Every object's domains hold the symmetric intensions pinned down by a finite set. The intension holding at each arrow, into $U$, of exactly the entities of type $\sigma t$ at $U$ with finite extension at $1_U$ depends only on the codomain and is preserved by the symmetries, which preserve finiteness, so it is symmetric and pinned down by $\emptyset$; the haecceity of an entity is symmetric and pinned down by the set pinning the entity, so identity is literal. It requires that Every object reachable from the evaluation point has an arrow to an object with infinitely many individuals. Here: The infinite object has infinitely many individuals and can be reached from both. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-31.*

### Holds Possible Infinity (type e).

Let $v$ be the reachable object with infinitely many individuals, and $\Phi$ the entity of type $(et)t$ there whose actual extension is the set of properties with finite actual extension. As a term with the parameter $\Phi$ defines it, there is at $v$ an entity $W:=\lambda Y\, .\,\forall X\, .\,YX\to\Phi X$. It holds of $\mathbf 0_e$, and identity being literal at $v$ it holds of $\operatorname{Suc}_eY$ whenever it holds of $Y$, since removing one instance from a property with infinite actual extension leaves an infinite one. So at $v$ every finite cardinality holds only of properties with finite actual extension, and none holds of the universal property: the Axiom of Infinity at type $e$ is true at $v$, and is therefore possible at the evaluation point.

*General argument `arguments/possible-infinity-infinitely-many-individuals-somewhere`. It requires that At some object $v$ reachable from the evaluation point there are infinitely many individuals, identity at type $e$ is literal, and some entity of type $(et)t$ has as its actual extension exactly the properties whose actual extensions are finite (as when every set of tuples, or every suitably supported one, is an actual extension at $v$). What is true at $v$ is possible at the evaluation point. Here: The infinite object has its points as individuals. The entity whose extension at every arrow is the set of properties with finite actual extension at its target is symmetric and needs no pin. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Grz.

$p$ is true at the evaluation point, and at every $p$-world it can be lost and then regained, so $\Box(\neg p\to\Box\neg p)$ fails at every $p$-world and Grz fails for $p$. This is the self-recurrence form of Grz, read off a single proposition.

*General argument `arguments/recurrent-proposition-grz`. It requires that Some proposition $p$ at the evaluation object contains the identity and recurs: after every arrow in $p$ there are a later arrow outside $p$ and a later arrow in $p$ after that. Here: The proposition that one is at the object at which the model is evaluated. From each of the two objects one can go to either. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds Actuality, Truths are two-hat necessary.

A true proposition entailing every truth is what Actuality asks for. Let $p$ be true, and let $a$ be the proposition of the condition; $a$ is true and entails $p$. We show that $a$ is not ND-possible at any arrow $h$ at which it is false. Some proposition $v$ true at $h$ is impossible at every later arrow at which $a$ is true. So at $h$ it is necessary that if $v$ is possible, $a$ is false: $v$ witnesses that $\neg a$ is ND-necessary at $h$. So necessarily, if $a$ is ND-possible then $a$, and hence $p$, is true. Thus $a$ is a truth whose ND-possibility necessitates $p$, which is what it is for $p$ to be two-hat necessary.

*General argument `arguments/regained-at-a-loss`. It requires that At the evaluation object some proposition $a$ in the domain is true and entails every truth; and for every arrow $h$ at which $a$ is false, some true proposition in the domain at the target of $h$ is impossible at every later arrow at which $a$ is true again. In a model that is not literally an action model, “arrow” means “world seen”, and sets of worlds that necessity disregards are left out. Here: At the singleton take the proposition true at the identity, which is its only loop. At the infinite object let $x$ differ from the distinguished point and let $v$ be the proposition that $x$ is not sent to that point. It is impossible after the arrow back. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds ND.

The action of an arrow out of the evaluation object is undone by the action of its retraction, so it is injective at every type, and ND holds there (Proposition 3.24(i)).

*Source: Classicism, §3.5, Proposition 3.24(i). General argument `arguments/retractions`. It requires that Every arrow out of the evaluation object has a retraction: an arrow back after which it composes to the identity. Here: The arrows out of the singleton are its identity and the one arrow to the infinite object, which is followed by the one arrow back; the composite is the identity. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-06.*

### Fails McKinsey.

Every world sees a $p$-world and a $\neg p$-world, so $\Box\Diamond p\land\Box\Diamond\neg p$ holds, against McKinsey. This is split-by-a-point-mckinsey for a split proposition of any kind.

*General argument `arguments/split-proposition-mckinsey`. It requires that Some proposition $p$ at the evaluation object is split: after every arrow out of the evaluation object there are a later arrow in $p$ and a later arrow outside it. Here: The proposition that one is at the object at which the model is evaluated. From each of the two objects one can go to either. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*


## Sources

- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Entrance constructions for atomicity, choice and narrower modalities, 25 December 2026.
- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Finite proposition domains accessible from infinite ones, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/a-pointed-singleton-with-an-infinite-retracting-extension.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
