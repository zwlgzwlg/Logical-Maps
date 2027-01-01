# Symmetric maps between finite and infinite bases [all maps]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 25 December 2026, GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **Atomlessness.** Atomlessness in the displayed closed propositional formulation.
- **□Boolean Completeness.** Necessarily, every property of entities of a relational type has a greatest lower bound in that type.
- **Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.
- **B for pure sentences.** The B instance for every closed sentence in the pure language.
- **□Rigid Power.** Necessarily, if a relation is rigid, so is the property of being a rigid relation that entails it.
- **BF.** The Barcan Formula at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **.2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **□.2.** Necessarily, whatever is possibly necessary is necessarily possible.
- **□Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.
- **B for sentences of Σ.** The B instance for every closed sentence of the language of the fixed signature Sigma.
- **¬ □Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **¬ .3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ □.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ Finite Rigidity.** Every rigid relation, including a proposition, is finite.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ Grz.** The Grzegorczyk axiom: every truth could be true and necessarily impossible if false.
- **¬ Irrecoverability.** Every truth could be true in such a way that, once it has been given up, it can be regained only at worlds from which everything now true is still possible.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.

## Definition

A [[symmetry-constraint|symmetric ideally-full]] model with finite pinning sets: each object carries a group of arrows to itself, its symmetries, the arrows act on points, and the relational domains hold exactly the symmetric entities [[pinning|pinned down]] by a finite set of points.

There are two objects, one with a finite set of points and the other with a countably infinite set of points. The arrows are maps between these sets, composed as maps.

What the individuals are depends on the version, as stated below.

The interpretation of Σ depends on the version, as stated below.

The finite object has two points, and the arrows are all maps between the two sets and from each to itself. The symmetries are all permutations at the infinite object and only the identity at the finite one. There is a single individual at each object, the points serving only for pinning. The evaluation point is the identity arrow of the infinite object, and every constant of Σ denotes the top element of its type.

*A member of the group Symmetric ideally-full models, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Atomlessness, □Boolean Completeness, Second-Order Analytic Necessitism, B for pure sentences. Fails □Axiom of Infinity (type t).

The construction verifies Atomlessness, □Boolean Completeness, Second-Order Analytic Necessitism, B for pure sentences. It refutes □Axiom of Infinity (type t).

*Write-up: [symmetric-maps-to-a-doubleton](symmetric-maps-to-a-doubleton.html). Address: `a-pointed-singleton-with-an-infinite-retracting-extension-maps-all#all`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds □Rigid Power.

*Write-up: [proof-parts-under-all-maps](proof-parts-under-all-maps.html). By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2027-01-01.*

### Holds BF.

Let $R$ be a property, pinned down by $N$, such that $\Box Rx$ is true for every $x$. Let $h$ be an arrow out of the evaluation object and $y$ an entity of its target. Choose $h'$ and $x$ as in the condition, so that $y=h'\cdot x$. As $\Box Rx$ is true, $y$ is in the extension of $R$ at $h'$, and this is also the extension of $R$ at $h$. So $\forall y\,Ry$ is true at $h$. As $h$ was arbitrary, $\Box\forall y\,Ry$. This is the argument barcan-d6, without its assumptions that the model is ideally full and that arrows act surjectively.

*General argument `arguments/agreeing-arrows-barcan`. It requires that The model is an action model whose entities are [[pinning|pinned down]] by certain sets of points. For every arrow $h$ out of the evaluation object $W$, every pinning set $N$ there and every entity $y$ of the target of $h$, of any type, some arrow $h'$ from $W$ to the same target agrees with $h$ on $N$, so that every entity of $W$ pinned down by $N$ has the same extension at $h'$ as at $h$, and $y=h'\cdot x$ for some entity $x$ of $W$. Here: Given an arrow $h$ from the infinite object, a finite set $N$ and an entity $y$ pinned down by a finite set $M$ at the target, let $h'$ agree with $h$ on $N$ and send some points $c_m$ outside $N$ to the members $m$ of $M$. Let $x$ have at $k$ the extension that $y$ has at an arrow sending each $m$ to $k(c_m)$. Then $h'$ carries $x$ to $y$. There is one individual. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Analytic Necessitism, Second-Order Analytic Necessitism.

Every instance; the several-object form of analytic-necessitism-symmetric-few-fixed-entities (write-up, §§1, 4 and 6). At types $e$, $t$ and $e^mt$ the instances are vacuous by the second condition. Every other type is $\bar\sigma t$ with an argument type $\sigma_i$ that is $t$ or relational. At an object $U$ with a sequence $p^U_n$ as in the third condition, the entities $\lambda\bar x\,.\,p^U_n$ of type $\sigma_i$ lie in pairwise distinct orbits $O^U_n$ under transport by $G_U$; let $S^U_A$ be the set of $\bar\sigma$-tuples at $U$ whose $i$th entry lies in $O^U_n$ for some $n\in A$, and at the other objects let $S^U_A$ be empty. Each $S^U_A$ is closed under transport by $G_U$, so the intension $d_A$ whose extension at every arrow into $U$ is $S^U_A$ is in the domain. Its transport along an arrow into $U'$ is the like intension at $U'$; these are pairwise distinct for distinct $A$, an object with a sequence being reachable from $U'$. The relations whose extension at an arrow into $U$ is a set of tuples of the $d_A$ of $U$, and the properties of those relations, depend only on the codomain, with values closed under $G_U$ (a member of $G_U$ carries the $d_A$ of $U$ to itself), so they are in the domain. The $d_A$ thus carry a structure that is at every arrow an isomorphic copy of the numbers and their sets, a real number structure there, rigid, with necessarily distinct numbers and reals and with represented powers of every arity. So Analytic Necessitism and its second-order form hold. No choice is used.

*Write-up: [analytic-necessitism-instance-by-instance](analytic-necessitism-instance-by-instance.html). General argument `arguments/analytic-necessitism-invariant-codomain-intensions`. It requires that The model is an action model, its domains perhaps restricted, with tables compared exactly (not only up to a filter). Write $G_U$ for the symmetry group of an object $U$ (its identity alone in a model without symmetries), a group of arrows $U\to U$ acting on the domains at $U$ by transport. At every object reachable from the evaluation point the domain of each relational type holds every intension whose value at an arrow depends only on the arrow's codomain $U$ and is a set of tuples of entities at $U$ closed under transport by $G_U$; and identity at every type is literal at the identity arrow of the evaluation object. Here: Every pinning ideal contains $\varnothing$, and an intension whose value at an arrow depends only on the arrow's codomain is pinned down by $\varnothing$; if its value at each arrow into $U$ is closed under transport by $G_U$ it is symmetric, so it is in the domain at every object. The haecceity $j\mapsto\{j\cdot x\}$ of an entity of any type is symmetric and pinned down by the set pinning $x$, and two entities are identical at an identity arrow only if equal, so identity is literal there. It requires that At no object reachable from the evaluation point is there a real number structure at type $e$, at type $t$, or at a type $e^mt$ with $m\ge1$: as at an object with finitely many entities of these types, or at one whose entities are symmetric and finitely pinned and where only finitely many entities of each of these types are fixed by the symmetries fixing any given finite set of points (including some fixed finite set) pointwise (write-up analytic-necessitism-instance-by-instance, Lemma 6). Here: At the finite object these types have finitely many entities. At the infinite one the entities are symmetric and finitely pinned; an entity fixed by all the symmetries that fix a finite set $F$ pointwise is pinned by $F$, since a pin can be moved off itself outside $F$, and these symmetries have finitely many orbits on $m$-tuples of points, so only finitely many entities of each of these types are fixed (write-up analytic-necessitism-instance-by-instance, Lemma 6). It requires that Write $G_U$ for the symmetry group of an object $U$. At some of the objects $U$ reachable from the evaluation point a sequence $p^U_1,p^U_2,\dots$ of propositions is given no two of which are carried to one another by transport along a member of $G_U$, and from every reachable object such an object is reachable. Here: At the infinite object, which can be reached from both, let $p_n$, for $n\ge2$, be the proposition that $n$ given points (none of them distinguished) are all sent to one point. Its least pin has $n$ members, so symmetries carry no two of these to one another. By Claude Fable 5.2 (Anthropic), prompted by Cian Dorr; the codomain-intension construction at the relational types with rich argument tuples was suggested by Cian Dorr, 2026-12-12.*

### Holds Arithmetic Necessitism.

As the argument arithmetic-necessitism-extensionally-full, with the property of being a numeral supplied by pinning. The intension $Z$ whose value at each arrow $k$ out of the evaluation object is the set of numerals $\mathbf 0_\sigma,\operatorname{Suc}_\sigma\mathbf 0_\sigma,\ldots$ at the target of $k$ is pinned down by the empty set, its value depending on the arrow only through its target, and is symmetric, transport along a permutation of the points carrying numerals to numerals, as transport along any arrow does, numerals being closed terms; so it is in the domain, and so is its transport $k\cdot Z$ to any reachable object, whose extension there is exactly the numerals. Hence at every reachable object the numbers at $\sigma$, the instances of the least inductive property, are exactly the numerals, which transport to numerals; persistence and, given $\Box I^*_\sigma$, necessary distinctness are theorems of C, and inextensibility follows as in that argument. So Arithmetic Necessitism holds at every type. No choice is used.

*General argument `arguments/arithmetic-necessitism-finitely-pinned`. It requires that Write an entity of relational type at the evaluation object as its intension $k\mapsto Y_k$ over the arrows $k$ out of it, so that $Y\bar a$ holds at $k$ iff $k\cdot\bar a\in Y_k$; $Y$ is pinned down by a finite set $N$ of the points the arrows act on when $Y_k=Y_{k^{\prime}}$ for any arrows $k,k^{\prime}$ agreeing on $N$. Every entity in a domain is pinned down by a finite set, in the sense that $k\cdot x=k^{\prime}\cdot x$ for arrows agreeing on it, and the domain of each relational type at the evaluation object holds every intension pinned down by a finite set (in a symmetric model, every symmetric one). Here: The domains hold exactly the symmetric entities pinned down by a finite set of points; arrows agreeing on such a set transport the entity alike, since they still agree on it after any further arrow. By Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-23.*

### Holds □Boolean Completeness.

At a reachable object let $F$ be a property of entities of a relational type, with pin $S$. At other arrows take the union of the extensions of the instances of $F$. At an ordinary arrow $f$ take the union $Z(f)$ of the extensions $X(g)$ for all instances $X$ of $F$ and all $g\equiv_S f$. By the condition $Z$ is in the domain, and every instance of $F$ entails it. Let $Y$ be any entity entailed by every instance of $F$, and let $x$ be in $Z(f)$: say $x\in X(g)$, with $X$ an instance of $F$ and $g\equiv_S f$. Let $T$ be a pin of $Y$ and $U$ a pin of $X$, both including $S$. By the condition there are a symmetry $\pi$ fixing $S$ pointwise and an arrow $a$ with $a\equiv_T f$ and $a\pi\equiv_U g$. Then $x\in X(a\pi)$, that is, $x\in(\pi X)(a)$. Since $\pi$ fixes $S$, $\pi X$ is also an instance of $F$, so it entails $Y$ and $x\in Y(a)=Y(f)$. So $Z$ entails $Y$, and $Z$ is the least upper bound of $F$. (Choice may be used in finding the pins.)

*Write-up: [symmetric-integer-paired-stages](symmetric-integer-paired-stages.html). General argument `arguments/boolean-completeness-by-pin-amalgamation`. It requires that At every reachable object, the evaluation object included, one entity of a relational type entails another just when its extension at every arrow is included in the other's. The arrows out of the object are of two kinds, *ordinary* and *other*. The extensions of an entity at ordinary arrows form a table that has a pin, two arrows $f,g$ with $f\equiv_S g$ (they agree on $S$, and have the same target and labels) getting the same extension if $S$ is the pin, and that respects the symmetries of the arrows' targets. Conversely the admitted tables include, for every property $F$ of such entities in the domain that has a pin $S$, the table whose extension at $f$ is the union of the extensions $X(g)$, for $X$ in the actual extension of $F$ and $g\equiv_S f$, and likewise with intersections for unions. Any two pins are included in a third. The relation $\equiv_S$ is preserved by the symmetries of the target. The symmetries of the object act by precomposition, and those that fix a pin $S$ of a property leave its actual extension unchanged. Whenever $f\equiv_S k$ and $T,U$ are pins that include $S$, there are a symmetry $\pi$ of the object that fixes $S$ pointwise and an arrow $a$ with $a\equiv_T f$ and $a\pi\equiv_U k$. The extensions at other arrows are independent of those at ordinary ones, and may be any from a family closed under all unions and intersections. Here: At the two-point object use the whole set as the only pin; arrows agreeing on it are equal. At the infinite object, let $S$ be included in finite sets $T$ and $U$, and let $f$ and $k$, with the same target, agree on $S$. Some permutation $\pi$ fixes $S$ pointwise and moves $U\setminus S$ off $T$, and some map $a$ agrees with $f$ on $T$ and with $k\circ\pi^{-1}$ on $\pi[U]$, all maps being arrows. Entailment is inclusion at every arrow. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails .3.

Let $h\in p\setminus q$ and $h^{\prime}\in q\setminus p$. Since $p$ is persistent, every world after $h$ is in $p$, so $\Box p\land\neg q$ holds at $h$; symmetrically $\Box q\land\neg p$ holds at $h^{\prime}$. So $\Diamond(\Box p\land\neg q)\land\Diamond(\Box q\land\neg p)$ holds at the evaluation point, against .3. This is incomparable-dot-three without fullness: in a full model the sets of worlds after two incomparable arrows are such propositions, and in a restricted model it is enough that some persistent propositions cross, such as the sets of arrows identifying two given points.

*General argument `arguments/crossing-persistent-dot-three`. It requires that Two propositions $p,q$ at the evaluation object are persistent, $h\in p$ implying $m\circ h\in p$ for every arrow $m$ out of the target of $h$ (and likewise for $q$), and neither includes the other. Here: For four distinct points $a,b,c,d$ of the infinite object, the propositions that $f(a)=f(b)$ and that $f(c)=f(d)$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □.3.

The argument crossing-persistent-dot-three at the identity of that object refutes .3 there; an arrow into it is a world at which .3 fails.

*General argument `arguments/crossing-persistent-necessary-dot-three`. It requires that At some object reachable from the evaluation point, two persistent propositions neither of which includes the other, as in crossing-persistent-propositions. Here: At the infinite object, for four distinct points $a,b,c,d$ (none of them distinguished), the propositions that $f(a)=f(b)$ and that $f(c)=f(d)$: points once identified stay so, and neither proposition includes the other. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds .2.

Suppose $\Box p$ holds at an arrow $h$, so $p$ holds at every $m\circ h$. Every arrow $h^{\prime}$ has a later world $m^{\prime}\circ h^{\prime}=m\circ h$ in common with $h$, at which $p$ holds; so $\Box\Diamond p$ holds at the evaluation point. This is .2, and no fullness is needed.

*General argument `arguments/directed-dot-two`. It requires that Any two arrows $h,h^{\prime}$ out of the evaluation object have a common later world: $m\circ h=m^{\prime}\circ h^{\prime}$ for some arrows $m,m^{\prime}$. Here: Follow any two arrows by functions with the same constant value. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Holds □.2.

The argument directed-dot-two at the identity of every reachable object gives .2 there, so .2 is necessary.

*General argument `arguments/directed-necessary-dot-two`. It requires that At every object reachable from the evaluation point, any two arrows $h,h^{\prime}$ out of it have a common later world, $m\circ h=m^{\prime}\circ h^{\prime}$ for some arrows $m,m^{\prime}$. Here: If the singleton with its distinguished point is the finite object, any two arrows out of one object become equal on going on to it. If all maps are arrows, follow any two by functions with the same constant value. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Fails Finite Rigidity.

The argument [[finite-rigidity-pinned-size-classes]] with propositions in place of individuals, which needs only infinitely many propositions and so applies with a single individual. Call an intension *codomain-constant* if its value at an arrow depends only on the arrow's codomain; transport keeps an entity codomain-constant with the same values, and a codomain-constant entity whose values are closed under the symmetries is in the domain. Let $V$ be the evaluation object. Transport by a symmetry $g$ of $V$ is a bijection of each domain at $V$, $g^{-1}$ undoing it. For a set $S$ of $n$ propositions at $V$, the disjunction $D_S$ of their haecceities has extension $S$ at $1_V$, identity being literal there; its transport by $g$ has extension $(D_S)_g$, which is the image of $S$ under transport by $g$ (a symmetric entity has $Y_{g}=g\cdot Y_{1}$), again of size $n$. So the $D_S$ with $|S|=n$, for different $n$, lie in different orbits of $G_V$ on entities of type $tt$, and since there are infinitely many propositions there are such $S$ of every finite size. For a set $A$ of positive integers let $Y_A$ be the codomain-constant intension of type $(tt)t$ whose value at an arrow into $V$ is the union of the $G_V$-orbits of the $D_S$ with $|S|\in A$, and $\varnothing$ at arrows into other objects: its values are closed under the symmetries, so it is in the domain, and the $Y_A$ are pairwise distinct. Let $C$ be the codomain-constant intension of type $((tt)t)t$ whose value at each arrow into $U$ is the set of codomain-constant entities of type $(tt)t$ in the domain at $U$; each of these is fixed by every transport, so $C$'s values are closed under the symmetries and $C$ is in the domain. $C$ is persistent, since transport keeps entities codomain-constant. It is inextensible: at a world $k$, every member $B$ of $C$ at a later world $mk$ is $(mk)\cdot Y$ for the codomain-constant $Y$ at $V$ with $B$'s values at the codomains reachable from $mk$'s codomain and $\varnothing$ elsewhere (in the domain, as $B$'s values are closed under the symmetries), and $k\cdot Y$ is a member of $C$ at $k$; so a tester necessarily true at $k$ of the members of $C$ there is true at $mk$ of $B$. So $C$ is rigid, with the infinitely many members $Y_A$ at $V$. It is not [[finite-relations|finite]] in the model: the codomain-constant intension true at each arrow of the cardinalities that hold, at the identity of its codomain, only of relations with finite extension there has values closed under the symmetries (transport by a symmetry carries a symmetric relation's extension at the identity bijectively onto that of its transport) and so is in the domain; it holds of $\mathbf 0$ and, identity being literal at $1_V$, is closed under successor there, so a finite cardinality holding of $C$ would give $C$ a finite extension. So Finite Rigidity fails at type $((tt)t)t$. No choice is used. In a model without symmetries this is [[finite-rigidity-codomain-constants-propositions]] one type higher; the point of the argument is that a symmetry requirement does not block it, since the symmetries preserve the sizes of finite extensions.

*General argument `arguments/finite-rigidity-invariant-proposition-classes`. It requires that The model is an action model, its domains perhaps restricted, with tables compared exactly (not only up to a filter). Write $G_U$ for the symmetry group of an object $U$ (its identity alone in a model without symmetries), a group of arrows $U\to U$ acting on the domains at $U$ by transport. At every object reachable from the evaluation point the domain of each relational type holds every intension whose value at an arrow depends only on the arrow's codomain $U$ and is a set of tuples of entities at $U$ closed under transport by $G_U$; and identity at every type is literal at the identity arrow of the evaluation object. Here: Every pinning ideal contains $\varnothing$, and an intension whose value at an arrow depends only on the arrow's codomain is pinned down by $\varnothing$; if its value at each arrow into $U$ is closed under transport by $G_U$ it is symmetric, so it is in the domain at every object. The haecceity $j\mapsto\{j\cdot x\}$ of an entity of any type is symmetric and pinned down by the set pinning $x$, and two entities are identical at an identity arrow only if equal, so identity is literal there. It requires that There are infinitely many propositions at the evaluation world. Here: The model is evaluated at the infinite object, which has the propositions that $f(a)=f(b)$ for its various pairs of points. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026.*

### Fails □Axiom of Infinity (type t).

As for individuals (finitely-many-individuals-somewhere), at type $t$: at the identity arrow of a reachable object with $n$ propositions the Infinity schema at type $t$ fails, and so does the Axiom of Infinity at type $t$, which implies it in C (axiom-of-infinity-t-implies-infinity-t); so its necessitation fails at the evaluation point.

*General argument `arguments/finitely-many-propositions-somewhere`. It requires that Some object reachable from the evaluation point has finitely many propositions. Here: At the two-point object the arrows to the infinite object fall into two orbits under its symmetries, and the other arrows are four in number. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Holds □Potential Infinity (type t).

As for individuals (the argument necessary-potential-infinity-individuals), at type $t$. Let $v$ be an object reachable from the evaluation point, and $u$ an object with infinitely many propositions to which $v$ has an arrow. The Axiom of Infinity at type $t$ holds at the identity arrow of $u$, by the argument necessary-axiom-of-infinity-propositions at the reachable object $u$; so it holds at the arrow from $v$ to $u$, and Possible Infinity (type $t$) holds at the identity arrow of $v$. Potential Infinity (type $t$) follows from it in C ([[possible-infinity-t-implies-potential-infinity-t]]), and the model is a model of C. So Potential Infinity holds at the identity arrow of every reachable object, and its necessitation at the evaluation point. No choice is used.

*General argument `arguments/necessary-potential-infinity-propositions`. It requires that At every object $v$ reachable from the evaluation point, and for $\sigma=e$ and $\sigma=t$: identity at type $\sigma$ is literal at the identity arrow of $v$, and some entity of type $(\sigma t)t$ in the domain at $v$ holds, at the identity arrow of $v$, of exactly those entities of type $\sigma t$ in the domain there whose extension at that arrow is finite. Extensional fullness at every object gives this, and so does codomain-intensions, the intension with value $S_U$ at every arrow into $U$ being in the domain for any sets $S_U$. Here: Every object's domains hold the symmetric intensions pinned down by a finite set. The intension holding at each arrow, into $U$, of exactly the entities of type $\sigma t$ at $U$ with finite extension at $1_U$ depends only on the codomain and is preserved by the symmetries, which preserve finiteness, so it is symmetric and pinned down by $\emptyset$; the haecceity of an entity is symmetric and pinned down by the set pinning the entity, so identity is literal. It requires that Every object reachable from the evaluation point has an arrow to an object with infinitely many propositions. Here: The infinite object can be reached from both objects, and has the propositions that $f(a)=f(b)$ for its various pairs of points. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is a single individual at each object. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is a single individual at each object. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails Grz.

$p$ is true at the evaluation point, and at every $p$-world it can be lost and then regained, so $\Box(\neg p\to\Box\neg p)$ fails at every $p$-world and Grz fails for $p$. This is the self-recurrence form of Grz, read off a single proposition.

*General argument `arguments/recurrent-proposition-grz`. It requires that Some proposition $p$ at the evaluation object contains the identity and recurs: after every arrow in $p$ there are a later arrow outside $p$ and a later arrow in $p$ after that. Here: The proposition that one is at the object at which the model is evaluated. From each of the two objects one can go to either. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails Irrecoverability.

Irrecoverability says that if $p$ is true, then it is possible that $p$ is true and that every truth $q$ is such that, necessarily, if $p$ has become false then necessarily, if $p$ is true again, $q$ is still possible. Let $w$ be the evaluation point or any world seen from it at which $p$ is true, and let $v$ be as in the condition, and $q$ the proposition true at $w$ and impossible at $v$. From $v$ one sees a world at which $p$ is false, and from this a world at which $p$ is true. At the latter $q$ is not possible, since it is impossible at $v$. So at $w$ the truth $q$ is a counterexample to the generalization. As $w$ was any such world, Irrecoverability fails for $p$.

*General argument `arguments/regained-truth-irrecoverability`. It requires that Some proposition $p$ of the evaluation object is true there, and the following holds of the evaluation point and of every world $w$ seen from it at which $p$ is true. From $w$ one sees a world $v$ such that (i) some proposition true at $w$, which may be any proposition of the object at which $w$ is, is impossible at $v$, and (ii) from $v$ one sees a world at which $p$ is false and from which one sees a world at which $p$ is true. (The model need not be an action model.) Where entities are compared up to a filter or on trees, worlds are counted as they count for necessity: a set of arrows that necessity disregards is left out. In a Boolean-valued model a world includes a generic filter. Here: Take $p$ to say that one is at the infinite object. From there go to the other: of three distinct points two are identified, so the truth that they are distinct is lost for good, and by going back one makes $p$ true again. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds B for sentences of Σ.

In a closed sentence of the signature replace every constant of type $\tau$ by the closed pure term $\top_\tau$. Its denotation at every arrow is the denotation of the resulting pure sentence. The pure B instance for the replacement gives the signature B instance for the original sentence.

*General argument `arguments/sigma-top-pure-b`. It requires that Every constant of Σ is relational, and each denotes the top element of its type. Here: Every constant of Σ is relational and denotes the top element of its type. By OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, 2026-11-26.*

### Fails Witnessed Possibility, Separated Structure, Independence (signature Σ), Maximalism (signature Σ).

Let $c\in\Sigma$ have relational type $\tau$, so $c=\top_\tau$ necessarily. Witnessed Possibility fails for the pure formula $x\ne\top_\tau$, witnessed by $\bot_\tau$ but impossible of $c$; Separated Structure fails since $\lambda x\, .\,x$ and $\lambda x\, .\,\top_\tau$ agree on $c$ and differ; Independence (signature Σ) fails since $c$ denotes what the closed pure term $\top_\tau$ denotes; Distinctness Maximalism (signature Σ) fails since $c=\top_\tau$ is a true identity that C(Σ) does not prove.

*General argument `arguments/sigma-top`. It requires that Every constant of Σ is relational, and each denotes the top element of its type. Here: Every constant of Σ is relational and denotes the top element of its type. By Claude Fable 5.1 (Anthropic), at Cian Dorr’s request, 2026-09-22.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic; it uses nothing about the model.

### Fails McKinsey.

Every world sees a $p$-world and a $\neg p$-world, so $\Box\Diamond p\land\Box\Diamond\neg p$ holds, against McKinsey. This is split-by-a-point-mckinsey for a split proposition of any kind.

*General argument `arguments/split-proposition-mckinsey`. It requires that Some proposition $p$ at the evaluation object is split: after every arrow out of the evaluation object there are a later arrow in $p$ and a later arrow outside it. Here: The proposition that one is at the object at which the model is evaluated. From each of the two objects one can go to either. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*


## Sources

- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Entrance constructions for atomicity, choice and narrower modalities, 25 December 2026.
- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Finite proposition domains accessible from infinite ones, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/a-pointed-singleton-with-an-infinite-retracting-extension.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
