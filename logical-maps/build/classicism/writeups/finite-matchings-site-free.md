# Finitely many pairs with cancellable entrances [unrestricted infinite site]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi.</p>

## Package

- **□Weakly Inextensible Comprehension.** Necessarily, every relation, including a proposition, is coextensive with a weakly inextensible one.
- **□Finite Rigidity.** Necessarily, every rigid relation, including a proposition, is finite.
- **Boolean Completeness.** Every property of entities of a relational type has a greatest lower bound in that type.
- **B for sentences of Σ.** The B instance for every closed sentence of the language of the fixed signature Sigma.
- **□Transversal.** Necessarily, there is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.
- **Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **.2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **B for pure sentences.** The B instance for every closed sentence in the pure language.
- **¬ Finite Inextensibility.** Every inextensible relation, including a proposition, is finite.
- **¬ Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **¬ .3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ □.2.** Necessarily, whatever is possibly necessary is necessarily possible.
- **¬ □Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.
- **¬ Grz.** The Grzegorczyk axiom: every truth could be true and necessarily impossible if false.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.

## Definition

For each natural number $n$ there is a *site* $B_n$, whose individuals are $n$ disjoint pairs and infinitely many unpaired individuals, one of them called $s$. A *map* between sites is a function that fixes $s$ and sends two individuals to the members of a pair only if they form a pair. There are also letters $H_i$, for each natural number $i$, and $R$, which leave the individuals as they are and commute with the maps; $H_i$ followed by $R$ is no move at all. An entity of relational type at a site is given by a table that assigns an extension to every finite sequence of moves out of it. The table must depend only on what remains of the letters after cancellation and on the values of the composite map at some finite set of individuals; and following a sequence by a permutation of the last site that fixes $s$ and preserves the pairs must permute the extension accordingly. Two tables give the same entity, and a proposition is necessary, if they agree, or it is true, throughout some tree of sequences of moves in which each member can be continued by every map and every letter apart from finitely many of the $H_i$. So this is a [[large-set-model|large-set model]], not literally an [[action-model|action model]]. Relational constants denote the top elements and individual constants $s$.

There are two more sites: $A$ consists of infinitely many unpaired individuals, $s$ among them, and $C$ of $s$ alone. Every function between two sites that fixes $s$ gives a further, *free*, map. A free map counts as different from a map of the first kind even when the functions are the same, and a composite is free if either of its factors is. There is also a second *level*: each site has a copy at which there are all the maps but none of the letters. A move $j$ leads from each copy to the site itself and a move $r$ leads back; both leave the individuals as they are and commute with maps. Here $j$ followed by $r$ is no move at all, and $j$ followed by any $H_i$ or by $R$ is $j$. Evaluate at the copy of $A$.

*A member of the group Moves that a matching return undoes, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Weakly Inextensible Comprehension.

Let $U$ be the actual extension of a relation at some site, and let $S$ be a finite set of individuals on which the relation depends, which we take to include $s$ and all the pairs of the site. Let $Y$ have the extension $g[U]$ where the individuals in $S$ have been moved as by a permutation $g$ of the site, before any letter, and be empty elsewhere. Suppose $X$ necessarily holds of each member of $U$, and take a map $f$ after which $Y$ holds of $ga$, with $a$ in $U$. The individuals on which $a$ depends, other than those in $S$, are unpaired, so some permutation $h$ fixing $S$ moves them away from all those on which $X$ depends; $ha$ is again in $U$. Now there is a map that agrees with $f$ on what $X$ depends on and takes $ha$ to $ga$: the individuals it newly prescribes go to unpaired ones, so it makes no new pair. $X$ holds of $ha$ after this map, so it holds of $ga$ after $f$. So $Y$ entails $X$. The same holds after any moves, so $Y$ is weakly inextensible.

*Write-up: [finite-matchings](finite-matchings.html). Address: `finite-matchings-site-free#paired-part`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Fails Finite Inextensibility.

Fix an individual $u\ne s$ and let $P$ hold of just the unpaired individuals until $u$ has been sent to $s$, and of nothing after that. Suppose $X$ necessarily holds of every instance of $P$, and take an instance $x$ other than $s$ and $u$ on which $X$ does not depend. Consider any sequence of moves in a tree that shows that $X$ necessarily holds of $x$, after which $P$ still has instances, and let $f$ be its composite map. For any unpaired $y$ the map that differs from $f$ only in sending $x$ to $y$ is again allowed, because $y$ is unpaired. $X$ has the same extension after either, so it holds of $y$. So $P$ entails $X$. The same holds after any moves, so $P$ is inextensible; and it has infinitely many instances.

*Write-up: [finite-matchings](finite-matchings.html). Address: `finite-matchings-site-free#unpaired`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Holds □Finite Rigidity.

From every object there is a move $a$ to a site $B_n$ with its letters that can be undone by a move $r'$: a free map can embed the individuals of $A$ or $C$ among the unpaired ones of $B_0$, and has a free left inverse. If $F$ is rigid, what it becomes after $a$ is rigid too, and so has finitely many instances, by the argument for the version that has only the sites $B_n$. As it is weakly inextensible there, all its instances, now and later, are among what these become; and after $r'$ one is back at $F$. So $F$ has finitely many instances. This holds at every object.

*Write-up: [finite-matchings](finite-matchings.html). Address: `finite-matchings-site-free#free-images`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Holds Boolean Completeness.

Let the set $U$ of relations at the copy of $A$ be the extension of a property that depends on the finite set $S$ of individuals, $s$ included. Let $Y$ hold after a map $f$, at either level, of everything of which some member of $U$ holds after some map that agrees with $f$ on $S$. It is admitted and entailed by every member of $U$. Let $Z$ be another relation that they entail, and let $a$ in $U$ hold of $\bar y$ after $g$, which agrees with $f$ on $S$. A permutation $h$ fixing $S$ moves the individuals on which $a$ depends, other than those in $S$, away from those on which $Z$ depends, and $ha$ is in $U$. A free map can agree with $f$ on what $Z$ depends on and also do to $ha$ what $g$ does to $a$, whether or not this makes new pairs. $ha$ holds of $\bar y$ after this map, so $Z$ does, and so $Z$ holds of $\bar y$ after $f$. So $Y$ is the least upper bound of $U$. No tree can leave out any of these moves.

*Write-up: [finite-matchings](finite-matchings.html). Address: `finite-matchings-site-free#free-joins`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Holds B for sentences of Σ.

Every move takes $s$ to $s$ and the top elements to the top elements. After any sequence of moves some map, in the version with two levels preceded if need be by $r$, leads back to the site of evaluation (its copy), and no tree leaves it out. What has become of the constants there is what they denote now, so a closed sentence of Σ that is true now is true there. So it is necessarily possible.

*Address: `finite-matchings-site-free#names-fixed`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-27.*

### Holds □Transversal.

*Write-up: [possible-self-atom](possible-self-atom.html). By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-31.*

### Fails Analytic Necessitism.

Let $\sigma$ be the type at which a real number structure is possible. The antecedent of Analytic Necessitism at $\sigma$ is true. Its consequent would give a real number structure whose property $N$ of being a number is rigid. By Finite Rigidity $N$ would be finite. But its successor relation is a bijection between $N$ and the property of being a number other than zero, and no finite property is in bijection with a subproperty that omits one of its instances ([[finite-subrelations-and-minimal-instances]], part 2). So the instance at $\sigma$ fails. This is the reasoning of [[finite-rigidity-excludes-a-necessary-real-structure]], used here in a model where a real number structure is known to be possible.

*General argument `arguments/analytic-necessitism-finite-rigidity`. It requires that Finite Rigidity holds in the model, and at some object reachable from the evaluation point there is a real number structure at some type: as when, at that object, there are a countably infinite set $A$ of entities of one type $\tau$ and, for each subset of $A$, an entity of type $\tau t$ with that subset as its actual extension, such that every set of tuples of these entities is an actual extension. For then the $\{a\}$ for $a\in A$ serve as numbers, in the order of some enumeration, and all the subsets as reals. What is true at that object is possible at the evaluation point. Here: At $B_0$ (in the other versions reached by $j$), at the type $t$. For each set $M$ of natural numbers let the proposition $p_M$ be true after a sequence of moves in which $r$ does not occur just when, once each $R$ has cancelled the $H_i$ it undoes, the last $H_i$ left is one with number in $M$. When $M$ and $N$ differ infinitely, $p_M\ne p_N$. Number the pairs $(n,u)$ with $u\subseteq\{0,\dots,n-1\}$, and for each set $K$ of natural numbers let $M_K$ be the set of numbers of the pairs $(n,K\cap\{0,\dots,n-1\})$; for different $K$ these differ infinitely, so the $p_{M_K}$ are different, one for each set of natural numbers. They are unchanged by every permutation, so every set of tuples of them is an actual extension. Finite Rigidity is proved separately. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Axiom of Infinity (type e), Infinity Schema (type e).

The Infinity schema at type $e$ holds, since for each $n$ there are $n$ different individuals at the evaluation object and identity is literal there. For the Axiom, let $\Phi$ be the entity of type $(et)t$ whose actual extension is the set of properties with finite actual extension. The domains contain what closed terms with parameters define, so there is an entity $W:=\lambda Y\, .\,\forall X\, .\,YX\to\Phi X$, true of exactly the properties of properties that hold only of properties with finite actual extension. $W$ holds of $\mathbf 0_e$. If $W$ holds of $Y$ and $\operatorname{Suc}_eY$ holds of $X$, then for some $y$ that has $X$ the property $\lambda u\, .\,Xu\land u\ne y$ has $Y$, so its actual extension is finite; identity being literal, that of $X$ has just one member more; so $W$ holds of $\operatorname{Suc}_eY$. Hence $W$ holds of every finite cardinality, and none holds of $\lambda u\, .\,\top$, whose actual extension is infinite. Only the evaluation object is considered, so it does not matter how necessity is evaluated.

*General argument `arguments/axiom-of-infinity-infinitely-many-actual-individuals`. It requires that For $\sigma=e$ and $\sigma=t$, identity at type $\sigma$ is literal at the evaluation object, and some entity of type $(\sigma t)t$ there has as its actual extension exactly the entities of type $\sigma t$ there whose actual extensions are finite: as when every set of tuples is an actual extension at the evaluation object, or every set of tuples with a support of the kind the model requires, finiteness being preserved by every symmetry. This is finite-extension-properties-everywhere at the evaluation object alone, and it does not matter whether the model is literally an action model. Here: As at every object (see finite-extension-properties-everywhere). It requires that There are infinitely many individuals at the evaluation world. Here: The unpaired individuals of the site at which the model is evaluated are infinitely many. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails .3.

Let $h\in p\setminus q$ and $h^{\prime}\in q\setminus p$. Since $p$ is persistent, every world after $h$ is in $p$, so $\Box p\land\neg q$ holds at $h$; symmetrically $\Box q\land\neg p$ holds at $h^{\prime}$. So $\Diamond(\Box p\land\neg q)\land\Diamond(\Box q\land\neg p)$ holds at the evaluation point, against .3. This is incomparable-dot-three without fullness: in a full model the sets of worlds after two incomparable arrows are such propositions, and in a restricted model it is enough that some persistent propositions cross, such as the sets of arrows identifying two given points.

*General argument `arguments/crossing-persistent-dot-three`. It requires that Two propositions $p,q$ at the evaluation object are persistent, $h\in p$ implying $m\circ h\in p$ for every arrow $m$ out of the target of $h$ (and likewise for $q$), and neither includes the other. Here: For two pairs of unpaired individuals, the propositions that the members of the one, and of the other, have been sent to the same individual. They can never be separated again. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds .2.

Suppose $\Box p$ holds at an arrow $h$, so $p$ holds at every $m\circ h$. Every arrow $h^{\prime}$ has a later world $m^{\prime}\circ h^{\prime}=m\circ h$ in common with $h$, at which $p$ holds; so $\Box\Diamond p$ holds at the evaluation point. This is .2, and no fullness is needed.

*General argument `arguments/directed-dot-two`. It requires that Any two arrows $h,h^{\prime}$ out of the evaluation object have a common later world: $m\circ h=m^{\prime}\circ h^{\prime}$ for some arrows $m,m^{\prime}$. Here: Any two sequences of moves out of the evaluation object can be continued so as to come to the same. In the first version, send every individual to $s$ in $B_0$; then cancel every $H_i$ that is left by a letter $R$, and add letters $R$ until the number of those left over is the same. In the others, go to the level of the copies and send every individual to $s$ in $C$. All these moves belong to every tree that defines necessity. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Fails □.2.

The argument disjoint-persistent-dot-two at the identity of that object refutes .2 there; an arrow into it is a world at which .2 fails.

*General argument `arguments/disjoint-persistent-necessary-dot-two`. It requires that At some object reachable from the evaluation point, two nonempty disjoint persistent propositions, as in disjoint-persistent-propositions. Here: At any object that has the letters, reached by $j$: the propositions that the move $r$ has been made and that, when it was first made, no letter was left uncancelled; and that it has been made and the letters then left were a single $R$. What was left before the first $r$ is a feature of a sequence of moves that no continuation changes. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □Axiom of Infinity (type e).

At the identity arrow of a reachable object $v$ with $n$ individuals there are not $n+1$ individuals any two of which are distinct, distinctness implying literal distinctness, identity being reflexive. So the Infinity schema at type $e$ fails there, and with it the Axiom of Infinity at type $e$, which implies it in C (axiom-of-infinity-e-implies-infinity-e). A closed sentence holds at an arrow out of the evaluation object exactly when it holds at the identity arrow of the arrow's target (at the world seen, in a Kripke-style model), so the arrow into $v$ is a world at which the Axiom fails, and its necessitation fails at the evaluation point.

*General argument `arguments/finitely-many-individuals-somewhere`. It requires that Some object reachable from the evaluation point has finitely many individuals. Here: The site $C$ has one individual. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Holds Necessity of Arithmetic, Necessity of Second-Order Analysis.

Fix a reachable object $v$, and argue in $M_v$, where "set", "finite" and "number" have the sense of $M_v$. For any finite number of entities at $v$ some subgroup $H$ in the family fixes them all. If a relation is fixed by $H$ then so is its actual extension, and a set of tuples each of whose members is fixed by $H$ is an actual extension, as are all its subsets.

*Arithmetic.* Let $H$ fix the entities $\mathbf 0_\sigma$ and $\lambda YZ\, .\,Z=\operatorname{Suc}_\sigma Y$. The second relates each $Y$ to $\operatorname{Suc}_\sigma Y$ alone, identity being literal, so if $H$ fixes $Y$ it fixes $\operatorname{Suc}_\sigma Y$. The recursion $s_0=\mathbf 0_\sigma$, $s_{n+1}=\operatorname{Suc}_\sigma s_n$ is carried out in $M_v$, since the actual extension of that relation is a set of $M_v$, and by induction $H$ fixes every $s_n$. So the set of all $s_n$ is an actual extension; it contains $\mathbf 0_\sigma$ and is closed under $\operatorname{Suc}_\sigma$, and it is included in every actual extension with these two properties. It is therefore the extension of $\mathbb N_\sigma$ at $v$. All relations among the $s_n$ are actual extensions too, so $\operatorname{Sum}_\sigma$ and $\operatorname{Prod}_\sigma$ are given by the recursions of $M_v$. If $I_\sigma$ is true at $v$, then so is $I^*_\sigma$ ([[potential-infinity-forms]]), the $s_n$ are all different, and an arithmetical sentence at $\sigma$ is true at $v$ just in case it is true of the natural numbers of $M_v$. An arithmetical sentence is in particular an analytical one, so all the $M_v$ agree about it. Hence it is true at every reachable object where $I_\sigma$ is true, or false at every such object, and the Necessity of Arithmetic holds.

*Analysis.* Let $(N,0,S,X,E)$ be a real number structure at type $\sigma$ at $v$, and let $H$ fix its five members. Since $S$ gives each number one successor, $H$ fixes each term of the sequence that starts from $0$ and follows $S$; the set of these terms is an actual extension, so by leastness it is all of $N$. If $x$ is in $X$ and $h\in H$, then $hx$ is in $X$ and has the same members as $x$, so $hx=x$ by extensionality. Every set of numbers is an actual extension, so by fullness $X$ has exactly one member for each set, in $M_v$, of its numbers. The structure is thus isomorphic to the natural numbers of $M_v$ with all their sets. And every set in $M_v$ of tuples from $N$ and $X$ is an actual extension, so the second-order quantifiers of an analytical sentence range over all relations among the elements of the structure that $M_v$ contains. So the sentence is true of the structure at $v$ just in case it is true of the real numbers of $M_v$, whatever the structure and its type, and all the $M_v$ agree. So the Necessity of Second-Order Analysis holds. No choice is used, in the universe or in the $M_v$.

*General argument `arguments/mathematics-fixed-by-supported-extensions`. It requires that For each object $v$ reachable from the evaluation point there is a model $M_v$ of Zermelo set theory, which may be the universe of sets itself or an internal, even nonstandard, one, such that identity is literal at $v$ and, for any finite number of types, the domains of those types at $v$ are sets of $M_v$ and $M_v$ contains a group acting on them, and a nonempty family of its subgroups any two of which include a third, for which: (a) application at $v$ is preserved, $\bar x$ being in the actual extension of $R$ just in case $g\bar x$ is in that of $gR$; (b) every entity in these domains is fixed by all members of some subgroup in the family; (c) actual extensions are sets of $M_v$, and every set in $M_v$ of tuples from the domains that is fixed by all members of some subgroup in the family is the actual extension of an entity at $v$. Any two of the $M_v$ verify the same second-order analytical sentences of their own real numbers. The simplest case has the universe itself for every $M_v$ and a trivial group: every set of tuples is an actual extension at every reachable object. A closed sentence that is true at every reachable object is necessary at the evaluation point; in a model that is not literally an action model the reachable objects are to be so understood. Here: For each object take the universe itself, the group of the permutations of the site that fix $s$ and preserve the pairs, and its subgroups fixing a finite set of individuals. These permutations are moves that belong to every tree, so they act on the entities and preserve application. Each entity depends on a finite set of individuals, and any set of tuples fixed by one of the subgroups is an actual extension. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Axiom of Infinity (type t).

As for individuals (necessary-axiom-of-infinity-individuals), at type $t$. At the identity arrow of each reachable object $v$, with $\Phi$ of type $(tt)t$ holding there of exactly the properties of propositions with finite extension, $\lambda Y^{(tt)t}\, .\,\forall X^{tt}\, .\,YX\to\Phi X$ is in the domain, holds of $\mathbf 0_t$, and passes to successors, identity at $t$ being literal at $1_v$; so every finite cardinality holds only of properties with finite extension, and none holds of the universal property of propositions, whose extension is the infinite set of propositions at $v$. So the Axiom of Infinity at type $t$ holds at every reachable object, and its necessitation at the evaluation point.

*General argument `arguments/necessary-axiom-of-infinity-propositions`. It requires that At every object $v$ reachable from the evaluation point, and for $\sigma=e$ and $\sigma=t$: identity at type $\sigma$ is literal at the identity arrow of $v$, and some entity of type $(\sigma t)t$ in the domain at $v$ holds, at the identity arrow of $v$, of exactly those entities of type $\sigma t$ in the domain there whose extension at that arrow is finite. Extensional fullness at every object gives this, and so does codomain-intensions, the intension with value $S_U$ at every arrow into $U$ being in the domain for any sets $S_U$. Here: A set of tuples of entities of a site is an actual extension if it is unchanged by the permutations that fix some finite set of individuals, $s$ and the pairs. The set of the properties with finite extension is such a set, and so is the singleton of any entity, so identity is literal. It requires that There are infinitely many propositions at every object reachable from the evaluation point. Here: In the first version, for each $k$ the proposition that, once every $R$ has cancelled the $H_i$ it undoes, the last $H_i$ left is $H_k$. In the others, for each $k$ the proposition that one is at $B_k$ or its copy: one can always go there. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds B for pure sentences.

Let $\varphi$ be a closed pure sentence true at the evaluation point. Every world seen sees a world at which $\varphi$ is true, so $\Diamond\varphi$ is true at every world seen; that is, $\Box\Diamond\varphi$.

*General argument `arguments/pure-truths-recur-pure-b`. It requires that Every world seen from the evaluation point sees a world at which the same closed pure sentences are true as at the evaluation point: for instance one of the same object, or, where the later domains are ultrapowers, one of an ultrapower of that object. This is so in an action model if from the target of every arrow out of the evaluation object there is an arrow back to the evaluation object. (The model need not be an action model.) Here: From every object a map leads to the site of evaluation: in the first version the one that sends every individual to $s$, in the others any free map, after a move $r$ if one is not already at the level of the copies. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Grz.

$p$ is true at the evaluation point, and at every $p$-world it can be lost and then regained, so $\Box(\neg p\to\Box\neg p)$ fails at every $p$-world and Grz fails for $p$. This is the self-recurrence form of Grz, read off a single proposition.

*General argument `arguments/recurrent-proposition-grz`. It requires that Some proposition $p$ at the evaluation object contains the identity and recurs: after every arrow in $p$ there are a later arrow outside $p$ and a later arrow in $p$ after that. Here: In the first version, the proposition that no $H_i$ is left uncancelled, or the last one left has even number. In the others, the proposition that one is at the site at which the model is evaluated, or its copy. In each case one can always leave it and come back. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails McKinsey.

Every world sees a $p$-world and a $\neg p$-world, so $\Box\Diamond p\land\Box\Diamond\neg p$ holds, against McKinsey. This is split-by-a-point-mckinsey for a split proposition of any kind.

*General argument `arguments/split-proposition-mckinsey`. It requires that Some proposition $p$ at the evaluation object is split: after every arrow out of the evaluation object there are a later arrow in $p$ and a later arrow outside it. Here: In the first version, the proposition that, once every letter $R$ has cancelled the $H_i$ it undoes, there is a last $H_i$ left and its number is even: any sequence of moves can be continued by an $H_i$ with $i$ even and by one with $i$ odd, and every tree that defines necessity contains such continuations. In the others, the proposition that one is at the site $A$ or its copy. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*


## Sources

- **Astra via Kodsi, 26 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Finite matchings, 26 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/finite-matchings.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
