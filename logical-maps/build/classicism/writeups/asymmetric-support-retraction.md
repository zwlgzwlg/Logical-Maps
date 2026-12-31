# Retraction with asymmetric support

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **□Boolean Completeness (type t).** Necessarily, every property of propositions has a greatest lower bound.
- **Rigid Comprehension.** Every relation, including a proposition, is coextensive with a rigid one.
- **Gallin Extensional Comprehension.** Every relation is coextensive with one that is persistent and has a persistent pointwise negation. This is the source’s comparison with Gallin’s different rigidity convention.
- **Atomicity (type t).** Every non-bottom proposition has an atom below it.
- **B for sentences of Σ.** The B instance for every closed sentence of the language of the fixed signature Sigma.
- **B for pure sentences.** The B instance for every closed sentence in the pure language.
- **.3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **□.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **.2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **□.2.** Necessarily, whatever is possibly necessary is necessarily possible.
- **□Actuality.** Necessarily, there is a true proposition that entails every true proposition.
- **Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **□Potential Infinity (type e).** Necessarily, for every natural number there could be at least that many individuals.
- **Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **ND.** Distinct things of any type are necessarily distinct.
- **Strong Actuality.** There is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **□Strong Actuality.** Necessarily, there is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **□Truths are two-hat necessary.** Necessarily, every truth is two-hat necessary. In C this is the identity $\hat{\hat\Box}=\lambda p\, .\,p$.
- **¬ Atomicity.** Every non-bottom entity of each relational type has an atom below it.
- **¬ □Rigid Comprehension.** Necessarily, every relation, including a proposition, is coextensive with a rigid one.
- **¬ Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **¬ Potential Infinity (type t).** For every natural number, there could be at least that many propositions: each number counted at type $t$ possibly holds of some property of propositions.
- **¬ □Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **¬ Possible Infinity (type t).** Possibly there are not finitely many propositions: the Axiom of Infinity at this type, under a diamond.
- **¬ □Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type t).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Axiom of Infinity (type t).** There are not finitely many propositions. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.
- **¬ Grz.** The Grzegorczyk axiom: every truth could be true and necessarily impossible if false.
- **¬ Relational Choice.** Every serial binary relation has a functional subrelation.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **¬ □McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.

## Definition

The objects are $R$ and $T$, with arrows $h:R\to T$ and $j:T\to R$ such that $j\circ h=1_R$. The only individual at $R$ is $0$. The individuals at $T$ are $0$ and the infinite subsets of $\mathbb N$ whose complements are infinite; $h$ sends $0$ to $0$ and $j$ sends everything to $0$. Permutations of $\mathbb N$ act on the individuals at $T$ and so on entities of every type. An intension at $R$, which has an extension at $1_R$ and one at $h$, is admitted when it has finite [[external-support|support]]: some finite set of numbers is such that every permutation fixing each of them fixes both extensions. An intension at $T$ is admitted when its transport along $j$ is admitted at $R$; its actual extension is arbitrary. Evaluation is at $1_R$. Individual constants denote $0$ and relational constants the intension that is true everywhere.

*A member of the group Split returns, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Boolean Completeness (type t), Rigid Comprehension, Gallin Extensional Comprehension, Atomicity (type t). Fails Atomicity, □Rigid Comprehension.

The construction verifies □Boolean Completeness (type t), Rigid Comprehension, Gallin Extensional Comprehension, Atomicity (type t). It refutes Atomicity, □Rigid Comprehension.

*Write-up: [plenitude-and-necessary-rigid-comprehension-imply-scalar-atomicity](plenitude-and-necessary-rigid-comprehension-imply-scalar-atomicity.html). Address: `asymmetric-support-retraction#construction`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Fails Analytic Necessitism.

Let $\sigma$ be the type. The instance of Analytic Necessitism at $\sigma$ fails. Its antecedent is true at the evaluation point, since there is a real number structure at $\sigma$ at a reachable object. Its consequent would give a structure at the evaluation object that is necessarily a real number structure; its transport to each reachable object would then be a real number structure at $\sigma$ there, and at one of these objects there is none.

*General argument `arguments/analytic-necessitism-structures-come-and-go`. It requires that For some one type there is a real number structure at that type at some object reachable from the evaluation point, and none at another object that is the evaluation object or reachable from it. Here: The type is $e$. At $T$ the individuals include all infinite subsets of $\mathbb N$ with infinite complements, continuum many, and every set of tuples is an actual extension, so some of them make up a real number structure. At $R$ there is one individual. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds B for sentences of Σ, B for pure sentences.

The truth value of a closed sentence at an arrow $m$ is its truth value at the identity of the target of $m$ when each constant $c$ denotes the transport of its denotation along $m$. Let $P$ be a closed sentence of the language of Σ that is true at the evaluation point, let $h$ be any arrow out of the evaluation object, and take $k$ as in the condition. The target of $k\circ h$ is the evaluation object and every constant denotes there what it denotes at the evaluation point, so $P$ is true at $k\circ h$. Hence $\Diamond P$ is true at $h$. As $h$ was arbitrary, $\Box\Diamond P$. Pure sentences are a special case.

*General argument `arguments/arrows-back-fixing-names`. It requires that The model is an action model, its domains perhaps restricted. After every arrow $h$ out of the evaluation object, whatever its target, there is an arrow $k$ back to the evaluation object such that $k\circ h$ leaves the denotation of every constant of Σ unchanged. Here: $j\circ h=1_R$, and every arrow from $R$ to $T$ is $h$. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Potential Infinity (type t).

As for individuals (the argument boundedly-many-individuals), at type $t$. Let $n$ bound the number of propositions at the objects reachable from the evaluation point. The numeral $\operatorname{Suc}^{n+1}_t\mathbf 0_t$ denotes a finite cardinality, and at the identity arrow of a reachable object it holds of no property of propositions, a property it holds of having $n+1$ instances any two of which are distinct, hence literally distinct. A closed sentence holds at an arrow exactly when it holds at the identity arrow of the arrow's target, so at no world does that numeral hold of a property, and Potential Infinity (type $t$) fails. No choice is used.

*General argument `arguments/boundedly-many-propositions`. It requires that There is a natural number $n$ such that every object reachable from the evaluation point has at most $n$ propositions. Here: There are two arrows out of $R$ and three out of $T$, so $R$ has four propositions and $T$ at most eight. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Holds .3.

Suppose $\Box p\land\neg q$ holds at an arrow $h$ and $\Box q\land\neg p$ at $h^{\prime}$. They are comparable; if $h^{\prime}=m\circ h$, then $\Box p$ at $h$ gives $p$ at $h^{\prime}$, and if $h=m\circ h^{\prime}$, then $\Box q$ at $h^{\prime}$ gives $q$ at $h$. Either way a contradiction, so the no-branching form of .3 holds. No fullness is needed.

*General argument `arguments/comparable-dot-three`. It requires that Any two arrows $h,h^{\prime}$ out of the evaluation object are comparable: $h^{\prime}=m\circ h$ or $h=m\circ h^{\prime}$ for some arrow $m$. Here: The arrows out of $R$ are $1_R$ and $h$, and each follows the other. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds □.3.

The argument comparable-dot-three at the identity of every reachable object gives .3 there, so .3 is necessary.

*General argument `arguments/comparable-necessary-dot-three`. It requires that At every object reachable from the evaluation point, any two arrows out of it are comparable, one a left multiple of the other. Here: From $R$ there are $1_R$ and $h$, each of which follows the other. From $T$ there are $1_T$ and, after it, $j$ and $h\circ j$, each of which follows the other. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds .2.

Suppose $\Box p$ holds at an arrow $h$, so $p$ holds at every $m\circ h$. Every arrow $h^{\prime}$ has a later world $m^{\prime}\circ h^{\prime}=m\circ h$ in common with $h$, at which $p$ holds; so $\Box\Diamond p$ holds at the evaluation point. This is .2, and no fullness is needed.

*General argument `arguments/directed-dot-two`. It requires that Any two arrows $h,h^{\prime}$ out of the evaluation object have a common later world: $m\circ h=m^{\prime}\circ h^{\prime}$ for some arrows $m,m^{\prime}$. Here: The arrows out of $R$ are $1_R$ and $h$, and each follows the other. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Holds □.2.

The argument directed-dot-two at the identity of every reachable object gives .2 there, so .2 is necessary.

*General argument `arguments/directed-necessary-dot-two`. It requires that At every object reachable from the evaluation point, any two arrows $h,h^{\prime}$ out of it have a common later world, $m\circ h=m^{\prime}\circ h^{\prime}$ for some arrows $m,m^{\prime}$. Here: From $R$ there are $1_R$ and $h$, each of which follows the other. From $T$ there are $1_T$ and, after it, $j$ and $h\circ j$, each of which follows the other. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Fails □Axiom of Infinity (type e).

At the identity arrow of a reachable object $v$ with $n$ individuals there are not $n+1$ individuals any two of which are distinct, distinctness implying literal distinctness, identity being reflexive. So the Infinity schema at type $e$ fails there, and with it the Axiom of Infinity at type $e$, which implies it in C (axiom-of-infinity-e-implies-infinity-e). A closed sentence holds at an arrow out of the evaluation object exactly when it holds at the identity arrow of the arrow's target (at the world seen, in a Kripke-style model), so the arrow into $v$ is a world at which the Axiom fails, and its necessitation fails at the evaluation point.

*General argument `arguments/finitely-many-individuals-somewhere`. It requires that Some object reachable from the evaluation point has finitely many individuals. Here: $R$ has one individual. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Fails Possible Infinity (type t).

At a world with $n$ propositions, the numeral $\operatorname{Suc}^n_t\mathbf{0}_t$, a finite cardinality, holds of the universal property of propositions, so the Axiom of Infinity at type $t$ fails there. It fails at every world, so Possible Infinity at type $t$ fails.

*General argument `arguments/finitely-many-propositions-everywhere`. It requires that There are finitely many propositions at every object reachable from the evaluation point. Here: There are two arrows out of $R$ and three out of $T$, so $R$ has four propositions and $T$ at most eight. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-06.*

### Fails □Axiom of Infinity (type t).

As for individuals (finitely-many-individuals-somewhere), at type $t$: at the identity arrow of a reachable object with $n$ propositions the Infinity schema at type $t$ fails, and so does the Axiom of Infinity at type $t$, which implies it in C (axiom-of-infinity-t-implies-infinity-t); so its necessitation fails at the evaluation point.

*General argument `arguments/finitely-many-propositions-somewhere`. It requires that Some object reachable from the evaluation point has finitely many propositions. Here: There are two arrows out of $R$, and so four propositions. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Holds □Actuality.

At the evaluation object, and at the target $V$ of any arrow out of it, the proposition $\{1_V\}$ is in the domain. It is true, and every proposition true at $1_V$ contains $1_V$, so it entails every truth. So Actuality holds at every such object, and is necessary.

*General argument `arguments/identity-singletons-actuality`. It requires that At the evaluation object, and at the target of every arrow out of it, the singleton of the identity arrow is in the domain. Here: $\{1_R\}$ is fixed by every permutation of $\mathbb N$. At $T$ actual extensions are unrestricted, and $\{1_T\}$ has the transport $\bot$ along $j$. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Infinity Schema (type e), Axiom of Infinity (type e).

Let there be $n$ individuals at the evaluation object. The instance of the Infinity schema at type $e$ that asks for $n+1$ individuals, any two of them distinct, is false there: an individual is identical to itself, so individuals that are distinct in the sense of the object language are different members of the domain. The Axiom of Infinity at type $e$ implies every instance of the schema in C ([[axiom-of-infinity-e-implies-infinity-e]]), so it is false too. Nothing is assumed about the relational domains or about later objects, where there may be infinitely many individuals.

*General argument `arguments/infinity-fails-with-finitely-many-actual-individuals`. It requires that There are finitely many individuals at the evaluation object. (Later objects may have more.) Here: The only individual at $R$ is $0$. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Infinity Schema (type t), Axiom of Infinity (type t).

Let there be $n$ propositions at the evaluation object. The instance of the Infinity schema at type $t$ that asks for $n+1$ propositions, any two of them distinct, is false there, since a proposition is identical to itself and so propositions that are distinct in the sense of the object language are different members of the domain. The Axiom of Infinity at type $t$ implies every instance of the schema in C ([[axiom-of-infinity-t-implies-infinity-t]]), so it is false too. The domains need not be full. (For full action models this is the argument [[finitely-many-propositions]].)

*General argument `arguments/infinity-fails-with-finitely-many-actual-propositions`. It requires that There are finitely many propositions at the evaluation object. (Later objects may have more, and the model need be neither full nor literally an action model.) Here: There are two arrows out of $R$, and so four propositions. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Necessity of Arithmetic, Necessity of Second-Order Analysis.

Fix a reachable object $v$, and argue in $M_v$, where "set", "finite" and "number" have the sense of $M_v$. For any finite number of entities at $v$ some subgroup $H$ in the family fixes them all. If a relation is fixed by $H$ then so is its actual extension, and a set of tuples each of whose members is fixed by $H$ is an actual extension, as are all its subsets.

*Arithmetic.* Let $H$ fix the entities $\mathbf 0_\sigma$ and $\lambda YZ\, .\,Z=\operatorname{Suc}_\sigma Y$. The second relates each $Y$ to $\operatorname{Suc}_\sigma Y$ alone, identity being literal, so if $H$ fixes $Y$ it fixes $\operatorname{Suc}_\sigma Y$. The recursion $s_0=\mathbf 0_\sigma$, $s_{n+1}=\operatorname{Suc}_\sigma s_n$ is carried out in $M_v$, since the actual extension of that relation is a set of $M_v$, and by induction $H$ fixes every $s_n$. So the set of all $s_n$ is an actual extension; it contains $\mathbf 0_\sigma$ and is closed under $\operatorname{Suc}_\sigma$, and it is included in every actual extension with these two properties. It is therefore the extension of $\mathbb N_\sigma$ at $v$. All relations among the $s_n$ are actual extensions too, so $\operatorname{Sum}_\sigma$ and $\operatorname{Prod}_\sigma$ are given by the recursions of $M_v$. If $I_\sigma$ is true at $v$, then so is $I^*_\sigma$ ([[potential-infinity-forms]]), the $s_n$ are all different, and an arithmetical sentence at $\sigma$ is true at $v$ just in case it is true of the natural numbers of $M_v$. An arithmetical sentence is in particular an analytical one, so all the $M_v$ agree about it. Hence it is true at every reachable object where $I_\sigma$ is true, or false at every such object, and the Necessity of Arithmetic holds.

*Analysis.* Let $(N,0,S,X,E)$ be a real number structure at type $\sigma$ at $v$, and let $H$ fix its five members. Since $S$ gives each number one successor, $H$ fixes each term of the sequence that starts from $0$ and follows $S$; the set of these terms is an actual extension, so by leastness it is all of $N$. If $x$ is in $X$ and $h\in H$, then $hx$ is in $X$ and has the same members as $x$, so $hx=x$ by extensionality. Every set of numbers is an actual extension, so by fullness $X$ has exactly one member for each set, in $M_v$, of its numbers. The structure is thus isomorphic to the natural numbers of $M_v$ with all their sets. And every set in $M_v$ of tuples from $N$ and $X$ is an actual extension, so the second-order quantifiers of an analytical sentence range over all relations among the elements of the structure that $M_v$ contains. So the sentence is true of the structure at $v$ just in case it is true of the real numbers of $M_v$, whatever the structure and its type, and all the $M_v$ agree. So the Necessity of Second-Order Analysis holds. No choice is used, in the universe or in the $M_v$.

*General argument `arguments/mathematics-fixed-by-supported-extensions`. It requires that For each object $v$ reachable from the evaluation point there is a model $M_v$ of Zermelo set theory, which may be the universe of sets itself or an internal, even nonstandard, one, such that identity is literal at $v$ and, for any finite number of types, the domains of those types at $v$ are sets of $M_v$ and $M_v$ contains a group acting on them, and a nonempty family of its subgroups any two of which include a third, for which: (a) application at $v$ is preserved, $\bar x$ being in the actual extension of $R$ just in case $g\bar x$ is in that of $gR$; (b) every entity in these domains is fixed by all members of some subgroup in the family; (c) actual extensions are sets of $M_v$, and every set in $M_v$ of tuples from the domains that is fixed by all members of some subgroup in the family is the actual extension of an entity at $v$. Any two of the $M_v$ verify the same second-order analytical sentences of their own real numbers. The simplest case has the universe itself for every $M_v$ and a trivial group: every set of tuples is an actual extension at every reachable object. A closed sentence that is true at every reachable object is necessary at the evaluation point; in a model that is not literally an action model the reachable objects are to be so understood. Here: Take the universe itself at each object. At $T$ every set of tuples is an actual extension. At $R$ the group is that of the permutations of $\mathbb N$, with the subgroups fixing finitely many numbers, and a set of tuples with such a support is the actual extension of the intension that is empty at $h$. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Potential Infinity (type e).

Let $v$ be an object reachable from the evaluation point, and $u$ an object with infinitely many individuals to which $v$ has an arrow. The Axiom of Infinity at type $e$ holds at the identity arrow of $u$, by the argument necessary-axiom-of-infinity-individuals at the reachable object $u$: the entity of type $(et)t$ holding of exactly the properties with finite extension there confines the finite cardinalities to such properties, and the universal property has infinite extension. A closed sentence holds at an arrow exactly when it holds at the identity arrow of the arrow's target, so the Axiom holds at the arrow from $v$ to $u$, and Possible Infinity (type $e$) holds at the identity arrow of $v$. Potential Infinity (type $e$) follows from it in C ([[possible-infinity-e-implies-potential-infinity-e]]), and the model is a model of C. So Potential Infinity holds at the identity arrow of every reachable object, and its necessitation at the evaluation point. No choice is used.

*General argument `arguments/necessary-potential-infinity-individuals`. It requires that At every object $v$ reachable from the evaluation point, and for $\sigma=e$ and $\sigma=t$: identity at type $\sigma$ is literal at the identity arrow of $v$, and some entity of type $(\sigma t)t$ in the domain at $v$ holds, at the identity arrow of $v$, of exactly those entities of type $\sigma t$ in the domain there whose extension at that arrow is finite. Extensional fullness at every object gives this, and so does codomain-intensions, the intension with value $S_U$ at every arrow into $U$ being in the domain for any sets $S_U$. Here: At $R$ the property that holds, at every arrow, of just those properties whose extension is finite is fixed by every permutation of $\mathbb N$, and the property of being a given entity has the support of that entity. At $T$ actual extensions are unrestricted. It requires that Every object reachable from the evaluation point has an arrow to an object with infinitely many individuals. Here: $T$ can be reached from both objects, and has infinitely many individuals. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Holds Possible Infinity (type e).

The evaluation object has an arrow to an object $u$ with infinitely many individuals. By the argument necessary-axiom-of-infinity-individuals, applied at $u$ alone, the Axiom of Infinity at type $e$ holds at the identity arrow of $u$, and with it the Infinity schema. So it is possible at the evaluation point that they hold.

*General argument `arguments/possible-infinity-individuals-eventually-everywhere`. It requires that At every object $v$ reachable from the evaluation point, and for $\sigma=e$ and $\sigma=t$: identity at type $\sigma$ is literal at the identity arrow of $v$, and some entity of type $(\sigma t)t$ in the domain at $v$ holds, at the identity arrow of $v$, of exactly those entities of type $\sigma t$ in the domain there whose extension at that arrow is finite. Extensional fullness at every object gives this, and so does codomain-intensions, the intension with value $S_U$ at every arrow into $U$ being in the domain for any sets $S_U$. Here: At $R$ the property that holds, at every arrow, of just those properties whose extension is finite is fixed by every permutation of $\mathbb N$, and the property of being a given entity has the support of that entity. At $T$ actual extensions are unrestricted. It requires that Every object reachable from the evaluation point has an arrow to an object with infinitely many individuals. Here: $T$ can be reached from both objects, and has infinitely many individuals. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-31.*

### Holds Possible Infinity (type e).

Let $v$ be the reachable object with infinitely many individuals, and $\Phi$ the entity of type $(et)t$ there whose actual extension is the set of properties with finite actual extension. As a term with the parameter $\Phi$ defines it, there is at $v$ an entity $W:=\lambda Y\, .\,\forall X\, .\,YX\to\Phi X$. It holds of $\mathbf 0_e$, and identity being literal at $v$ it holds of $\operatorname{Suc}_eY$ whenever it holds of $Y$, since removing one instance from a property with infinite actual extension leaves an infinite one. So at $v$ every finite cardinality holds only of properties with finite actual extension, and none holds of the universal property: the Axiom of Infinity at type $e$ is true at $v$, and is therefore possible at the evaluation point.

*General argument `arguments/possible-infinity-infinitely-many-individuals-somewhere`. It requires that At some object $v$ reachable from the evaluation point there are infinitely many individuals, identity at type $e$ is literal, and some entity of type $(et)t$ has as its actual extension exactly the properties whose actual extensions are finite (as when every set of tuples, or every suitably supported one, is an actual extension at $v$). What is true at $v$ is possible at the evaluation point. Here: At $T$ the individuals include all infinite subsets of $\mathbb N$ with infinite complements, and every set of tuples is an actual extension. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the universal relation of its type, which is the top element. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Grz.

$p$ is true at the evaluation point, and at every $p$-world it can be lost and then regained, so $\Box(\neg p\to\Box\neg p)$ fails at every $p$-world and Grz fails for $p$. This is the self-recurrence form of Grz, read off a single proposition.

*General argument `arguments/recurrent-proposition-grz`. It requires that Some proposition $p$ at the evaluation object contains the identity and recurs: after every arrow in $p$ there are a later arrow outside $p$ and a later arrow in $p$ after that. Here: $\{1_R\}$: go along $h$ and return by $j$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails Relational Choice.

Suppose $S$ is a functional subrelation of $U$ at the evaluation object. Take the $x$ that the condition gives for $S$. Since $S$ is functional, it relates $x$ to exactly one $y$, and $U$ relates $x$ to $y$, as $S$ is a subrelation of $U$. Let $\pi$ be the permutation given for this $y$. It preserves the extension of $S$ and fixes $x$, so $S$ also relates $x$ to $\pi y$, and $\pi y\ne y$. So $S$ is not functional. But $U$ is serial, so Relational Choice fails at the evaluation object for $U$. In the first usual case, $U$ is $\lambda Xy\, .\,Xy\lor\neg\exists z\, .\,Xz$, a closed term, and $x$ is defined from $a$ and $b$, so both are in the domains of any model; $\pi$ comes from a symmetry of the model and exchanges $a$ and $b$, and so fixes $x$.

*General argument `arguments/relational-choice-movable-outputs`. It requires that There is an entity $U$ of some type $\sigma\tau t$ at the evaluation object that relates everything there to something, such that for every entity $S$ of that type some $x$ of type $\sigma$ has the following property: each $y$ to which $U$ relates $x$ is sent to something else by some permutation $\pi$ of the domains that fixes $x$ and preserves the extension of $S$ there. (Two usual cases. If two distinct entities $a$ and $b$ of one type are exchanged by a symmetry of the model (an arrow, or a member of an external group) that preserves the extension of $S$, let $U$ relate a property $X$ to its instances, or to everything if it has none, and let $x$ be $\lambda z(z=a\lor z=b)$, which such a symmetry fixes because it is defined from $a$ and $b$ symmetrically. And if $S$ is always fixed by the symmetries that fix some small set, it is enough that some $\pi$ among these fixes $x$ and moves $y$.) Here: Let the finite set $J$ of numbers support $S$ and exchange two numbers $m,n$ outside it. This moves the property at $R$ that is empty at $1_R$ and holds, at $h$, of the individuals containing $m$ to the same property for $n$. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, after Cian Dorr’s observation that a choice over the individuals cannot be finitely pinned down; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds ND.

The action of an arrow out of the evaluation object is undone by the action of its retraction, so it is injective at every type, and ND holds there (Proposition 3.24(i)).

*Source: Classicism, §3.5, Proposition 3.24(i). General argument `arguments/retractions`. It requires that Every arrow out of the evaluation object has a retraction: an arrow back after which it composes to the identity. Here: $j\circ h=1_R$. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-06.*

### Fails McKinsey.

Every world sees a $p$-world and a $\neg p$-world, so $\Box\Diamond p\land\Box\Diamond\neg p$ holds, against McKinsey. This is split-by-a-point-mckinsey for a split proposition of any kind.

*General argument `arguments/split-proposition-mckinsey`. It requires that Some proposition $p$ at the evaluation object is split: after every arrow out of the evaluation object there are a later arrow in $p$ and a later arrow outside it. Here: $\{1_R\}$: after either arrow one can return to $1_R$, and then go along $h$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □McKinsey.

The argument split-proposition-mckinsey at the identity of that object refutes McKinsey there; an arrow into it is a world at which McKinsey fails.

*General argument `arguments/split-proposition-necessary-mckinsey`. It requires that At some object reachable from the evaluation point, some proposition is split, as in split-proposition. Here: $\{1_R\}$ at $R$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds Strong Actuality, □Strong Actuality.

Let $V$ be the evaluation object or the target of an arrow out of it, and $w:=\{1_V\}$, in the domain at $V$. It is true at $1_V$. Under an arrow $f$ out of $V$ it becomes $\{k : k\circ f=1_V\}$, the set of retractions of $f$, which has at most one member and so lies below $q$ or below $\neg q$ for every proposition $q$ at $f$'s target. So Strong Actuality holds at $1_V$. A closed sentence holds at an arrow iff it holds at the identity of the arrow's target, so Strong Actuality holds at every world after the evaluation point, and □Strong Actuality holds there.

*General argument `arguments/strong-actuality-unique-retractions`. It requires that At the evaluation object, and at the target of every arrow out of it, the singleton of the identity arrow is in the domain. Here: $\{1_R\}$ is fixed by every permutation of $\mathbb N$. At $T$ actual extensions are unrestricted, and $\{1_T\}$ has the transport $\bot$ along $j$. It requires that At the evaluation object, and at the target of every arrow out of it, every arrow out of that object has at most one retraction. Here: The left inverse of $h$ is $j$, the only arrow from $T$ to $R$; and $j$ and $h\circ j$ have none. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-06.*

### Holds □Truths are two-hat necessary.

Let $V$ be the evaluation object or the target of an arrow out of it, let $p$ be true at $1_V$, and let $w:=\{1_V\}$, which is in the domain, is true and entails $p$. Let $h\neq1_V$ be an arrow from $V$ to $U$. The proposition $v:=\{1_U\}$ is true at $h$. Suppose that at some later arrow $k\circ h$ the proposition $w$ is true and $v$ is possible. Then $k\circ h=1_V$, and some $l$ has $l\circ k=1_U$. So $k$ has a right inverse $h$ and a left inverse $l$; these are therefore equal, and $h$ is invertible, contrary to the condition. So at $h$ it is necessary that if $v$ is possible, $w$ is false: at $h$, $\neg w$ is ND-necessary, that is, $w$ is not ND-possible. Hence $w$ is ND-possible only at $1_V$, where $p$ is true, and $w$ witnesses that $p$ is two-hat necessary. So at each such object every truth is two-hat necessary.

*General argument `arguments/two-hat-necessity-trivial-isomorphisms`. It requires that At the evaluation object, and at the target of every arrow out of it, the singleton of the identity arrow is in the domain. Here: $\{1_R\}$ is fixed by every permutation of $\mathbb N$. At $T$ actual extensions are unrestricted, and $\{1_T\}$ has the transport $\bot$ along $j$. It requires that Out of every object reachable from the evaluation point, the identity is the only invertible arrow. Here: $j\circ h=1_R$, but $h\circ j\neq1_T$. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Classifying current truth and transferring scalar atomicity, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/asymmetric-support-retraction.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
