# Symmetric ideally-full model: N and a point, all maps [one individual]

<p class='cert'>Model — Source: Misc.; produced by Cian Dorr, 29 October 2026 (the construction); Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 29 October 2026 (the verification); recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 29 October 2026.</p>

## Package

- **BF.** The Barcan Formula at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **□Boolean Completeness (type t).** Necessarily, every property of propositions has a greatest lower bound.
- **Truths are ND-necessary.** Every truth is ND-necessary, that is, necessary under the distinctness-preserving modality.
- **□Truths are two-hat necessary.** Necessarily, every truth is two-hat necessary. In C this is the identity $\hat{\hat\Box}=\lambda p\, .\,p$.
- **□Self-atoms are atoms.** Necessarily, at each relational type, every self-atom is an atom.
- **□Self-atoms are strong atoms.** Necessarily, at each relational type, every self-atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **Axiom of Infinity (type t).** There are not finitely many propositions. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **Boolean Completeness.** Every property of entities of a relational type has a greatest lower bound in that type.
- **Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.
- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **.2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **□.2.** Necessarily, whatever is possibly necessary is necessarily possible.
- **□Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.
- **B for pure sentences.** The B instance for every closed sentence in the pure language.
- **B for sentences of Σ.** The B instance for every closed sentence of the language of the fixed signature Sigma.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **¬ □BF (type t).** Necessarily, if every proposition necessarily has a property, then necessarily every proposition has it.
- **¬ Atomicity (type t).** Every non-bottom proposition has an atom below it.
- **¬ Actuality.** There is a true proposition that entails every true proposition.
- **¬ Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **¬ □Two-hat necessities are ND-necessary.** Necessarily, whatever is two-hat necessary is ND-necessary: the distinctness-preserving modality agrees with its hat. In C this is the identity $\hat{\hat\Box}=\Box_{\ne}$.
- **¬ Atomlessness.** Atomlessness in the displayed closed propositional formulation.
- **¬ .3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ □.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ □Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **¬ □Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **¬ Intensional Choice.** If a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ Irrecoverability.** Every truth could be true in such a way that, once it has been given up, it can be regained only at worlds from which everything now true is still possible.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

A symmetric ideally-full model in the sense of Dorr's draft (Definitions 15–18): each object $V$ carries a group $G_V$ of arrows $V\to V$, its [[symmetry-constraint|symmetries]], the arrows act on a base of points (usually the individuals), and the pinning sets at each object are its finite sets of base points. The relational domains hold exactly the symmetric intensions [[pinning|pinned down]] by a finite set.

A symmetric ideally-full model on two objects, $W_0$ with base $\mathbb N$ and $W_1$ with base $\{0\}$, the arrows being all maps between the bases; write $!$ for the arrow $W_0\to W_1$ and $c_n$ for the arrow $W_1\to W_0$ with value $n$. The symmetry group is $\operatorname{Sym}(\mathbb N)$ at $W_0$ and trivial at $W_1$. Both objects carry the ideal of finite sets. Evaluation point: $1_{W_0}$. Without the symmetry this is [[finite-support-two-object-all-maps]].

Individuals, fixed for this record: there is a single individual at every object. The arrows still act on the base as the construction says, and the base still supplies the pinning sets and the symmetry groups.

Interpretation of Σ, fixed for this record: every constant of Σ is relational, and each denotes the top element of its type.

*A member of the group Symmetric ideally-full models, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Fails McKinsey.

Every world sees $!$ and a constant $k_n=c_n\circ!$. The set $\{!\}$ is a proposition, symmetric because the symmetry group at $W_1$ is trivial and pinned down by the empty set; every world sees it and its negation, and McKinsey fails.

*Address: `symmetric-two-object-all-maps-individuals-singleton#point-cluster-mckinsey`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Holds BF.

At every type, at $W_0$. If $\forall x\,\Box Fx$ with $F$ pinned down by $S$, and $y$ is an entity at the target of an arrow $h$, choose an arrow $h^{\prime}$ agreeing with $h$ on $S$ that is surjective, a map being changeable off a finite set; by the section construction of the group's argument barcan-surjective, $y=h^{\prime}\cdot x$ for some entity $x$ at $W_0$, so $y$ is in $F_{h^{\prime}}$, which is $F_h$.

*Write-up: [symmetric-two-object-all-maps](symmetric-two-object-all-maps.html). Address: `symmetric-two-object-all-maps-individuals-singleton#barcan-at-root`. By Cian Dorr, 29 October 2026 (the construction); Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 29 October 2026 (the verification).*

### Fails □BF (type t).

At $W_1$ symmetry forces a proposition to contain all the $c_n$ or none, so there are four propositions, and their transports along any $c_n$ are $\varnothing$, $\{!\}$, the arrows $W_0\to W_0$, and these with $!$. The property with all four at $1_{W_1}$ and those four transports at each $c_n$ is symmetric and pinned down by $\varnothing$, so every proposition at $W_1$ necessarily has it; but at $c_0$ the proposition $\{f:f(0)=f(1)\}$ does not. So BF at type $t$ fails at $W_1$, which $!$ reaches.

*Write-up: [symmetric-two-object-all-maps](symmetric-two-object-all-maps.html). Address: `symmetric-two-object-all-maps-individuals-singleton#barcan-fails-at-point`. By Cian Dorr, 29 October 2026 (the construction); Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 29 October 2026 (the verification).*

### Holds □Boolean Completeness (type t). Fails Atomicity (type t), Actuality.

A proposition at $W_0$ pinned down by $S$ is, by symmetry, a set of patterns of identification on $S$ together with a bit for $!$: the part over $W_0$ is atomless, a pattern on $S$ splitting into its extensions to $S\cup\{a\}$, and the atom $\{!\}$ is false; so Atomicity (type $t$) and Actuality fail. Boolean Completeness holds at $W_0$ (the group's argument, with the hull conditions), and at $W_1$, which has four propositions, at type $t$; so it holds at type $t$ at every world.

*Write-up: [symmetric-two-object-all-maps](symmetric-two-object-all-maps.html). Address: `symmetric-two-object-all-maps-individuals-singleton#propositions`. By Cian Dorr, 29 October 2026 (the construction); Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 29 October 2026 (the verification).*

### Fails Mathematical Possibilism.

The singleton exit is the sole atom. The cylinder of any endomap with a fixed finite restriction splits on a fresh equality of images. Mathematical Possibilism would require arbitrarily many propositional atoms by representing the finite power algebras.

*Write-up: [finite-scalar-atoms-exclude-mathematical-possibilism](finite-scalar-atoms-exclude-mathematical-possibilism.html). Address: `symmetric-two-object-all-maps-individuals-singleton#finite-scalar-atom-obstruction`. By OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, 2026-11-27.*

### Holds Truths are ND-necessary, □Truths are two-hat necessary. Fails □Two-hat necessities are ND-necessary.

Let $p$ be true at $1_{W_0}$ and pinned down by the finite set $N$, which we may take to have at least two members. Let $q$ be true at the maps into $W_0$ that are one-to-one on $N$. If $q$ is possible at $h$, then $h$ is a map into $W_0$ that is one-to-one on $N$, so it agrees on $N$ with a permutation, and $p$ is true at $h$. So every truth at $W_0$ is ND-necessary. At $W_1$ the proposition $a:=\{1_{W_1}\}$ is true and entails every truth. It is possible at every world, since $!\circ c_n=1_{W_1}$, so only what is necessary is ND-necessary there, and $a$ is not. At $c_n$, $a$ becomes $\{!\}$, which is false at $1_{W_0}$, so that its negation is ND-necessary there, by what has been shown. So $a$ is ND-possible only at $1_{W_1}$, and it witnesses that every truth at $W_1$ is two-hat necessary.

*Address: `symmetric-two-object-all-maps-individuals-singleton#truths-nd-necessary`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-31.*

### Fails Atomlessness.

$\{!\}$ is a proposition at $W_0$, being pinned down by $\emptyset$, and an atom.

*Address: `symmetric-two-object-all-maps-individuals-singleton#atom-into-the-point`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-31.*

### Holds □Self-atoms are atoms, □Self-atoms are strong atoms.

No atom at $W_0$ is true at $1_{W_0}$: if $p$ is true there and pinned down by the finite set $N$, it is true at maps that are one-to-one on $N$ and give two points outside $N$ the same image, and at $1_{W_0}$. So a self-atom $X$ of a relational type, at either object, has no instances at an arrow into $W_0$. There is just one arrow into $W_1$, at which $X$ becomes an atom, so $X$ has a single instance there. So it is an atom. After any arrow into $W_0$ it again has a single instance, at $!$, and after any arrow into $W_1$ a single one, at $1_{W_1}$. So it is a strong atom.

*Address: `symmetric-two-object-all-maps-individuals-singleton#self-atoms-at-the-point`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-31.*

### Holds Axiom of Infinity (type t).

The propositions $C_{n,m}:=\{h : hn=hm\}$, that an arrow collapses $n$ and $m$, are symmetric, since relabelling the individuals of a world by a member of the symmetry group keeps identities among them, and each is pinned down by $\{n,m\}$; by the condition infinitely many of them are pairwise distinct, so there are infinitely many propositions. The set of numerals at type $t$ is fixed by every arrow, hence symmetric and pinned down by the empty set, so finite cardinality is standard and no finite cardinality holds of the universal property.

*From the group *Symmetric ideally-full models*, shared argument `symmetric-ideally-full#axiom-of-infinity-t`. It requires that There are infinitely many pairs of individuals such that, for any two of these pairs, some arrow collapses the one and not the other. Here: The pairs $\{2k,2k+1\}$; for any two of them some map of $\mathbb N$ collapses the one and is injective elsewhere. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Replaces the members' argument of 20 September (Claude Fable 5.1), which used the propositions $\{h : hn=n\}$ that an arrow fixes a given individual. Those are not symmetric when the symmetry group moves $n$: symmetry asks that $h\in p$ imply $g\circ h\in p$, and $(g\circ h)n=gn$.

### Holds Boolean Completeness.

At every relational type: a property $F$ of type-$\tau$ entities has a least upper bound, the union of the hulls of its instances. Let $F$ be pinned down by $N\supseteq M_0$. For each instance $u$ of $F$ at the identity, its hull is the closure of $u$ under the arrows that $N$ does not separate from the identity, transported along the arrows agreeing with the identity on $N$; it is symmetric, pinned down by $N$ (by (B1), which splices an arrow agreeing with $h'$ on the instance's pinning set with $h$ on $N$), and an upper bound of $u$. Every upper bound $z$ of all the instances, pinned down by $N'$, contains every hull: given a member of a hull, (B2) supplies a symmetry fixing $N$ and moving the instance's pinning set off $N'$, whose image is again an instance (by the orbit lemma, Lemma 35), lying under $z$; and $z$, pinned down by $N'$, cannot tell the moved instance's tuple from the original. The union of the hulls is pinned down by $N$ and symmetric, so it is in the domain, and it is the least upper bound.

*Source: Boolean Completeness does not imply Rigid Comprehension, Theorem 36, p. 18; Corollary 37, p. 19. From the group *Symmetric ideally-full models*, shared argument `symmetric-ideally-full#boolean-completeness`. It requires that There is a finite set $M_0$ of individuals at the evaluation object such that: (B1) for every finite $M\supseteq M_0$ and every arrow $h$ from the evaluation object to itself that $M$ does not separate (some arrow $k\notin G$ agrees with $h$ on $M$, or $h\in G$), every arrow $h'$ agreeing with $h$ on $M$, and finite $P,Q$ with $P\cap Q\subseteq M$, some arrow agrees with $h'$ on $P$ and with $h$ on $Q$; and (B2) for finite $N\supseteq M_0$ and finite $P,Q$, some member of the symmetry group fixes $N$ pointwise and moves every member of $P$ outside $N$ off $Q$. The arrows in (B1) go from the evaluation object to any one object, and $M$ separates $h$ when every arrow agreeing with $h$ on $M$ is a member of the symmetry group of the evaluation object. These are the hypotheses of Dorr's main theorem (draft, Definitions 28–30, Theorem 36). Here: With $M_0=\varnothing$: (B1) every map of $\mathbb N$ is an arrow, so prescriptions agreeing with $h^{\prime}$ on $P$ and with $h$ on $Q$, which agree on $P\cap Q\subseteq M$, extend to an arrow, and there is only one arrow into $W_1$; (B2) a permutation fixing $N$ pointwise moves the finitely many points of $P$ outside $N$ off $Q$. By Cian Dorr, 2026-09-19.*

*Revised 2026-10-06 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The draft's main theorem, which the all-surjections and collapse-pair models each applied in an argument of their own, stated once; what each member does to meet its hypotheses is its reason for meeting hull-conditions. Proved in Lean (SymBase.lub_of_hull).

*Revised 2026-10-06 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* No longer requires one-object-action-model: as the draft notes (proof of Proposition 40), nothing in the theorem uses a single object, pinning, separation, amalgamability and hulls all quantifying over arrows with a fixed target; the condition hull-conditions now says so.

### Holds Analytic Necessitism, Second-Order Analytic Necessitism.

Every instance; the several-object form of analytic-necessitism-symmetric-few-fixed-entities (write-up, §§1, 4 and 6). At types $e$, $t$ and $e^mt$ the instances are vacuous by the second condition. Every other type is $\bar\sigma t$ with an argument type $\sigma_i$ that is $t$ or relational. At an object $U$ with a sequence $p^U_n$ as in the third condition, the entities $\lambda\bar x\,.\,p^U_n$ of type $\sigma_i$ lie in pairwise distinct orbits $O^U_n$ under transport by $G_U$; let $S^U_A$ be the set of $\bar\sigma$-tuples at $U$ whose $i$th entry lies in $O^U_n$ for some $n\in A$, and at the other objects let $S^U_A$ be empty. Each $S^U_A$ is closed under transport by $G_U$, so the intension $d_A$ whose extension at every arrow into $U$ is $S^U_A$ is in the domain. Its transport along an arrow into $U'$ is the like intension at $U'$; these are pairwise distinct for distinct $A$, an object with a sequence being reachable from $U'$. The relations whose extension at an arrow into $U$ is a set of tuples of the $d_A$ of $U$, and the properties of those relations, depend only on the codomain, with values closed under $G_U$ (a member of $G_U$ carries the $d_A$ of $U$ to itself), so they are in the domain. The $d_A$ thus carry a structure that is at every arrow an isomorphic copy of the numbers and their sets, a real number structure there, rigid, with necessarily distinct numbers and reals and with represented powers of every arity. So Analytic Necessitism and its second-order form hold. No choice is used.

*Write-up: [analytic-necessitism-instance-by-instance](analytic-necessitism-instance-by-instance.html). General argument `arguments/analytic-necessitism-invariant-codomain-intensions`. It requires that The model is an action model, its domains perhaps restricted, with tables compared exactly (not only up to a filter). Write $G_U$ for the symmetry group of an object $U$ (its identity alone in a model without symmetries), a group of arrows $U\to U$ acting on the domains at $U$ by transport. At every object reachable from the evaluation point the domain of each relational type holds every intension whose value at an arrow depends only on the arrow's codomain $U$ and is a set of tuples of entities at $U$ closed under transport by $G_U$; and identity at every type is literal at the identity arrow of the evaluation object. Here: Every pinning ideal contains $\varnothing$, and an intension whose value at an arrow depends only on the arrow's codomain is pinned down by $\varnothing$; if its value at each arrow into $U$ is closed under transport by $G_U$ it is symmetric, so it is in the domain at every object. The haecceity $j\mapsto\{j\cdot x\}$ of an entity of any type is symmetric and pinned down by the set pinning $x$, and two entities are identical at an identity arrow only if equal, so identity is literal there. It requires that At no object reachable from the evaluation point is there a real number structure at type $e$, at type $t$, or at a type $e^mt$ with $m\ge1$: as at an object with finitely many entities of these types, or at one whose entities are symmetric and finitely pinned and where only finitely many entities of each of these types are fixed by the symmetries fixing any given finite set of points (including some fixed finite set) pointwise (write-up analytic-necessitism-instance-by-instance, Lemma 6). Here: At $W_1$ these types have finitely many entities: the arrows out of it are its identity and the $c_n$, a symmetric proposition contains $c_n$ together with every $c_{g(n)}$, $g$ a symmetry of $W_0$, there is one individual, and an entity of type $e^mt$ is determined by whether it contains the one tuple tagged at the identity and by a set of orbits, under the symmetries of $W_0$, of tuples $(\bar x,n)$ tagged at $c_n$, of which there are finitely many. At $W_0$ every entity is symmetric and pinned down by a finite set, and Lemma 6 of the write-up analytic-necessitism- instance-by-instance applies with $F_0=\varnothing$: let $F$ be finite and let a proposition $p$, pinned down by $N$, be fixed by the permutations fixing $F$ pointwise; it is then pinned down by $g(N)$ for each such $g$; taking $g$ with $g(N)\cap N\subseteq F$, any two maps $k,k^{\prime}$ of $\mathbb N$ agreeing on $F$ are joined by a map agreeing with $k$ on $N$ and with $k^{\prime}$ on $g(N)$, so $p$ is pinned down by $F$ and, being symmetric, is one of finitely many: a set of classes of maps $F\to\mathbb N$ under composition with permutations, with or without the arrow into $W_1$. Likewise an entity of type $e^mt$ fixed by them is pinned down by $F$, with its extension at $k$ invariant under the permutations fixing $k(F)$ pointwise; and the individuals fixed by them are the members of $F$. It requires that Write $G_U$ for the symmetry group of an object $U$. At some of the objects $U$ reachable from the evaluation point a sequence $p^U_1,p^U_2,\dots$ of propositions is given no two of which are carried to one another by transport along a member of $G_U$, and from every reachable object such an object is reachable. Here: At $W_0$, which is reachable from $W_1$: the propositions $E_n$ ($n\ge1$) that the arrow is constant on $\{0,\dots,n\}$, symmetric and pinned down by that set. Transport along a permutation $g$ carries being constant on $N$ to being constant on $g(N)$, and these differ for sets $N\ne N^{\prime}$ with at least two members, a map of $\mathbb N$ constant on $N$ and injective off it with other values there being constant on no set not included in $N$. So $E_n$ and $E_m$ are in different orbits for $n\ne m$. By Claude Fable 5.2 (Anthropic), prompted by Cian Dorr; the codomain-intension construction at the relational types with rich argument tuples was suggested by Cian Dorr, 2026-12-12.*

### Holds Arithmetic Necessitism.

As the argument arithmetic-necessitism-extensionally-full, with the property of being a numeral supplied by pinning. The intension $Z$ whose value at each arrow $k$ out of the evaluation object is the set of numerals $\mathbf 0_\sigma,\operatorname{Suc}_\sigma\mathbf 0_\sigma,\ldots$ at the target of $k$ is pinned down by the empty set, its value depending on the arrow only through its target, and is symmetric, transport along a permutation of the points carrying numerals to numerals, as transport along any arrow does, numerals being closed terms; so it is in the domain, and so is its transport $k\cdot Z$ to any reachable object, whose extension there is exactly the numerals. Hence at every reachable object the numbers at $\sigma$, the instances of the least inductive property, are exactly the numerals, which transport to numerals; persistence and, given $\Box I^*_\sigma$, necessary distinctness are theorems of C, and inextensibility follows as in that argument. So Arithmetic Necessitism holds at every type. No choice is used.

*General argument `arguments/arithmetic-necessitism-finitely-pinned`. It requires that Write an entity of relational type at the evaluation object as its intension $k\mapsto Y_k$ over the arrows $k$ out of it, so that $Y\bar a$ holds at $k$ iff $k\cdot\bar a\in Y_k$; $Y$ is pinned down by a finite set $N$ of the points the arrows act on when $Y_k=Y_{k^{\prime}}$ for any arrows $k,k^{\prime}$ agreeing on $N$. Every entity in a domain is pinned down by a finite set, in the sense that $k\cdot x=k^{\prime}\cdot x$ for arrows agreeing on it, and the domain of each relational type at the evaluation object holds every intension pinned down by a finite set (in a symmetric model, every symmetric one). Here: The domains hold every symmetric intension pinned down by a finite set, and every entity in them is one. By Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-23.*

### Fails .3.

Let $h\in p\setminus q$ and $h^{\prime}\in q\setminus p$. Since $p$ is persistent, every world after $h$ is in $p$, so $\Box p\land\neg q$ holds at $h$; symmetrically $\Box q\land\neg p$ holds at $h^{\prime}$. So $\Diamond(\Box p\land\neg q)\land\Diamond(\Box q\land\neg p)$ holds at the evaluation point, against .3. This is incomparable-dot-three without fullness: in a full model the sets of worlds after two incomparable arrows are such propositions, and in a restricted model it is enough that some persistent propositions cross, such as the sets of arrows identifying two given points.

*General argument `arguments/crossing-persistent-dot-three`. It requires that Two propositions $p,q$ at the evaluation object are persistent, $h\in p$ implying $m\circ h\in p$ for every arrow $m$ out of the target of $h$ (and likewise for $q$), and neither includes the other. Here: $p=\{k:k(0)=k(1)\}$ and $q=\{k:k(1)=k(2)\}$, symmetric, pinned down by finite sets, and persistent, since a later arrow keeps identified points identified; a map of $\mathbb N$ collapsing $0,1$ and nothing else is in $p\setminus q$, one collapsing $1,2$ and nothing else in $q\setminus p$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □.3.

The argument crossing-persistent-dot-three at the identity of that object refutes .3 there; an arrow into it is a world at which .3 fails.

*General argument `arguments/crossing-persistent-necessary-dot-three`. It requires that At some object reachable from the evaluation point, two persistent propositions neither of which includes the other, as in crossing-persistent-propositions. Here: At $W_0$, as in crossing-persistent-propositions. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds .2.

Suppose $\Box p$ holds at an arrow $h$, so $p$ holds at every $m\circ h$. Every arrow $h^{\prime}$ has a later world $m^{\prime}\circ h^{\prime}=m\circ h$ in common with $h$, at which $p$ holds; so $\Box\Diamond p$ holds at the evaluation point. This is .2, and no fullness is needed.

*General argument `arguments/directed-dot-two`. It requires that Any two arrows $h,h^{\prime}$ out of the evaluation object have a common later world: $m\circ h=m^{\prime}\circ h^{\prime}$ for some arrows $m,m^{\prime}$. Here: Every arrow out of $W_0$ leads to $!$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Holds □.2.

The argument directed-dot-two at the identity of every reachable object gives .2 there, so .2 is necessary.

*General argument `arguments/directed-necessary-dot-two`. It requires that At every object reachable from the evaluation point, any two arrows $h,h^{\prime}$ out of it have a common later world, $m\circ h=m^{\prime}\circ h^{\prime}$ for some arrows $m,m^{\prime}$. Here: Out of $W_0$ every arrow leads to $!$; out of $W_1$ every arrow leads back to its identity, $!\circ c_n=1_{W_1}$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Fails □Axiom of Infinity (type e).

At the identity arrow of a reachable object $v$ with $n$ individuals there are not $n+1$ individuals any two of which are distinct, distinctness implying literal distinctness, identity being reflexive. So the Infinity schema at type $e$ fails there, and with it the Axiom of Infinity at type $e$, which implies it in C (axiom-of-infinity-e-implies-infinity-e). A closed sentence holds at an arrow out of the evaluation object exactly when it holds at the identity arrow of the arrow's target (at the world seen, in a Kripke-style model), so the arrow into $v$ is a world at which the Axiom fails, and its necessitation fails at the evaluation point.

*General argument `arguments/finitely-many-individuals-somewhere`. It requires that Some object reachable from the evaluation point has finitely many individuals. Here: The object $W_1$, reached by $!$, has the single individual $0$ (with either choice of individuals). By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Fails □Axiom of Infinity (type t).

As for individuals (finitely-many-individuals-somewhere), at type $t$: at the identity arrow of a reachable object with $n$ propositions the Infinity schema at type $t$ fails, and so does the Axiom of Infinity at type $t$, which implies it in C (axiom-of-infinity-t-implies-infinity-t); so its necessitation fails at the evaluation point.

*General argument `arguments/finitely-many-propositions-somewhere`. It requires that Some object reachable from the evaluation point has finitely many propositions. Here: At $W_1$, reached by $!$, every set of arrows is pinned down by the base $\{0\}$, and a symmetric one is a union of the orbits $\{1_{W_1}\}$ and $\{c_n:n\in\mathbb N\}$ under post-composition with $\operatorname{Sym}(\mathbb N)$: there are four propositions. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Fails Intensional Choice.

At the type of the condition's $F$. Suppose $G$ entails $F$ and is necessarily uniquely instantiated. Let $h$ be the world that the condition gives for $G$, and let $\{y\}$ be the extension of $G$ at $h$. Then $y$ is in the extension of $F$ at $h$, since $G$ entails $F$. By the condition a permutation moves $y$ and preserves the extension of $G$ at $h$; so that extension also contains something other than $y$, a contradiction. $F$ is necessarily instantiated, so Intensional Choice fails for it. In the usual case let the set $N$ pin $G$ down and take $h$ and $g$ as described there. Since $g\circ h$ agrees with $h$ on $N$, the extension of $G$ at $g\circ h$ is the same as at $h$; by symmetry it is also the image of that extension under $g$. So $g$ preserves the extension of $G$ at $h$. The condition collapse-onto-point describes the case in which $h(N)$ is a single point outside the extension of $F$ at $h$.

*General argument `arguments/intensional-choice-moved-instances`. It requires that There is a necessarily instantiated entity $F$ of some type $\sigma t$ at the evaluation object such that, for every entity $G$ of that type there, some world $h$ that counts for necessity there has every member of $F$'s extension at $h$ sent to something else by a permutation of the domain that preserves $G$'s extension at $h$. (The usual case: entities are [[symmetry-constraint|symmetric]] and [[pinning|pinned down]] by small sets of points, and for every pinning set $N$ there is an arrow $h$ (where tables are compared by a filter, one in every large set of the arrows compared) such that each member of $F$'s extension at $h$ is moved by a symmetry $g$ of $h$'s target that fixes $h(N)$ pointwise, with $g\circ h$ again an arrow. If the model is obtained by compactness from models with the same true pure sentences, this is required of those.) The worlds that *count for necessity* at an object are such that a proposition is necessary there if and only if it is true at all of them; in an action model they are the arrows out of the object. Where tables are compared by a filter or on broad trees, no single arrow counts, and "some world that counts" may be read as some arrow in each large set. In a Boolean-valued model the worlds include all choices of the generic filter that reads the values. Here: At an arrow $h$ to $W_0$ let $F$ hold of the propositions that $h(0)$ and $y$ have the same image, for $y\ne h(0)$; at an arrow to $W_1$ let it hold of everything. Given $N$, let $h$ be a constant map with value $p$. Every $y\ne p$ is moved by a permutation that fixes $p$, and the propositions for different $y$ differ. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, in a trawl for cheaply settled verdicts; checked by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-10-29.*

*Revised 2026-12-26 by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr:* Stated for permutations that preserve the extension of $G$, with symmetry and pinning as the usual case, so that it no longer requires symmetric-domains and covers infinite pinning sets, sinks and symmetries that are not arrows.

### Holds □Potential Infinity (type t).

As for individuals (the argument necessary-potential-infinity-individuals), at type $t$. Let $v$ be an object reachable from the evaluation point, and $u$ an object with infinitely many propositions to which $v$ has an arrow. The Axiom of Infinity at type $t$ holds at the identity arrow of $u$, by the argument necessary-axiom-of-infinity-propositions at the reachable object $u$; so it holds at the arrow from $v$ to $u$, and Possible Infinity (type $t$) holds at the identity arrow of $v$. Potential Infinity (type $t$) follows from it in C ([[possible-infinity-t-implies-potential-infinity-t]]), and the model is a model of C. So Potential Infinity holds at the identity arrow of every reachable object, and its necessitation at the evaluation point. No choice is used.

*General argument `arguments/necessary-potential-infinity-propositions`. It requires that At every object $v$ reachable from the evaluation point, and for $\sigma=e$ and $\sigma=t$: identity at type $\sigma$ is literal at the identity arrow of $v$, and some entity of type $(\sigma t)t$ in the domain at $v$ holds, at the identity arrow of $v$, of exactly those entities of type $\sigma t$ in the domain there whose extension at that arrow is finite. Extensional fullness at every object gives this, and so does codomain-intensions, the intension with value $S_U$ at every arrow into $U$ being in the domain for any sets $S_U$. Here: Every object's domains hold the symmetric intensions pinned down by a finite set. The intension holding at each arrow, into $U$, of exactly the entities of type $\sigma t$ at $U$ with finite extension at $1_U$ depends only on the codomain and is preserved by the symmetries, which preserve finiteness, so it is symmetric and pinned down by $\emptyset$; the haecceity of an entity is symmetric and pinned down by the set pinning the entity, so identity is literal. It requires that Every object reachable from the evaluation point has an arrow to an object with infinitely many propositions. Here: $W_0$ has infinitely many propositions, the $C_{n,m}$ of the shared argument axiom-of-infinity-t, and $W_1$ has the arrows $c_n$ to $W_0$. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is a single individual at every object. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is a single individual at every object. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Holds B for pure sentences.

Let $\varphi$ be a closed pure sentence true at the evaluation point. Every world seen sees a world at which $\varphi$ is true, so $\Diamond\varphi$ is true at every world seen; that is, $\Box\Diamond\varphi$.

*General argument `arguments/pure-truths-recur-pure-b`. It requires that Every world seen from the evaluation point sees a world at which the same closed pure sentences are true as at the evaluation point: for instance one of the same object, or, where the later domains are ultrapowers, one of an ultrapower of that object. This is so in an action model if from the target of every arrow out of the evaluation object there is an arrow back to the evaluation object. (The model need not be an action model.) Here: There are arrows from each of the two objects to the other. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Irrecoverability.

Irrecoverability says that if $p$ is true, then it is possible that $p$ is true and that every truth $q$ is such that, necessarily, if $p$ has become false then necessarily, if $p$ is true again, $q$ is still possible. Let $w$ be the evaluation point or any world seen from it at which $p$ is true, and let $v$ be as in the condition, and $q$ the proposition true at $w$ and impossible at $v$. From $v$ one sees a world at which $p$ is false, and from this a world at which $p$ is true. At the latter $q$ is not possible, since it is impossible at $v$. So at $w$ the truth $q$ is a counterexample to the generalization. As $w$ was any such world, Irrecoverability fails for $p$.

*General argument `arguments/regained-truth-irrecoverability`. It requires that Some proposition $p$ of the evaluation object is true there, and the following holds of the evaluation point and of every world $w$ seen from it at which $p$ is true. From $w$ one sees a world $v$ such that (i) some proposition true at $w$, which may be any proposition of the object at which $w$ is, is impossible at $v$, and (ii) from $v$ one sees a world at which $p$ is false and from which one sees a world at which $p$ is true. (The model need not be an action model.) Where entities are compared up to a filter or on trees, worlds are counted as they count for necessity: a set of arrows that necessity disregards is left out. In a Boolean-valued model a world includes a generic filter. Here: Let $p$ be true at the arrows into $W_0$. From any of these go on to a constant map. There the proposition that two chosen points have different images, which is true at the identity of $W_0$, is impossible; and from there $!$ leads to $W_1$, where $p$ is false, and then any $c_n$ leads back to $W_0$. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Witnessed Possibility, Separated Structure, Independence (signature Σ), Maximalism (signature Σ).

Let $c\in\Sigma$ have relational type $\tau$, so $c=\top_\tau$ necessarily. Witnessed Possibility fails for the pure formula $x\ne\top_\tau$, witnessed by $\bot_\tau$ but impossible of $c$; Separated Structure fails since $\lambda x\, .\,x$ and $\lambda x\, .\,\top_\tau$ agree on $c$ and differ; Independence (signature Σ) fails since $c$ denotes what the closed pure term $\top_\tau$ denotes; Distinctness Maximalism (signature Σ) fails since $c=\top_\tau$ is a true identity that C(Σ) does not prove.

*General argument `arguments/sigma-top`. It requires that Every constant of Σ is relational, and each denotes the top element of its type. Here: This is the interpretation. By Claude Fable 5.1 (Anthropic), at Cian Dorr’s request, 2026-09-22.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic; it uses nothing about the model.

### Holds B for sentences of Σ.

In a closed sentence of the signature replace every constant of type $\tau$ by the closed pure term $\top_\tau$. Its denotation at every arrow is the denotation of the resulting pure sentence. The pure B instance for the replacement gives the signature B instance for the original sentence.

*General argument `arguments/sigma-top-pure-b`. It requires that Every constant of Σ is relational, and each denotes the top element of its type. Here: This is the interpretation. By OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, 2026-11-26.*


## Notes

Without the symmetry this is finite-support-two-object-all-maps. Separates Boolean Completeness (every type), □BC (type $t$) and BF from □BF (type $t$), the separation that GPT-6 Astra's Ω-valued cofinite-interior model gave (Daniel Kodsi's pull request #18, item 20).

## Sources

- **Dorr 29 Oct** — Cian Dorr, construction of 29 October 2026, in conversation with Claude Opus 5.5 (Anthropic).
- **Classicism** — Andrew Bacon and Cian Dorr, Classicism, draft of 16 May 2023, Appendix D, p. 79 (the unsymmetric model).
- **BC does not imply RC** — Cian Dorr, Boolean Completeness does not imply Rigid Comprehension, draft of 30 July 2026, Definitions 15–18, p. 8; Theorem 36, p. 18.

<p class='cert'>Record: <code>topics/classicism/models/symmetric-two-object-all-maps.yaml</code></p>

## Paper references

- **Background: Boolean Completeness does not imply Rigid Comprehension.** Dorr, Cian. Boolean Completeness does not imply Rigid Comprehension. Unpublished draft in progress, 30 July 2026, 27 pages. All page, proposition and lemma locators for this source refer to that draft. Parts of the draft were drafted with AI assistance; its mathematical claims are attributed to the author. — Definitions 15–18, p. 8; Theorem 36, p. 18. Symmetric ideally-full models and the hull theorem.
