# Symmetric ideally-full model: recurrent finite colour approximations [one individual; Σ independent pair]

<p class='cert'>Model — Source: Misc.; produced by GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, 26 October 2026; recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 28 October 2026.</p>

## Package

- **□BF.** Necessarily, the Barcan Formula holds at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **□Boolean Completeness.** Necessarily, every property of entities of a relational type has a greatest lower bound in that type.
- **Atomlessness.** Atomlessness in the displayed closed propositional formulation.
- **B for pure sentences.** The B instance for every closed sentence in the pure language.
- **Axiom of Infinity (type t).** There are not finitely many propositions. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **BF.** The Barcan Formula at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **Boolean Completeness.** Every property of entities of a relational type has a greatest lower bound in that type.
- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **□Atomlessness.** Necessarily, every possible proposition has a possible proposition strictly below it.
- **□Atoms are self-atoms.** Necessarily, at each relational type, every atom is a self-atom: necessarily, if it is instantiated, it is an atom.
- **□Atoms are strong atoms.** Necessarily, at each relational type, every atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **□Self-atoms are atoms.** Necessarily, at each relational type, every self-atom is an atom.
- **□Self-atoms are strong atoms.** Necessarily, at each relational type, every self-atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **Inextensible Comprehension.** Every relation, including a proposition, is coextensive with a inextensible one.
- **□Rigid Power.** Necessarily, if a relation is rigid, so is the property of being a rigid relation that entails it.
- **□Rigid Rigidity.** Necessarily, being rigid is a rigid property of relations, including propositions.
- **Necessity of Analysis.** Every first-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each first-order analytical sentence.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **Non-contingency of the Continuum Hypothesis.** Either necessarily every real number structure satisfies the continuum hypothesis, or necessarily every real number structure falsifies it: that every subproperty of the continuum either injects into the natural numbers or is in bijection with the continuum. One sentence for each type $\sigma$.
- **Rigid Power.** If a relation is rigid, so is the property of being a rigid relation that entails it.
- **Rigid Rigidity.** Being rigid is a rigid property of relations, including propositions.
- **Tame Rigidity.** Every weakly rigid relation, including a proposition, is rigid.
- **¬ Two-hat necessities are ND-necessary.** Whatever is two-hat necessary is ND-necessary: the distinctness-preserving modality agrees with its hat.
- **¬ □Inextensible Comprehension.** Necessarily, every relation, including a proposition, is coextensive with an inextensible one.
- **¬ Modal Freedom (signature Σ).** For pure formulas P and Q with free variables among the disjoint tuples x and y, and distinct constants c and d of matching types, if P is possible at c and Q is possible at d then P and Q are jointly possible there.
- **¬ No Contingency (signature Σ).** Each closed sentence of the language of the fixed signature Sigma, if true, is necessary. A sentence schema, standing to No Pure Contingency as Possibility Maximalism (signature Σ) stands to Possibility Maximalism (pure).
- **¬ Intensional Choice.** If a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **¬ Self-Atomicity (type t).** Every possible proposition is entailed by a self-atom: a possible proposition that necessarily, if true, is an atom, that is, one that entails that it is the actual world.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ B for sentences of Σ.** The B instance for every closed sentence of the language of the fixed signature Sigma.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **¬ □McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.

## Definition

A symmetric ideally-full model in the sense of Dorr's draft (Definitions 15–18): each object $V$ carries a group $G_V$ of arrows $V\to V$, its [[symmetry-constraint|symmetries]], the arrows act on a base of points (usually the individuals), and the pinning sets at each object are its finite sets of base points. The relational domains hold exactly the symmetric intensions [[pinning|pinned down]] by a finite set.

A symmetric ideally-full model with an object $W_m$ for each positive integer $m$ and an object $W_\infty$, each with base a copy of $\mathbb N$ in which a set $E_V$ of coloured points is fixed: $m$ of them at $W_m$, an infinite coinfinite set at $W_\infty$. The arrows $V\to W$, for every pair of objects, are the surjections $f$ of the bases with $f[E_V]\subseteq E_W$. The symmetry group at $V$ consists of the permutations preserving $E_V$ setwise. Every object carries the ideal of finite sets.

Individuals, fixed for this record: there is a single individual at every object. The arrows still act on the base as the construction says, and the base still supplies the pinning sets and the symmetry groups.

Interpretation of Σ, fixed for this record: Σ is two propositional constants $c, d$ denoting the propositions $p, q$ given for this record under the condition independent-pair.

The evaluation point is the identity arrow of $W_1$.

*A member of the group Symmetric ideally-full models, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □BF.

At every type and every object. Every arrow is surjective and every object carries the ideal of finite sets, so the argument barcan-surjective of the group applies at each object: an entity at the target of an arrow $h$, pinned down by $M$, is the transport along $h$ of the entity at the source built from a finite section of $h$ over $M$.

*Write-up: [symmetric-recurrent-colours](symmetric-recurrent-colours.html). Address: `symmetric-recurrent-colours-individuals-singleton-sigma-independent-pair#necessary-barcan`. By GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, 26 October 2026, 2026-10-28.*

### Holds □Boolean Completeness.

Dorr's hull theorem applies at every object, with $M_0$ the colour set at a $W_m$ and $\varnothing$ at $W_\infty$: prescriptions respecting colour extend to arrows, the uncoloured complement being infinite, and at $W_\infty$ both the coloured and the uncoloured points form infinite orbits, so points can be moved off any finite set by a symmetry fixing another.

*Write-up: [symmetric-recurrent-colours](symmetric-recurrent-colours.html). Address: `symmetric-recurrent-colours-individuals-singleton-sigma-independent-pair#necessary-boolean-completeness`. By GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, 26 October 2026, 2026-10-28.*

### Holds Atomlessness.

A nonzero proposition $p$ pinned down by $S$ is true at some arrow $h$; for distinct uncoloured $a,b$ outside $S$, arrows agreeing with $h$ on $S$ that collapse and that separate $a$ and $b$ both lie in $p$, so the proposition that $a$ and $b$ are collapsed splits $p$.

*Write-up: [symmetric-recurrent-colours](symmetric-recurrent-colours.html). Address: `symmetric-recurrent-colours-individuals-singleton-sigma-independent-pair#atomlessness`. By GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, 26 October 2026, 2026-10-28.*

### Holds B for pure sentences.

There are arrows between every pair of objects, so a closed pure sentence true anywhere is possible everywhere (the pure half of the argument signature-b).

*Address: `symmetric-recurrent-colours-individuals-singleton-sigma-independent-pair#pure-b`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-02.*

### Fails Two-hat necessities are ND-necessary.

Let $p$ be the arrows into $W_1$, true, symmetric and pinned down by $\varnothing$. It is not ND- necessary: for a truth $q$ pinned down by $M$, an arrow $h:W_1\to W_\infty$ injective on $M$, sending the coloured point $a$ to a coloured point and $M\setminus\{a\}$ to uncoloured ones, and an arrow $k$ back sending every coloured point to $a$ and each $h(m)$ to $m$, give $k\circ h\in q$, so $h\in\Diamond q\setminus p$. But it is two-hat necessary with witness $p$: at an arrow into an object with two coloured points $c_1\ne c_2$, the arrows not collapsing them form a truth that is impossible at every arrow into $W_1$, so $\neg p$ is ND-necessary there and $\Diamond_{\ne}p$ fails outside $p$.

*Address: `symmetric-recurrent-colours-individuals-singleton-sigma-independent-pair#two-hat-not-nd`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, in a trawl for cheaply settled verdicts; checked by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-29.*

### Fails □Inextensible Comprehension.

At $W_\infty$ collect the propositions testing injectivity on finite sets of coloured points. A proposed inextensible spelling has a finite pin. A trip through $W_m$ restoring that pin forces all the original propositions to have pins of size at most $m$, by applying inextensibility first at $W_\infty$ and then at $W_m$. Testing injectivity on $m+1$ coloured points contradicts this.

*Write-up: [symmetric-recurrent-colours](symmetric-recurrent-colours.html). Address: `symmetric-recurrent-colours-individuals-singleton-sigma-independent-pair#pin-bound-after-a-return`. By OpenAI API researchers, prompted by Daniel Kodsi, 2026-12-24.*

### Holds Axiom of Infinity (type t).

The propositions $C_{n,m}:=\{h : hn=hm\}$, that an arrow collapses $n$ and $m$, are symmetric, since relabelling the individuals of a world by a member of the symmetry group keeps identities among them, and each is pinned down by $\{n,m\}$; by the condition infinitely many of them are pairwise distinct, so there are infinitely many propositions. The set of numerals at type $t$ is fixed by every arrow, hence symmetric and pinned down by the empty set, so finite cardinality is standard and no finite cardinality holds of the universal property.

*From the group *Symmetric ideally-full models*, shared argument `symmetric-ideally-full#axiom-of-infinity-t`. It requires that There are infinitely many pairs of individuals such that, for any two of these pairs, some arrow collapses the one and not the other. Here: Pairs of uncoloured points; for any two disjoint such pairs some surjection fixing the colour set collapses the one and not the other. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Replaces the members' argument of 20 September (Claude Fable 5.1), which used the propositions $\{h : hn=n\}$ that an arrow fixes a given individual. Those are not symmetric when the symmetry group moves $n$: symmetry asks that $h\in p$ imply $g\circ h\in p$, and $(g\circ h)n=gn$.

### Holds BF.

At every type. Let $B$ be an entity at the target of an arrow $i$, pinned down by the finite set $M$, and choose a finite set $P$ with a map $s:M\to P$ such that $i\circ s$ is the identity on $M$, possible because $i$ is surjective. Put $A:=\{\langle\bar x,j\rangle : \langle\bar x,k\rangle\in B$ for some arrow $k$ with $k|_M=j\circ s\}$. This is well defined because $B$ is pinned down by $M$. It is pinned down by $P$ and symmetric, since $B$ is. And $i\cdot A=B$: $\langle\bar x,k\rangle\in i\cdot A$ iff $\langle\bar x,k\circ i\rangle\in A$ iff $\langle\bar x,k'\rangle\in B$ for some $k'$ with $k'|_M=k|_M$, iff $\langle\bar x,k\rangle\in B$. So every entity at every world is the transport of an entity at the evaluation point, and a relation that is necessarily true of every entity is necessarily true of all of them.

*Source: Boolean Completeness does not imply Rigid Comprehension, §3.1, p. 9; Proposition 22, p. 11. From the group *Symmetric ideally-full models*, shared argument `symmetric-ideally-full#barcan-surjective`. It requires that Every arrow is surjective. Here: Every arrow is a surjection of the bases. It requires that At every object, the domains hold the symmetric intensions pinned down by a finite set: every object carries the ideal of finite sets. Here: Every object carries the ideal of finite sets. By Claude Opus 5.5 (Anthropic), at Cian Dorr's request, 2026-09-27.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The qualitative links model's argument, which proves the draft's claim for the all-surjections model ("at every type because every arrow is surjective and a finitely pinned symmetric intension can be pulled back along an arrow"), stated once for every member whose arrows are surjective.

*Revised 2026-10-06 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Requires finite-pinning as well, which the argument uses (a finite preimage of the pinning set): stated when the group's Lean parameter admitted a per-object ideal, for the two-object model whose second object is unpinned. Every member meeting surjective-arrows meets it.

### Holds Boolean Completeness.

At every relational type: a property $F$ of type-$\tau$ entities has a least upper bound, the union of the hulls of its instances. Let $F$ be pinned down by $N\supseteq M_0$. For each instance $u$ of $F$ at the identity, its hull is the closure of $u$ under the arrows that $N$ does not separate from the identity, transported along the arrows agreeing with the identity on $N$; it is symmetric, pinned down by $N$ (by (B1), which splices an arrow agreeing with $h'$ on the instance's pinning set with $h$ on $N$), and an upper bound of $u$. Every upper bound $z$ of all the instances, pinned down by $N'$, contains every hull: given a member of a hull, (B2) supplies a symmetry fixing $N$ and moving the instance's pinning set off $N'$, whose image is again an instance (by the orbit lemma, Lemma 35), lying under $z$; and $z$, pinned down by $N'$, cannot tell the moved instance's tuple from the original. The union of the hulls is pinned down by $N$ and symmetric, so it is in the domain, and it is the least upper bound.

*Source: Boolean Completeness does not imply Rigid Comprehension, Theorem 36, p. 18; Corollary 37, p. 19. From the group *Symmetric ideally-full models*, shared argument `symmetric-ideally-full#boolean-completeness`. It requires that There is a finite set $M_0$ of individuals at the evaluation object such that: (B1) for every finite $M\supseteq M_0$ and every arrow $h$ from the evaluation object to itself that $M$ does not separate (some arrow $k\notin G$ agrees with $h$ on $M$, or $h\in G$), every arrow $h'$ agreeing with $h$ on $M$, and finite $P,Q$ with $P\cap Q\subseteq M$, some arrow agrees with $h'$ on $P$ and with $h$ on $Q$; and (B2) for finite $N\supseteq M_0$ and finite $P,Q$, some member of the symmetry group fixes $N$ pointwise and moves every member of $P$ outside $N$ off $Q$. The arrows in (B1) go from the evaluation object to any one object, and $M$ separates $h$ when every arrow agreeing with $h$ on $M$ is a member of the symmetry group of the evaluation object. These are the hypotheses of Dorr's main theorem (draft, Definitions 28–30, Theorem 36). Here: With $M_0=E_{W_1}$: (B1) prescriptions agreeing with $h^{\prime}$ on $P$ and with $h$ on $Q$ agree on $P\cap Q\subseteq M$ and send coloured points to coloured ones, so they extend to an arrow, the uncoloured complement being infinite; (B2) a permutation fixing $N\supseteq E_{W_1}$ pointwise can move the finitely many uncoloured points of $P$ outside $N$ off $Q$. By Cian Dorr, 2026-09-19.*

*Revised 2026-10-06 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The draft's main theorem, which the all-surjections and collapse-pair models each applied in an argument of their own, stated once; what each member does to meet its hypotheses is its reason for meeting hull-conditions. Proved in Lean (SymBase.lub_of_hull).

*Revised 2026-10-06 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* No longer requires one-object-action-model: as the draft notes (proof of Proposition 40), nothing in the theorem uses a single object, pinning, separation, amalgamability and hulls all quantifying over arrows with a fixed target; the condition hull-conditions now says so.

### Holds Arithmetic Necessitism.

As the argument arithmetic-necessitism-extensionally-full, with the property of being a numeral supplied by pinning. The intension $Z$ whose value at each arrow $k$ out of the evaluation object is the set of numerals $\mathbf 0_\sigma,\operatorname{Suc}_\sigma\mathbf 0_\sigma,\ldots$ at the target of $k$ is pinned down by the empty set, its value depending on the arrow only through its target, and is symmetric, transport along a permutation of the points carrying numerals to numerals, as transport along any arrow does, numerals being closed terms; so it is in the domain, and so is its transport $k\cdot Z$ to any reachable object, whose extension there is exactly the numerals. Hence at every reachable object the numbers at $\sigma$, the instances of the least inductive property, are exactly the numerals, which transport to numerals; persistence and, given $\Box I^*_\sigma$, necessary distinctness are theorems of C, and inextensibility follows as in that argument. So Arithmetic Necessitism holds at every type. No choice is used.

*General argument `arguments/arithmetic-necessitism-finitely-pinned`. It requires that Write an entity of relational type at the evaluation object as its intension $k\mapsto Y_k$ over the arrows $k$ out of it, so that $Y\bar a$ holds at $k$ iff $k\cdot\bar a\in Y_k$; $Y$ is pinned down by a finite set $N$ of the points the arrows act on when $Y_k=Y_{k^{\prime}}$ for any arrows $k,k^{\prime}$ agreeing on $N$. Every entity in a domain is pinned down by a finite set, in the sense that $k\cdot x=k^{\prime}\cdot x$ for arrows agreeing on it, and the domain of each relational type at the evaluation object holds every intension pinned down by a finite set (in a symmetric model, every symmetric one). Here: The domains hold every symmetric intension pinned down by a finite set, and every entity in them is one. By Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-23.*

### Holds Independence (signature Σ). Fails Modal Freedom (signature Σ), No Contingency (signature Σ).

Let $c,d$ denote $p,q$. A closed pure term denotes, relative to an arrow $h$, an entity depending only on $h$'s target (Classicism, §3.5, p. 58), and its denotation relative to $h$ is the transport along $h$ of its denotation at the evaluation point. So for a closed pure term $A$ and arrows $k,k'$ out of the evaluation object with a common target, $k\cdot A=k'\cdot A$; and transport commutes with application, $k\cdot(A\,x)=(k\cdot A)(k\cdot x)$. Hence two such arrows that agree on $x$ agree on $A$ and on $A\,x$. By (2), $k\cdot q\ne k'\cdot q$ while $k$ and $k'$ agree on $p$, so $q\ne A$ and $q\ne A\,p$ for every closed pure $A$; by (3), likewise $p\ne A$ and $p\ne A\,q$. With $\Sigma=\{c,d\}$ these are all the instances of Independence (signature Σ) ($n\le1$, the constants being distinct), so it holds. Modal Freedom (signature Σ) fails at $P(x):=x$, $Q(y):=y$: $\Diamond c$ and $\Diamond d$ hold since $p$ and $q$ are nonempty, and $\Diamond(c\land d)$ fails since $p\cap q=\varnothing$. No Contingency (signature Σ) fails: if $p$ is true, $c$ is true and not necessary, since $q$ is nonempty and disjoint from $p$; if $p$ is false, $\neg c$ is true and not necessary, since $p$ is nonempty.

*General argument `arguments/independent-pair`. It requires that There are propositions $p,q$ in the domain at the evaluation object such that (1) each is possible (nonempty) and they are jointly impossible ($p\cap q=\varnothing$ as sets of arrows); (2) some arrows $k,k'$ out of the evaluation object with a common target have $k\cdot p=k'\cdot p$ but $k\cdot q\ne k'\cdot q$; and (3) some arrows $l,l'$ out of the evaluation object with a common target have $l\cdot q=l'\cdot q$ but $l\cdot p\ne l'\cdot p$. Here $k\cdot p$ is transport, the proposition $\{j:j\circ k\in p\}$ at the target. Here: For four uncoloured points $a,b,c,d$ of $W_1$: $p:=\{h:ha=hb=hc\ne hd\}$ and $q:=\{h:ha=hc=hd\ne hb\}$, among the arrows out of the evaluation object, are symmetric (a symmetry is injective), pinned down by $\{a,b,c,d\}$, and disjoint. With $k:=l:=1$, $k':=\sigma$ exchanging $a,b$ and $l':=\tau$ exchanging $c,d$: $j\circ\sigma\in p$ iff $j\in p$, so $\sigma\cdot p=p$, while $h\circ\sigma\notin q$ for $h\in q$, so $\sigma\cdot q\ne q$; likewise $\tau\cdot q=q$ and $\tau\cdot p\ne p$. $\sigma,\tau$ fix the coloured point, so are arrows $W_1\to W_1$, and surjections fixing it with either pattern exist. It requires that Σ consists of exactly two propositional constants $c,d$ (type $t$), denoting propositions $p,q$ that meet the conditions of independent-pair. Here: This is the interpretation. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-02.*

### Fails Intensional Choice.

At the type of the condition's $F$. Suppose $G$ entails $F$ and is necessarily uniquely instantiated. Let $h$ be the world that the condition gives for $G$, and let $\{y\}$ be the extension of $G$ at $h$. Then $y$ is in the extension of $F$ at $h$, since $G$ entails $F$. By the condition a permutation moves $y$ and preserves the extension of $G$ at $h$; so that extension also contains something other than $y$, a contradiction. $F$ is necessarily instantiated, so Intensional Choice fails for it. In the usual case let the set $N$ pin $G$ down and take $h$ and $g$ as described there. Since $g\circ h$ agrees with $h$ on $N$, the extension of $G$ at $g\circ h$ is the same as at $h$; by symmetry it is also the image of that extension under $g$. So $g$ preserves the extension of $G$ at $h$. The condition collapse-onto-point describes the case in which $h(N)$ is a single point outside the extension of $F$ at $h$.

*General argument `arguments/intensional-choice-moved-instances`. It requires that There is a necessarily instantiated entity $F$ of some type $\sigma t$ at the evaluation object such that, for every entity $G$ of that type there, some world $h$ that counts for necessity there has every member of $F$'s extension at $h$ sent to something else by a permutation of the domain that preserves $G$'s extension at $h$. (The usual case: entities are [[symmetry-constraint|symmetric]] and [[pinning|pinned down]] by small sets of points, and for every pinning set $N$ there is an arrow $h$ (where tables are compared by a filter, one in every large set of the arrows compared) such that each member of $F$'s extension at $h$ is moved by a symmetry $g$ of $h$'s target that fixes $h(N)$ pointwise, with $g\circ h$ again an arrow. If the model is obtained by compactness from models with the same true pure sentences, this is required of those.) The worlds that *count for necessity* at an object are such that a proposition is necessary there if and only if it is true at all of them; in an action model they are the arrows out of the object. Where tables are compared by a filter or on broad trees, no single arrow counts, and "some world that counts" may be read as some arrow in each large set. In a Boolean-valued model the worlds include all choices of the generic filter that reads the values. Here: Fix a point $a$. At an arrow $h$ let $F$ hold of the propositions that $h(a)$ and $y$ have the same image, for $y\ne h(a)$. Given $N$, let $h$ be an arrow into $W_1$ that sends all of $N$, the point $a$ and every coloured point to the one coloured point $p$. The symmetries fix $p$ and move every other point. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, in a trawl for cheaply settled verdicts; checked by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-10-29.*

*Revised 2026-12-26 by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr:* Stated for permutations that preserve the extension of $G$, with symmetry and pinning as the usual case, so that it no longer requires symmetric-domains and covers infinite pinning sets, sinks and symmetries that are not arrows.

### Holds □Atomlessness, □Atoms are self-atoms, □Atoms are strong atoms, □Self-atoms are atoms, □Self-atoms are strong atoms. Fails Self-Atomicity (type t).

An atom of a relational type at a reachable object would give, by existential projection, an atom of type $t$ there (as in the argument no-actuality-no-self-atoms), which the condition excludes; so no reachable object has an atom of any relational type, nor a self-atom, since a self-atom is an atom where it is instantiated. All four bridge principles therefore hold vacuously at every type and every reachable object, and Self-Atomicity (type t) fails at the evaluation point.

*General argument `arguments/no-atoms-no-self-atoms`. It requires that At every object reachable from the evaluation point, no proposition in the domain is an atom. Here: At every object a nonzero proposition pinned down by $S$ and containing $h$ contains arrows agreeing with $h$ on $S$ that collapse and that separate two uncoloured points outside $S$. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, 25 October 2026.*

*Revised 2026-10-29 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr:* Now also gives □Atomlessness, which the condition states: a reachable object with no atom of type $t$ satisfies Atomlessness. The bridge verdicts and the failure of Self-Atomicity are now also consequences of □Atomlessness by recorded results.

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is a single individual at every object. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails B for sentences of Σ.

The combination $r$ is denoted by a closed sentence $R$ of the language of Σ. $\Diamond R$ is true at the evaluation point. It is false at $h$ and at every later world, so $\Box\Diamond\Diamond R$ is false at the evaluation point. So B fails for $\Diamond R$.

*General argument `arguments/pair-combination-lost`. It requires that Σ consists of exactly two propositional constants $c,d$ (type $t$), denoting propositions $p,q$ that meet the conditions of independent-pair. Here: This is the interpretation. It requires that Σ consists of two propositional constants denoting propositions $p$ and $q$ at the evaluation object. For some Boolean combination $r$ of $p$ and $q$, $r$ is true at some arrow out of the evaluation object, and for some arrow $h$ out of it, $r$ is false at $m\circ h$ for every arrow $m$. Here: After $h\in p$, which identifies $a$ and $b$, every arrow identifies them, and $q$ is false. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-31.*

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is a single individual at every object. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Holds B for pure sentences.

Let $\varphi$ be a closed pure sentence true at the evaluation point. Every world seen sees a world at which $\varphi$ is true, so $\Diamond\varphi$ is true at every world seen; that is, $\Box\Diamond\varphi$.

*General argument `arguments/pure-truths-recur-pure-b`. It requires that Every world seen from the evaluation point sees a world at which the same closed pure sentences are true as at the evaluation point: for instance one of the same object, or, where the later domains are ultrapowers, one of an ultrapower of that object. This is so in an action model if from the target of every arrow out of the evaluation object there is an arrow back to the evaluation object. (The model need not be an action model.) Here: There are arrows between every two objects. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Inextensible Comprehension, □Rigid Power, □Rigid Rigidity, Necessity of Analysis, Necessity of Second-Order Analysis, Non-contingency of the Continuum Hypothesis, Rigid Power, Rigid Rigidity, Tame Rigidity. Fails McKinsey, □McKinsey.

This model and [[symmetric-recurrent-colours-sigma-independent-pair]] differ only in their individuals, and one of the two has a single individual. By [[single-individual-variants]], they agree on the principles about types built from $t$ alone, and a schema that holds in the other holds in the one with a single individual. These hold there, and so here: [[inextensible-comprehension-r]], [[necessary-rigid-power-r]], [[necessary-rigid-rigidity-r]], [[necessity-of-analysis]], [[necessity-of-second-order-analysis]], [[non-contingency-of-ch]], [[rigid-power-r]], [[rigid-rigidity-r]], [[tame-rigidity-r]]. These fail there, and so here: [[mckinsey]], [[necessary-mckinsey]].

*Address: `symmetric-recurrent-colours-individuals-singleton-sigma-independent-pair#single-individual-symmetric-recurrent-colours-sigma-independent-pair`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-31.*


## Notes

Separates □BF, □Rigid Power, □Boolean Completeness and Tame Rigidity from Weakly Rigid Power and □Tame Rigidity, strengthening symmetric-finite-compression-entrance: there a one-way collapse of labels ends the failures, here every object can return to a finite-colour one. Tame Rigidity holds at every finite-colour object and fails at $W_\infty$, so No Pure Contingency fails. Recorded with the base as individuals; the arguments using individuals do not apply to the generated variant with one individual.

## Sources

- **Astra via Kodsi 26 Oct** — GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, Symmetric ideally-full model: recurrent finite colour approximations, research note of 26 October 2026, §§2–12 (unpaginated), in Daniel Kodsi's pull request #18 of 26 October 2026 (branch classicism-integration-2026-10-26 of github.com/dkodsi/Logical-Maps).
- **BC does not imply RC** — Cian Dorr, Boolean Completeness does not imply Rigid Comprehension, draft of 30 July 2026, Definitions 15–18, p. 8; Theorem 36, p. 18.

<p class='cert'>Record: <code>topics/classicism/models/symmetric-recurrent-colours.yaml</code></p>

## Paper references

- **Background: Boolean Completeness does not imply Rigid Comprehension.** Dorr, Cian. Boolean Completeness does not imply Rigid Comprehension. Unpublished draft in progress, 30 July 2026, 27 pages. All page, proposition and lemma locators for this source refer to that draft. Parts of the draft were drafted with AI assistance; its mathematical claims are attributed to the author. — Definitions 15–18, p. 8; Theorem 36 and Corollary 37, pp. 18–19. Symmetric ideally-full models, of which this is one, and the hull theorem for Boolean Completeness.
