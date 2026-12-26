# Supported action models and modal regularization in Classicism

## Supported action semantics

Use the relational action semantics of *Classicism*, §§3.4–3.5. Write $uk$ for composition, applying $k$ first. An intension $r$ of type $\bar\sigma t$ at $C$ assigns to every arrow $k:C\to D$ a subset $r(k)$ of the argument product at $D$. Transport is $(k\cdot r)(u)=r(uk)$. Propositions are the nullary case. Equality is identity of entities, whereas current coextension is equality of extensions at the identity. Relational order is inclusion at every arrow.

Construct the domains inductively on argument types. A support for an intension at $C$ is a set $S$ of individuals at $C$ such that arrows with common target agreeing on $S$ give equal extensions. They then give identical transports, since postcomposition preserves agreement. Transport along $k$ carries supports to their images under $k$. Individuals have singleton supports.

The first model admits all countably supported intensions. The second admits finitely supported intensions subject also to target equivariance

$$r(gk)=g_*r(k),\qquad g\in G_{\operatorname{cod}k},$$

where the designated groups consist of automorphisms and $g_*$ acts on tuples by transport. This condition is preserved by transport.

Application slices extensions at transported arguments. Abstraction with parameters $\bar a$ assigns at $k:C\to D$ the extension of its body at $1_D$ with parameters $k\cdot\bar a$, ranging over all admitted arguments there. Both clauses commute with transport by associativity. The union of the parameter supports supports the resulting entity, since agreement on that union transports every parameter identically.

For the additional equivariance condition, satisfaction at an identity is invariant under transporting parameters by a designated automorphism. Atomic application uses equivariance, equality uses bijectivity, and quantifiers use the domain bijections induced by $g$ and $g^{-1}$. The modal case uses the permutation of outgoing arrows given by precomposition with $g$. These observations give the simultaneous term and formula induction: slicing preserves equivariance, and the invariance of the body gives equivariance of its abstraction. This verifies closure also for bodies containing higher quantifiers and modalities. The first model takes trivial designated groups.

Evaluate both models at $1_A$. Interpret each nonlogical relational constant by the empty intension of its type and any individual constants by a fixed individual at $A$. Satisfaction at an arrow is satisfaction at its target identity with transported parameters. In particular, closed pure sentences depend only on the target.

## Countably pinned one-hot sections

Let $I$ be uncountable, with individuals $I$ at $A$ and $I\times2$ at $B$. Besides the identities take precisely

$$f_i(x)=(x,[x=i]),\qquad \pi(x,b)=x,\qquad e_i=f_i\pi\quad(i\in I),$$

of shapes $A\to B,B\to A,B\to B$, respectively. Closure under composition follows from

$$\pi f_i=1_A,\qquad e_i f_j=f_i,\qquad e_i e_j=e_i,\qquad \pi e_i=\pi.$$

Every arrow is isolated among arrows of its shape by finitely many individuals. For $f_i$ use $i$; for $e_i$ use both points above $i$. Both points above any index isolate $1_B$ from all the $e_i$. The remaining shapes are singletons. Consequently arbitrary extensions concentrated at a single arrow are admitted. Every nonbottom entity contains a singleton tuple at one arrow, itself an atom. This proves Atomicity at every relational type.

At either identity every external subset of any admitted argument product is available as a current extension. Hence the current injection and equinumerosity tests are full. For each benchmark type, the ordinary finite successor iterates of zero form an available current inductive test for finite cardinalities. Thus the finite cardinalities in the countability test are externally at most countable. An admitted injection into them makes the current extension of $X$ at most countable.

Take the pointwise union of the intensions in that extension. The union of their countably many countable supports supports it. Inclusion at every arrow gives exactly the LUB equivalence, including for the empty family. The argument works at both objects, proving necessary countable completeness.

All transports from $A$ are injective at every type by $\pi f_i=1_A$. For Gallin comprehension, given current extension $D$ at $A$, put

$$Y(1_A)=D,\qquad Y(f_i)=\{\bar b:\pi\cdot\bar b\in D\}.$$

This intension has empty support. Membership is preserved and reflected along sections by $\pi f_i=1_A$, along the projection by definition, and along endomorphisms by $\pi e_i=\pi$. Thus both polarities are persistent, including on arguments newly available at $B$.

For failure of Plenitude choose a fixed-point-free involution $s$ of $I$. At $A$ take the graph of $x\mapsto R_x$, concentrated at the identity, where $R_x$ is the property $\lambda y^e.(y=s(x))$ with individual parameter $s(x)$. This is an admitted functional relation. Representation by $F$ would give literal identities $Fx=R_x$, whence

$$(f_i(x),b)\in F(f_i)\quad\longleftrightarrow\quad b=f_i(s(x)).$$

For a countable support $S$ of $F$, choose $x,s(x)\notin S$ and $j\notin S\cup\{x,s(x)\}$. The sections $f_{s(x)}$ and $f_j$ agree on $S$ and at $x$, but disagree at $s(x)$. The displayed slices contradict support.

## Two and four dense colours

Take two copies of $(\mathbb Q,<)$ with all increasing embeddings between every ordered pair of objects. Partition $A$ into two dense colours and $B$ into four dense colours. Let $G_C$ consist of the order automorphisms preserving each colour at $C$. The colours are part of the domain construction, not additional nonlogical symbols.

Every arrow $k$ transports entities injectively. For two entities take the union $S$ of their finite supports. An increasing embedding back agreeing with $k^{-1}$ on $k(S)$ exists by extension of finite increasing partial bijections of rational orders. It need not preserve colours. Its composite with $k$ fixes both entities, proving necessary distinctness.

At either source $C$, propositions have two components indexed by target $D$. Each is a finite-coordinate clopen subset of $K_D^{\mathbb Q_C}$, where $K_D$ is the target colour alphabet and the coordinates of $k$ are the colours of $k(x)$. Indeed finite support reduces the test to finitely many images, and equivariance identifies tuples of the same order and colours. Coloured homogeneity follows by back-and-forth using density of every colour. Conversely such tests are admitted, and every finite colour prescription is realizable by an increasing embedding. Thus the description respects equality and order. A fresh coordinate splits any nonempty cylinder, proving necessary atomlessness.

For completeness let $X$ be an admitted property of propositions supported by finite $S$. Its current extension $\mathcal F=X(1_C)$ is invariant under $G_C$ fixing $S$ pointwise, by support and equivariance. In each target component let $b$ be the union of precisely the cylinders on $S$ meeting some member of $\mathcal F$. This admitted proposition is an upper bound.

Consider any nonempty subcylinder of a selected cylinder, prescribing coordinates on finite $T\supseteq S$. Some $p\in\mathcal F$ meets the selected cylinder; let $L$ support $p$. By coloured homogeneity choose $g\in G_C$ fixing $S$ and moving $L\setminus S$ off $T$. Then $g\cdot p\in\mathcal F$ meets the subcylinder, since its additional coordinates are disjoint from the prescriptions outside $S$. No clopen upper bound can therefore omit any part of $b$. This proves leastness. The same argument applies to the invariant family of complements; complementing its least upper bound gives the required GLB. The proof works at both objects and requires invariance only of the family under consideration, not completeness for arbitrary external families.

Finally let $E$ be the pure sentence asserting that individuals admit a strict linear order and a partition into four classes each meeting every open interval between distinct ordered endpoints. At $B$ the ordinary order and four colours witness $E$: take their extensions at every arrow targeting $B$ and empty extensions elsewhere.

At $A$ any putative witnesses are invariant under the two-colour automorphisms fixing a common finite support. In an ordinary interval cell of its complement, each ambient colour is monochromatic for the proposed partition. Choose two same-colour endpoints in that cell. Every outside point has the same proposed-order comparison with both, since an automorphism fixing that point and the support maps one endpoint to the other. Their proposed-order interval therefore lies inside the cell, where at most two partition classes occur. This contradicts $E$.

Thus $\Diamond E$ but not $E$ at $A$, refuting Converse Witnessed Possibility. Equivalently one may use the instance $P(x)=E\land x=x$ with a matching constant.

## Self-atoms under B and necessary .2

Assume [[modal-b|B]] and [[necessary-modal-dot-two|necessary .2]]. Let $X$ be a
self-atom of any relational type, and let $I(X)=\exists\bar x\, .\,X[\bar x]$.
We have $\Diamond I(X)$, hence $\Box\Diamond I(X)$ by 5, which follows at the
original point from [[modal-b-implies-distinctness-necessary-r|B via ND]] and
[[distinctness-necessary-t-implies-modal-five|its type-$t$ instance]].

Consider any accessible point and any $Y$ of the same type there. Suppose that
both $X\land Y$ and $X\land\neg Y$ are possibly instantiated. Where the first
is instantiated, $X$ is an atom and therefore $X\le Y$. Where the second is
instantiated, $X\le\neg Y$. Both entailments are persistent. In particular, for
$p=(X\le Y)$, we have $\Diamond\Box p$ at the point under consideration.

By .2 there we have $\Box\Diamond p$. Starting where $X\le\neg Y$, we can thus
reach a point with both entailments, where $X$ is bottom. This contradicts
$\Box\Diamond I(X)$ from the original point. So $X$ necessarily decides every
$Y$, as required for a strong atom. Only .2 was assumed under a box.

## Consequences for Gallin Extensional Comprehension

With Actuality a true atom exists and is a self-atom. Hence under B and Actuality,
necessary .2 gives [[actuality-and-self-atoms-are-strong-atoms-t-imply-strong-actuality|Strong Actuality]],
and [[strong-actuality-and-b-imply-necessary-dot-two|the converse holds]].
Plenitude gives [[plenitude-r-implies-actuality|Actuality]] and
[[plenitude-r-implies-distinctness-necessary-r|ND]], hence B by 5. Thus Plenitude
and necessary .2 suffice for [[nd-and-strong-actuality-imply-gallin-comprehension|Gallin Extensional Comprehension]].

The following direct argument also describes how to produce the settled representative.

## Settled representatives by modal regularization

Assume Plenitude and necessary .2. For a current relation $X$, code tuples by $c(\bar x)=\lambda R.R\bar x$. These relational codes are injective by testing coordinate equalities. Let $A(z)$ say that $z$ codes a tuple satisfying $X$.

Apply Plenitude to the functional relation assigning $\top$ when $A(z)$ and $\bot$ otherwise. Its representing operation $F$ has those literal outputs. Consequently $P(\bar x)=F(c(\bar x))$ is settled with the required truth value on every current tuple.

Put $Y=\lambda\bar x.\Box\Diamond P(\bar x)$. It is currently coextensive with $X$, since regularization preserves settled truth values. Positive persistence follows from 4. For negative persistence, at every accessible point,

$$\Diamond\Box\neg p\ \longrightarrow\ \Diamond\Box\Box\neg p\ \longrightarrow\ \Box\Diamond\Box\neg p,$$

by 4 and .2. This is $\neg\Box\Diamond p\to\Box\neg\Box\Diamond p$. Necessary .2 makes the argument available for all arguments there, not only transported current ones. Both required boxed conditions follow without necessitating Plenitude. For nullary relations simply choose the appropriate settled truth value.
