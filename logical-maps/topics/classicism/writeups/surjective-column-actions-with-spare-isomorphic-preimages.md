# Surjective column actions with spare isomorphic preimages

There is a single countermodel to all seven implications. The construction allows the image of a column to select one point from each of infinitely many pairs. Additional columns ensure surjectivity without making that selection finitely supportable. They also allow a factorization argument establishing the preservation of weak rigidity.

## The action monoid

Take a countable disjoint union of countably many columns of each of two kinds:

- single columns, each a copy of $\mathbb N$;
- double columns, each a copy of $\mathbb N\times\{0,1\}$, with pairs indexed by $\mathbb N$.

An arrow sends each source column into one target column. Different source columns may have the same target column. The permitted restrictions are as follows, always inducing a bijection of index sets:

| Source | Target | Restriction |
|---|---|---|
| Single | Single | Bijection |
| Single | Double | Selection of one member of each target pair |
| Double | Single | Collapse of each source pair |
| Double | Double | Pair-preserving bijection, or collapse of each source pair onto one member of the corresponding target pair |

Impose the additional requirement that **every target column have at least one source column mapping isomorphically onto it**. A column isomorphism means one of the bijections in the table.

These arrows form a monoid $M$. The restrictions compose as specified in the table: in particular a collapse cannot subsequently separate a pair. Isomorphic preimage columns for a composite are obtained by successively taking isomorphic preimage columns for its factors. The identity belongs to $M$.

Any prescribed permitted restrictions on finitely many source columns extend to an arrow: assign unused columns of each kind bijectively to all target columns of that kind by column isomorphisms. We will use this extension fact repeatedly.

The symmetry group $G$ consists of permutations of the columns within each kind, with independent column isomorphisms. These are invertible arrows.

## Typed domains and interpretation

Use the symmetric ideally-full action semantics of *One new individual at the upper point*. Explicitly, for argument types $\bar\sigma$, take as relations all families $F$ assigning to each $h\in M$ an extension $F(h)$ in the product of the argument domains, subject to

$$
F(\gamma h)=\gamma[F(h)]\qquad(\gamma\in G)
$$

and the existence of a finite set $S$ of individuals, a pin, such that agreement on $S$ gives equal extensions. For propositions use the singleton empty-tuple product. The domains are defined recursively by type. Individual transport is the given action, and relation transport is

$$
(f\cdot F)(g)=F(gf).
$$

A pin $S$ for $F$ gives the pin $f[S]$ for its transport. Arrows agreeing on $S$ give literally equal transports of $F$, since agreement survives postcomposition. Individuals have singleton pins; finite tuples have pins obtained by union. Below we suppress the transport dot where convenient.

Identity is literal equality of entities, so relation identity requires equality of whole families. Native entailment $F\le H$ is inclusion at every arrow. Current coextension is only equality of extensions at the identity.

For abstraction, evaluate the body at each arrow with the free parameters transported there and the bound arguments ranging over the entire target domains. The union of the parameter pins pins this family, by equality of transported parameters. Symmetry covariance follows by induction on the body: symmetries act bijectively on every typed domain, reindexing the quantifiers, and composition with an inverse symmetry reindexes the modal continuations. The same interpretation gives the transport law for abstraction. Thus these are closed typed domains, including for higher quantification. Top at each relational type is an empty-pin family preserved by every transport, giving the indicated signature interpretation.

Every arrow $f$ has the following finite right-inverse property: for each finite set $S$ there is an arrow $j$ such that $fj$ fixes $S$. On each column meeting $S$, prescribe for $j$ the inverse of an isomorphic preimage restriction of $f$, then extend. Consequently every typed transport is surjective: given an entity $a$ pinned by $S$, we have $f(ja)=a$.

Thus if every current argument necessarily satisfies a predicate, every argument at every continuation satisfies its transport. This proves Barcan at all types. There is just one object, so the closed schemas proved at its identity hold necessarily as well.

## Weakly inextensible coextensions

For a relation $Y$ with current extension $A$, a sufficient condition for weak inextensibility is

$$
Y(h)\subseteq h[A]\qquad(h\in M),
$$

where images use componentwise transport. Indeed, any test necessarily accepting every current member contains these images at every arrow.

Let $A=X(1)$ for any admitted relation $X$. Enlarge a finite pin $S$ for $X$ so that in every double column it meets it contains both members of some pair. Define

$$
Y(h)=\begin{cases}
\gamma[A]&\text{if }h|_S=\gamma|_S\text{ for some }\gamma\in G,\\
\varnothing&\text{otherwise}.
\end{cases}
$$

The stabilizer of $S$ fixes $A$ setwise, making the definition independent of the witness. This family is equivariant, pinned by $S$, and currently coextensive with $X$.

Suppose $h$ agrees with $\gamma$ on $S$. On the columns meeting $S$, called marked columns, $h$ acts by isomorphisms into distinct columns, with the same column destinations as $\gamma$. The enlarged pin ensures this even for double columns. Given $b\in\gamma[A]$, let $T$ pin $b$. There is a symmetry $\delta$ fixing $S$ pointwise with

$$
h\delta|_{\gamma^{-1}[T]}=\gamma|_{\gamma^{-1}[T]}.
$$

Indeed, on marked columns use the inverse of the corresponding restriction of $h$ composed with $\gamma$. For each further column meeting $\gamma^{-1}[T]$, use an isomorphic preimage column under $h$ of its destination under $\gamma$. These preimage columns are distinct and unmarked. The resulting finite partial permutation of columns extends to a symmetry.

Now $\delta\gamma^{-1}b\in A$ and $h\delta\gamma^{-1}b=b$. This proves the sufficient condition, hence Weakly Inextensible Comprehension at every relational type, necessarily.

## Preservation of weak rigidity

Weak rigidity combines persistence with weak inextensibility. We prove that for every weakly rigid $F$,

$$
F(gf)=g[F(f)]\qquad(f,g\in M).\tag{1}
$$

Write $A=F(1)$. First note the following finite approximation consequence of weak inextensibility. For any finite set $S$ the test

$$
Z_S(r)=\bigcup_{h|_S=r|_S}h[A]
$$

is admitted: it is pinned by $S$ and equivariant by postcomposition with symmetries and their inverses. It necessarily accepts every member of $A$. Consequently, for each $b\in F(r)$ and finite $S$ there are $h$ agreeing with $r$ on $S$ and $a\in A$ with $ha=b$.

Fix an enlarged pin $P$ for $F$ as above, and call the columns meeting $P$ marked. Put $r=gf$ and take $b\in F(r)$. Use finite approximation at $P$ to get $ha=b$ with $a\in A$ and $h|_P=r|_P$.

For each marked column $C$, choose a distinct intermediate column $D_C$ of the kind of $r(C)$, where column images here denote destination columns. Choose an isomorphism $c_C:D_C\to r(C)$. Prescribe two arrows $d,k$ on the marked columns by

$$
d|_C=c_C^{-1}r|_C,\qquad k|_C=c_C^{-1}h|_C.
$$

They agree on $P$. Extend $d$ arbitrarily. Extend $k$ and construct an arrow $c$ restricting to $c_C$ on $D_C$ so that $ck$ agrees with $h$ on a pin for $a$: for each additional column meeting that pin, route its $h$-restriction through a fresh intermediate column isomorphic to its destination, using that isomorphism for $c$. All remaining restrictions can be completed by the extension fact.

Persistence gives $b'=ka\in F(k)=F(d)$, and $cb'=b$. Take a finite pin $T$ for $b'$. Enlarge $P$ to $P'$ by including, in each marked $C$, the source indices corresponding under $d$ to every index of $T\cap D_C$, including both members of each such source pair when $C$ is double.

Apply finite approximation again, now to $b'\in F(d)$ at $P'$. Obtain $a'\in A$ and $k'$ agreeing with $d$ on $P'$ such that $k'a'=b'$. On each marked column, $k'$ and $d$ have the same destination and restriction kind. Hence there is a symmetry $\theta$ acting independently within the distinct $D_C$ such that

$$
\theta k'|_C=d|_C
$$

on every marked column. It can fix $T$ pointwise: the prescribed index bijections and selected members already agree at all indices touched by $T$. For a selection or collapse into a double column, matching the selected members determines the matching of their mates as well. Outside the $D_C$ use the identity.

Thus $q=c\theta k'$ agrees with $gf$ on the entirety of every marked column, and $qa'=b$. Construct $f'$ equal to $f$ on marked columns. On each additional column meeting a pin for $a'$, factor the restriction of $q$ through an isomorphic preimage column under $g$, using the inverse isomorphism to define $f'$. Extend to an arrow. Now

$$
f'a'\in F(f')=F(f),\qquad g(f'a')=qa'=b.
$$

This proves the difficult inclusion in (1). For the converse, persistence gives $h[A]\subseteq F(h)$ at every arrow, and the inclusion just proved with $f=1$ gives $F(h)\subseteq h[A]$. Thus $F(h)=h[A]$ for every $h$, proving (1) outright.

By (1), every transport of a weakly rigid relation is persistent and satisfies the sufficient condition for weak inextensibility. It is therefore weakly rigid. Conversely, every weakly rigid $H$ is the image under any specified $f$ of a weakly rigid relation: choose $j$ with $fj$ fixing a pin of $H$ and use $jH$, which is weakly rigid by preservation.

The admitted property defined by weak rigidity consequently has at every arrow exactly the image of its current extension. It is itself persistent and weakly inextensible. This proves necessary weak rigidity of weak rigidity at all relational types. Both the approximation and factorization arguments allow arbitrary finite typed tuples, including the empty tuple.

## Failure of Inextensible Comprehension

Fix a single column $C$. Its individuals form an admitted current extension: at each arrow take the entire destination column of $C$, an equivariant family pinned by one member of $C$.

Suppose $Y$ is an inextensible coextension, pinned by a finite $S$. Weak inextensibility at the identity implies

$$
Y(h)\subseteq h[C]\qquad(h\in M).
$$

Indeed, first test by the entire destination column. For each $x\in C$, further test by that column minus the mate of $h(x)$ when the destination is double, leaving the whole column otherwise. Each test is equivariant, pinned by $x$, and necessarily accepts all members of $C$. Together they exclude every unselected point.

Choose a double column $D$ disjoint from $S$. Let $f$ send $C$ to $D$ by the section $n\mapsto(n,0)$ and fix all other columns meeting $S$. Complete these restrictions to an arrow. Choose $n$ outside the indices of $S\cap C$. Another arrow $f'$ can agree on $S$ while reversing the selection at $n$. Pinning and the preceding inclusion imply that $Y(f)=Y(f')$ misses the entire pair $P_n$ in $D$.

Choose an arrow $m$ collapsing $D$ onto $C$ by the index correspondence and fixing the other columns meeting $S$ apart from $C$. Then $mf$ fixes $S$, so $Y(mf)=C$.

At the continuation $f$, use the test whose extension at each $l$ is the complement of $l[P_n]$ in the individual domain. This is equivariant and pinned by the two members of $P_n$. It necessarily accepts every member of $Y(f)$, since these belong to $D$ outside $P_n$ and column restrictions preserve distinct indices. Inextensibility requires weak inextensibility of $fY$, so at $m$ we must have

$$
Y(mf)\subseteq \operatorname{dom}(e)\setminus m[P_n].
$$

But $m[P_n]$ is the singleton consisting of the individual indexed by $n$ in $C$, contradicting $Y(mf)=C$.

Thus Inextensible Comprehension fails already for unary relations on individuals, simultaneously with all the stated positive schemas.
