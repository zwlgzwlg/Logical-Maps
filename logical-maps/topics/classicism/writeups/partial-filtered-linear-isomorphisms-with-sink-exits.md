# Partial filtered linear isomorphisms without Transversal

One action model separates Transversal from Mathematical Possibilism jointly with Grzegorczyk's axiom, necessary Irrecoverability and necessary Rigid Rigidity.

## The action

Let $V$ be a countably infinite-dimensional rational vector space and $W\le V$ a subspace of infinite dimension and codimension. Write $\pi:V\to V/W$ and let $G$ be the group of linear automorphisms preserving $W$ setwise.

The loop monoid $M$ consists of linear isomorphisms
$$h:D_h\longrightarrow V,\qquad D_h\le V,\qquad h[D_h\cap W]=W.$$
Composition is partial-map composition. The composite $kh$ has domain $h^{-1}[D_k]$, maps it bijectively onto $V$, and preserves and reflects membership in $W$. The identity belongs to $G\subseteq M$.

We use two elementary extension facts. A filtered isomorphism between finite-dimensional subspaces extends to a member of $G$, by extending bases adapted to $W$. Also, given $L\le N$ finite-dimensional and a filtered embedding $f:L\to V$, there is an $h\in M$ with $D_h\cap N=L$ and $h|_L=f$. Indeed, take an adapted complement $U$ of $N$ in $V$ and put $D_h=L+U$. Extend $f$ by matching adapted complementary bases in $D_h$ and $V$; both remaining distinguished and quotient dimensions are countably infinite.

Use the objects and exits of **Partial class isomorphisms with sink exits**: a source $r$ with loops $M$, and one exit to each of countably many separate sinks. Exits absorb all loops, and sinks have only their identities. Individuals are singletons everywhere. Sinks carry the full extensional hierarchy.

Recursively, a source relation $X$ has an extension $X_h$ on the source tuple domain at every loop and an arbitrary whole value at each sink. Require
$$X_{gh}=g[X_h]\quad(g\in G),$$
and require a finite-dimensional pin $N\le V$: agreement of two coefficients on $N$ as partial maps implies equality of their entire extensions. Propositions use the empty tuple. Transport is $(hX)_k=X_{kh}$, leaving sink coordinates unchanged; exit transport is projection. Identity is literal equality of profiles.

Transport obeys the composition laws and preserves admissibility: $h[N\cap D_h]$ pins $hX$. Agreement on a pin persists under postcomposition, so it also gives literal equality of transported entities. Hence abstraction with parameters is pinned by the sum of their pins. Equivariance follows by induction on formulas and terms: a unit bijects each entire quantified domain, conjugates the loop arrows and preserves the exits. Application uses the appropriate extension, transporting supplied arguments at continuations for partial application. Necessity quantifies over all outgoing arrows, and abstraction at a sink is ordinary extensional abstraction. These observations give closure under the typed operations, including higher quantification. Signature constants can be assigned source entities and transported as parameters; the assertions proved here are pure.

Write $G_N$ for the pointwise stabilizer of $N$. Every tuple set $E$ invariant under $G_N$ occurs as an actual extension. At $h$ use $g[E]$ if some $g\in G$ agrees with $h$ on $N$, and the empty extension otherwise. Give it empty sink extensions. The rule is well-defined by invariance, equivariant and pinned by $N$. In particular, finite sets of tuples and all singletons are admitted actual extensions.

## Modal descent

Let $p$ be true at $r$, with pin $N$. If it holds at a sink, that sink witnesses Grzegorczyk's axiom. Otherwise choose a true loop $h$ minimizing $\dim(N\cap D_h)$.

Along a continuation $kh$ the live subspace of $N$ can only shrink. If its dimension remains unchanged, the live subspace is unchanged, and the restrictions of $h$ and $kh$ there differ by a target unit: extend the filtered isomorphism between their images. Thus pinning and scalar equivariance give the same truth value. Consequently every false loop continuation has strictly smaller live dimension, and none of its further loop continuations can be true, by minimality. The sinks cannot restore truth either.

This proves Grzegorczyk's axiom. The same witness satisfies Irrecoverability, since after a loss the inner antecedent $p$ is necessarily false. The source argument applies at every loop target, and the sink identities satisfy Irrecoverability trivially. Thus Irrecoverability holds necessarily.

## Necessary Rigid Rigidity

Every loop has local unit sections. Given $h$ and a finite-dimensional $T$, extend $h^{-1}|_T$ to $g\in G$. Then $hg$ fixes $T$ pointwise. If $T$ pins a rigid target relation $Y$, the relation $gY$ is rigid by unit transport, and $h(gY)=Y$ literally.

At the sinks every entity has a canonical source lift. Recursively lift the individual uniquely, and lift a sink relation by using the tuples of canonical lifts of its members at every loop and the original relation at every sink, identifying the identical extensional hierarchies. These profiles are empty-pinned and fixed by all loops. Their extensions at every arrow are exactly the images of their current extensions, hereditarily, so the lifts are rigid.

Indeed, hereditary exact images imply persistence and weak inextensibility at every successor: a relation necessarily accepting all current members must accept every tuple in every subsequent image. This is the exact-image criterion used in **Partial class isomorphisms with sink exits**.

Rigidity persists under transport. Conversely the two lifting arguments show that every rigid relation at any target is transported from a rigid current relation. The rigidity classifier therefore has exact-image extensions at all arrows, hereditarily by composition. It is rigid, and the same holds at the sinks. This proves necessary Rigid Rigidity at every relational arity.

## Mathematical Possibilism

First, every infinite admitted carrier contains a countably infinite subset fixed pointwise by one pin stabilizer. Let its actual extension $B$ be invariant under $G_P$. If all members are fixed by $G_P$, this is immediate. Otherwise take $x\in B$ and $g\in G_P$ with $gx\ne x$, and let $S\supseteq P$ pin $x$.

Choose vectors $a_i$ extending an adapted basis of $P$ to one of $S$. Choose a matching fresh frame $b_i$: for the distinguished vectors choose vectors in $W$ independent modulo $S+gS$, and for the others choose vectors whose quotient images are independent modulo $\pi(S+gS)$. Both frames obtained by adjoining the $b_i$ to the basis of $S$ or its $g$-image are adapted.

For either $d_i=a_i$ or $d_i=ga_i$, define a linear map $L_d$ by
$$L_d(d_i)=L_d(b_i)=b_i-d_i,$$
vanishing on $P$ and an adapted complement of the displayed frame. Then $L_d^2=0$ and $L_d[W]\subseteq W$. The maps $u_d(t)=1+tL_d$ form a rational additive shear group in $G_P$. Since $u_a(1)$ and $u_{ga}(1)g$ agree on $S$, they transport $x$ identically. Hence at least one of the two shear groups moves $x$.

Its orbit is countably infinite: a divisible abelian group has no nontrivial finite quotient. The orbit lies in $B$, and all its members are pinned by $T=S+gS+\langle b_i\rangle$, which the shears preserve. This proves the assertion.

Apply the singleton-individual threshold calculation of **Partial class isomorphisms with sink exits**. The uniform individual order/field threshold tables form a finite list closed under zero and the restricted-initial-segment successor. For the rigid-limit step here, a rigid family whose current members belong to that list has exactly their images at every arrow: persistence gives one inclusion, and the finite disjunction of equalities to its literal current members is a necessary cover by weak inextensibility. Thus the same uniform threshold calculation applies to its limit. The finite list itself is available by a finite disjunction of equalities, so the inductive ordinal benchmark $H$ is finite.

Take the countably infinite subset $Y$ just constructed. All external relations on its points are admitted as actual extensions by common-pin invariance. Consequently $H<Y$ and every strictly smaller subcollection $A$ is finite. Choose $2^{|A|}$ points of $Y$ as codes. Relate each code to exactly the properties whose actual extension is its assigned subset of $A$. This relation is invariant under the common stabilizer, hence admitted. It codes nonrigid properties too and assigns the same unique code to coextensive properties. Thus $Y$ is power-closed, and every infinite carrier fails Small.

Every finite Boolean algebra is represented by the interval below a proposition empty on loops and true at precisely as many sinks as the algebra has atoms. The interval consists exactly of subsets of those sink bits. Its finite order-isomorphism graph is admitted by the common-pin argument. This proves forcing-possibilism at every admitted carrier type.

## Failure of Transversal

For $a\in V$ let $p_a$ report that $a$ is live on a loop, with bottom sink coordinates. It is pinned by $\langle a\rangle$, and $gp_a=p_{ga}$. Nonproportional nonzero vectors have distinct survival propositions by the finite restriction extension fact.

For a coset $C=c+W$, the set $E_C=\{p_a:a\in C\}$ is an admitted actual extension, since fixing $c$ preserves it.

Suppose a transversal has pin $P$. Choose $c\notin P+W$. Its unique selected representative $Y$ of $E_C$ must be fixed literally by every unit fixing $P$ and preserving $C$ setwise. Take a pin $S\supseteq P$ of $Y$. Add to the members of a basis of a complement of $P$ in $S$ distinct vectors of $W$ independent modulo $S$, fixing those new vectors and extending by the identity on a complementary basis. This gives a unit fixing $P$ and inducing the identity modulo $W$. The moved subspace $S'$ therefore also pins $Y$, with $S\cap S'=P$.

Choose a loop $h$ whose restriction to $S+S'$ has domain exactly $S$ and is the identity there. Then $Y_h=E_C$. Postcompose by a unit $v$ fixing $P$ and sending $c$ to a vector with quotient direction independent of $\pi c$ modulo $\pi P$. The maps $vh$ and $h$ agree on $S'$ as partial maps, so $Y_{vh}=Y_h$. Equivariance instead requires $Y_{vh}=v[E_C]\ne E_C$: vectors in the two cosets are nonproportional across cosets and hence have different survival propositions.

This contradiction refutes Transversal already for properties of propositions. The identity arrow also refutes its necessary form.
