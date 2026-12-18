# □Rigid Comprehension and Rigid Power imply the Necessity of Second-Order Analysis

GPT-6.3 Astra (OpenAI), prompted by Andrew Bacon, 18 December 2026. Informal proof.

This answers the question at the end of [Cian Dorr's argument with infinity](necessary-rigid-comprehension-rigid-power-and-necessary-axiom-of-infinity-e-imply-necessity-of-second-order-analysis.html),
which uses Neil Barton and Zachary Goodsell, *Continuum Contingency*, §§5.6–5.9.
The restriction on distinctness comes from the strategy in Andrew Bacon,
*Could the truths of mathematics have been different?*, Appendix C.2.
All powers and all appeals to inextensibility here use the original modality.

**Theorem.** Over Classicism, $\Box\mathrm{RC}+\mathrm{RP}$ entails the Necessity of Second-Order
Analysis. For each type $\sigma$ and each second-order analytical sentence $A$ in the
Logical Maps language, it proves

$$
 \Box\forall\mathfrak R\,(\operatorname{Real}_\sigma(\mathfrak R)\to A(\mathfrak R))
 \quad\lor\quad
 \Box\forall\mathfrak R\,(\operatorname{Real}_\sigma(\mathfrak R)\to\neg A(\mathfrak R)).
 \qquad (1)
$$

This includes the non-contingency of CH. There is no infinity premise. Rigid Power is used
only at the point of evaluation. Section 4 reduces its use to one bound per type $\sigma$.

The issue is that two different numbers may become identical. Only worlds carrying real
number structures matter for (1). We keep the ordinary notion of rigidity throughout and
require distinctness to be preserved only where successor is injective. The proof does not
require that any particular real number structure necessarily remain one.

## 1. Where numbers must stay distinct

Fix $\sigma$ and put $\nu=(\sigma\to t)\to t$. Use the Frege numbers $N=\mathbb N_\sigma$
of type $\nu\to t$. Thus $N$ is the least property containing $0$ and closed under $s$,
where

$$
 0 F\ \longleftrightarrow\ \neg\exists x\,Fx,\qquad
 (s n)F\ \longleftrightarrow\ \exists x\,\bigl(Fx\land n(\lambda y.\,Fy\land y\ne x)\bigr).
$$

Write $G$ for $I^*_\sigma$, the assertion that on $N$, zero is no successor and $s$ is injective.
A real number structure at $\sigma$ implies $G$ locally, as shown in Section 3.

For relations write $F\le H$ for $\Box\forall\bar x(F[\bar x]\to H[\bar x])$. Rigid Comprehension
($\mathrm{RC}$) gives every relation a coextensive rigid representative. A rigid relation
$F$ satisfies both clauses below at every accessible point, including the current one. In
the second clause $\psi$ can have arbitrary parameters.

$$
 F[\bar a]\to\Box F[\bar a],\qquad
 \bigl[\forall\bar x(F[\bar x]\to\Box\psi(\bar x))\bigr]
 \ \to\ \Box\forall\bar x(F[\bar x]\to\psi(\bar x)).
 \qquad (2)
$$

**Rigidity of $N$ needs no infinity assumption.** In $\mathsf C$, $Nn\to\Box Nn$ by induction
on $n$ with the property $\lambda n.\Box Nn$. The base and step use the necessary truth
of the defining closure laws. By actual $\mathrm{RC}$ take a rigid $Z$ currently coextensive
with $N$. Then $\Box Z0$ and $\forall n(Zn\to\Box Z(s n))$ by persistence of $Z$. By (2),
$Z$ is necessarily closed under $s$. Hence $N\le Z$ by leastness at each world. Conversely,
$Z\le N$ by (2) and persistence of numberhood. Intensionality gives $N=Z$, so $N$ is rigid.

**Distinctness is conditional.** For $m,n\in N$ we have

$$
 m\ne n\quad\longrightarrow\quad \Box(G\to m\ne n).
 \qquad (3)
$$

Induct on $m$ with the property $\forall n\in N\,(\Diamond(G\land m=n)\to m=n)$. Every number
is zero or a successor of a number, by induction. The mixed cases are impossible by $G$
and persistence of numberhood. In the successor case, $\Diamond(G\land s a=s b)$ gives $\Diamond(G\land a=b)$
by injectivity there. The induction hypothesis gives $a=b$. This proves (3) without assuming
either $G$ or $\Box G$.

## 2. Truth under the condition $G$

For a relation $D$ of any arity let its rigid power be

$$
 \mathcal P_r(D)=\lambda X.\,\operatorname{Rigid}(X)\land X\le D.
$$

Rigid Power says that $\mathcal P_r(D)$ is rigid if $D$ is rigid. In particular, $R=\mathcal P_r(N)$
is rigid. Use $N$ and $R$ as the two sorts in an auxiliary interpretation. Membership of
a number $n$ in a real $X$ is $Xn$. The translation has a truth value at the evaluation
point even if no real number structure exists there.

**Negative membership.** Suppose $D$ is a domain whose distinct members satisfy (3), and
$X\in\mathcal P_r(D)$. If $a\in D$ and $\neg Xa$, each $b$ with $Xb$ is a member of $D$
distinct from $a$. Thus

$$
  \forall b\,(Xb\to\Box(G\to b\ne a)).
$$

Apply (2) to $X$ with $\psi(b)=(G\to b\ne a)$. It follows that $\Box(G\to\neg Xa)$. Positive
membership persists outright. The argument works for a tuple by taking a coordinate in which
it differs from the given tuple.

Distinct $X,Y\in R$ differ on a current number. Indeed, coextensive rigid properties are
identical by (2) in both directions and Intensionality. A distinguishing number continues
to distinguish $X,Y$ whenever $G$ holds, by the preceding paragraph. Hence (3) holds for
the members of $R$ too.

**Relation variables.** For each sequence of argument sorts $D_i\in\{N,R\}$ form

$$
 F[\bar x]=\bigwedge_{i=1}^k D_i x_i,\qquad B_{D_1,\ldots,D_k}=\mathcal P_r(F).
$$

The product relation is rigid. Persistence is componentwise. For inextensibility, start
with $\forall x\in D_1\,\forall y\in D_2\,\Box\psi(x,y)$, apply (2) to $D_2$ and then to
$D_1$, and repeat for longer tuples. This works at every world. Thus $B_{D_1,\ldots,D_k}$
is rigid by actual $\mathrm{RP}$. Quantify a relation variable $Q$ of the indicated sorts
over this property. For such $Q$ and a current tuple $\bar a$ in the product, we have

$$
 Q[\bar a]\to\Box Q[\bar a],\qquad
 \neg Q[\bar a]\to\Box(G\to\neg Q[\bar a]).
$$

In particular, the quantifier domain for relations is rigid even if its individual members
can coincide at worlds where $G$ fails.

**Formula induction.** Interpret successor by $y=s x$. Expand sum and product by the map's
recursion clauses with variables restricted to the number sort and binary relations represented
as above. Write $A^\dagger$ for the resulting translation. For each translated formula $\varphi$
with current parameters in its designated domains we obtain

$$
 \varphi\to\Box(G\to\varphi),\qquad
 \neg\varphi\to\Box(G\to\neg\varphi).
 \qquad (4)
$$

The atomic cases follow from (3), necessity of identity and the membership argument. The
Boolean cases follow by propositional logic and K. If $\forall x\in D\,\theta(x)$ holds,
induction gives $\forall x\in D\,\Box(G\to\theta(x))$. Applying (2) to $D$ gives $\Box(G\to\forall x\in D\,\theta(x))$.
If the universal fails, a current counterexample persists in $D$ and still falsifies $\theta$
under $G$. This covers all three kinds of quantifier. The condition $G$ occurs *inside*
the test $\lambda x.(G\to\theta(x))$ in (2). There is no appeal to a Barcan principle or
to Rigid Power for a relativized modality.

## 3. Comparison with arbitrary real number structures

We verify the local assertions needed to relate (4) to (1). All subsets and relations used
here are internal to the higher-order language. In the map, $\mathfrak R$ consists of a
Peano system on some entities of type $\sigma$, entities of that type representing subsets
of its numbers, and a membership relation. Every property of the numbers is represented
by exactly one real. The two sorts may overlap. The syntax specifies a sort for each argument
place.

**The arithmetic condition.** At a point with $\operatorname{Real}_\sigma(\mathfrak R)$
the number domain of $\mathfrak R$ admits an injective self-map omitting zero, given by
its successor relation. If the universal property at $\sigma$ were Frege-finite, its subproperty
of numbers would be finite and therefore Dedekind-finite. This contradicts the successor
condition. Hence the Axiom of Infinity holds at $\sigma$ at this point, and so does $I^*_\sigma$.

For the last inference, every finite cardinality is instantiated, by induction. Given a
property of cardinality $n$, there is an object outside it, and adjoining that object realizes
$s n$. If $s m=s n$, remove a member of a common instance. The remainder has both counts
$m,n$, which are therefore identical. Zero differs from each successor on the empty property.
The Background lemmas on finite relations, removal and numbers with a common instance prove
the subproperty, removal and common-instance facts in $\mathsf C$. Thus $\Box\forall\mathfrak R\,(\operatorname{Real}_\sigma(\mathfrak R)\to G)$
is available without any extra premise.

**Fullness at each relevant point.** Work at an arbitrary accessible point with $G$. The
least inductive domain $N$ with $0,s$ is a Peano system there. For any current relation
$T$ on the argument types of a rigid bound $D$, use $\mathrm{RC}$ there to take a rigid
$Q$ coextensive with $T\land D$. Then each $Q$-tuple currently satisfies $D$ and therefore
necessarily satisfies $D$. Inextensibility of $Q$ gives $Q\le D$. Thus $Q\in\mathcal P_r(D)$
and it represents $T$ on $D$.

Applied to $N$, this gives fullness of $R$, and rigidity gives extensionality. Applied to
each product, it justifies the unrestricted relation quantifiers of the original sentence.
An analytical formula tests its relation variables only by application on the designated
sorts. Hence agreement on those tuples suffices. In the recursion for sum the least relation
generated from $(0,m)$ lies in $N^2$, since $N^2$ itself is closed under the step. The same
holds for product using this fact about sum. Restricting both recursions to numbers therefore
preserves their values.

**Transfer.** The number sort of any $\mathfrak R$ at this point is isomorphic to $N$ by
the least relation matching zeros and matching successors. Induction on each side gives
totality and uniqueness. Matching reals by corresponding members then gives a bijection
by fullness and extensionality on both sides. Relations transfer in both directions by $\lambda$-abstraction
along these two bijections, using the appropriate sort in each coordinate. This is the map's
categoricity argument. Consequently

$$
 \Box\forall\mathfrak R\,\bigl(\operatorname{Real}_\sigma(\mathfrak R)\to(A(\mathfrak R)\leftrightarrow A^\dagger)\bigr).
 \qquad (5)
$$

Here $\Box\mathrm{RC}$ supplies $\mathrm{RC}$ at the point of comparison. The rigidities
established at the evaluation point hold necessarily by modal axiom 4. No application of
$\mathrm{RP}$ at a later point is needed.

By excluded middle at the evaluation point, either $A^\dagger$ or $\neg A^\dagger$. In the
first case (4) gives $\Box(G\to A^\dagger)$ and (5) gives the first disjunct of (1). In
the second case the same reasoning gives the second disjunct. This also covers the case
in which there is no actual real number structure. $\square$

## 4. One application of Rigid Power suffices

For a fixed $\sigma$ we can dispense with every product power in Section 2. We can then
recover the two remaining powers from a single application of $\mathrm{RP}$.

**Two unary powers.** It suffices that $R=\mathcal P_r(N)$ and $B=\mathcal P_r(R)$ be rigid.
Indeed, use only the three quantifier domains $N,R,B$ in (4), with atoms for equality on
$N,R$, successor and the two membership relations. The required coding need be correct only
where $G$ holds. At such a point, $R$ and $B$ represent all local properties of numbers
and reals respectively, by the fullness argument in Section 3.

First define $i\preceq j$ by requiring $j$ to belong to every successor-closed member of
$R$ containing $i$. This is the usual linear order by Peano induction. An ordered pair of
numbers is coded by the real

$$
  c(i,j)=\{s i,s j\}\ \cup\ \{0\mid i\prec j\}.
$$

The nonzero entries give the unordered pair, including the diagonal case. Zero records the
orientation. Thus a class in $B$ can code any binary relation on $N$. This suffices for
the recursion clauses defining sum and product, so there is no presupposition of an arithmetical
pairing function.

Next code a number by its singleton real and a pair of reals by the real whose even and
odd positions record the two inputs, respectively. Iterating gives an injection of each
fixed finite product of the two sorts into $R$. A class in $B$ codes any relation on that
product by holding of exactly the codes of its tuples. All definitions here are formulas
with bounded quantifiers over $N,R,B$. A coded application says that some real codes the
tuple and belongs to the class. Equation (4) applies even if the coding fails where $G$
is false.

**A single bound.** In fact, for any rigid unary $N$ and $R=\mathcal P_r(N)$, we have in $\mathsf C$

$$
 \operatorname{Rigid}(R)\land\operatorname{Rigid}(\mathcal P_r(R))\ \longleftrightarrow\
 \exists Z\,\bigl(\operatorname{Rigid}(Z)\land Z\equiv R\land\operatorname{Rigid}(\mathcal P_r(Z))\bigr),
 \qquad (6)
$$

where $\equiv$ denotes current coextension. From left to right take $Z=R$. For the converse
take any witness $Z$. We show $Z=R$.

First, $Z\le\mathcal P_r(N)$ by (2), since being rigid and entailing $N$ are both persistent.
For $H_n=\lambda m.\,m=n$, each current $n\in N$ has $Z(H_n)$ since haecceities are rigid
and membership in $N$ persists. By persistence of $Z$ and (2) for $N$, necessarily every
member of $N$ has its singleton in $Z$.

For $U\in\mathcal P_r(Z)$ let $\bigcup U=\lambda n.\exists X\,(UX\land Xn)$. This is a rigid
subproperty of $N$ by the Background lemma on rigid unions of rigid families. Thus $Z(\bigcup U)$
holds currently and hence necessarily. Applying (2) to $\mathcal P_r(Z)$ gives $\Box\forall U\in\mathcal P_r(Z)\, Z(\bigcup U)$.

At any accessible point take $X\in\mathcal P_r(N)$. Its direct image $U=\lambda Y.\exists n\,(Xn\land Y=H_n)$
is rigid by the Background lemma on rigid direct images and entails $Z$ by the singleton
fact and modal axiom 4. Hence $Z(\bigcup U)$. Since $\bigcup U=X$ by Intensionality, $\mathcal P_r(N)\le Z$.
Thus $Z=\mathcal P_r(N)$, yielding both rigidities. $\square$

For the theorem, actual $\mathrm{RC}$ supplies the rigid $Z$ coextensive with $R$. Applying
$\mathrm{RP}$ to this $Z$ alone completes the right side of (6). The construction still
uses $\Box\mathrm{RC}$ for fullness, at the two unary relation types $\nu\to t$ and $(\nu\to t)\to t$.
