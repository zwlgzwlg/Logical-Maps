# Necessity of analysis from Boolean joins and Rigid Power

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.

We prove two implications in C.

* Necessary Countable Boolean Completeness and Rigid Power imply Necessity of Analysis.
* Necessary Boolean Completeness and Rigid Power imply Necessity of Second-Order Analysis.

Both use Rigid Power only at the point of evaluation. The proof adapts the
[argument with necessary Rigid Comprehension](necessary-rigid-comprehension-and-rigid-power-imply-necessity-of-second-order-analysis.html)
of GPT-6.3 Astra (OpenAI), prompted by Andrew Bacon, 18 December 2026, which
extends Cian Dorr's argument using Neil Barton and Zachary Goodsell.
The new step uses two Boolean joins on a domain that can collapse to a singleton.

## Recording a selection

Suppose the singletons of the current members of $S$ have a join $J$
under entailment. Then $J$ records every positive answer permanently.
It records negative answers as far as distinctness permits.

* For $x\in S$, the singleton of $x$ entails $J$, so $\Box Jx$.
  Thus $\lambda y.\Box Jy$ bounds all the singletons by 4, and
  $J$ is persistent.
* If every $x\in S$ satisfies $\Box(H\to x\ne z)$, then
  $\lambda y.(H\to y\ne z)$ bounds every singleton. It bounds their
  join, giving $\Box(H\to\neg Jz)$.

The [transfer of Atomicity](modal-b-and-necessary-rigid-comprehension-imply-atomicity.html)
uses this with $H=\top$. Here it matters that distinctness need hold
only while $H$ holds.

## 1. Two joins

Fix a proposition $H$ with $\Box(\neg H\to\Box\neg H)$. Let $D$ be a rigid
unary relation with a distinguished member $d$. Suppose the following
conditions hold at every accessible point.

* Where $\neg H$, the only current member of $D$ is $d$.
* Where $H$, distinct current members $x,y$ of $D$ satisfy $\Box(H\to x\ne y)$.

At any such point satisfying $H$, partition the current members of $D$
other than $d$ into two parts $S,T$ by a local predicate. Assume the
haecceities of the members of each part have a least upper bound under
entailment. Let $P$ be the join for $S$ disjoined with the haecceity of
$d$, and define $Q$ likewise from $T$.

Both $P,Q$ entail $D$ since membership of $D$ persists. Each is the join
of its singletons including that of $d$, so each is persistent by the
preceding calculation. For $x\in S$, all generators of $Q$ are distinct
from $x$ whenever $H$ holds. Hence $\Box(H\to\neg Qx)$. The same
argument exchanges $S$ and $T$. In particular $P,Q$ have
the intended current members, with $d$ in both. Each current member
$x$ of $D$ necessarily satisfies

$$
(Px\lor Qx)\land((Px\land Qx)\to x=d).
$$

For coverage use persistence. For the second conjunct use the exclusions
at $H$ and collapse at $\neg H$. Weak inextensibility of $D$ therefore
gives this formula necessarily for all members of $D$.

Now at any further accessible point take a test $Z$ necessary of each
current $P$-member. Each current $D$-member necessarily satisfies
$Qx\lor Zx$ by coverage and persistence of $Q$. Hence $D\le Q\lor Z$
by weak inextensibility of $D$ there. A $P$-member also in $Q$ must
equal $d$, which necessarily satisfies $Z$ since $d$ belongs to $P$
throughout. Thus $P\le Z$. This proves rigidity of $P$, and likewise of $Q$.

## 2. A domain of representatives

At the initial point put

$$
D^+=\lambda X.\,\operatorname{Rigid}(X)\land (X\le D)\land Xd,
\qquad d^+=\lambda y.\,y=d.
$$

This $D^+$ is the direct image of the rigid power of $D$ under
$X\mapsto X\lor d^+$. Indeed, binary unions of rigid relations are rigid
by applying each rigidity clause to both relations, and each member of
$D^+$ is its own image. So $D^+$ is rigid by Rigid Power and the
[direct image lemma](../index.html#background/rigidity). It contains $d^+$.
Where $\neg H$, collapse persists and every member is identical to $d^+$
by Intensionality.

At any $H$-point distinct $X,Y$ in $D^+$ differ on a current member of
$D$, since coextensive weakly rigid relations are identical. If $Xx$ and
$\neg Yx$, apply weak inextensibility of $Y$ to
$\lambda y.(H\to y\ne x)$. This gives $\Box(H\to\neg Yx)$ since all
current members of $Y$ are conditionally distinct from $x$. By persistence
of $X$, $X$ and $Y$ stay distinct under $H$. This also proves that both
membership and nonmembership persist under $H$.

Thus $D^+,d^+$ again satisfy the two conditions of Section 1. At any
$H$-point with the required joins, Section 1 gives a unique member of
$D^+$ for every local subset of the nondistinguished members of $D$.
In particular $d^+$ represents the empty subset.

## 3. Numbers and reals

Fix a type $\sigma$. Put $\nu=(\sigma t)t$, let $N=\mathbb N_\sigma$
be the Frege numbers of type $\nu$, and take
$H=\Diamond\operatorname{AxInf}_\sigma$. This $H$ satisfies the required
condition by 4. Necessary Countable Boolean Completeness makes $N$
weakly inextensible everywhere by the [lemma on the numbers](../index.html#background/arithmetic).
Numberhood persists by induction, so $N$ is rigid. The background
equivalences for Potential Infinity give $H\to I^*_\sigma$ at every
point. Thus $N$ is a Peano system wherever $H$ holds.

Define

$$
d=\lambda F^{\sigma t}.\bot,\quad L_n=\lambda F^{\sigma t}.\,H\land nF,\quad
D=\lambda x^\nu.\,x=d\lor\exists n\,(Nn\land x=L_n).
$$

The domain $D$ is rigid by the direct image lemma and binary union
with a haecceity. Where $\neg H$, every label equals $d$ by
$\Box\neg H$ and Intensionality. Where $H$ holds, at a possible point
with the Axiom of Infinity every number is realized. Thus $L_n\ne d$,
and if $L_n=L_m$ the numbers could have a common instance and hence
are identical. The same reasoning works for all numbers at each
accessible $H$-point. Moreover, distinct numbers remain distinct under
$H$, since any possible equality under $H$ could be followed by a common
instance at a point satisfying the Axiom of Infinity. Thus the distinct
members of $D$ remain distinct under $H$.

Apply Section 2 to $R=D^+$. At each $H$-point the haecceities of
the nonblank members of $D$ inject into $N$ by their unique indices.
Each family in Section 1 is therefore countable relative to $\sigma$.
Countable Boolean Completeness supplies both joins there, and we add the
haecceity of $d$ by binary disjunction. Thus $R$ represents all local
properties of $N$ uniquely, with membership $X(L_n)$.

## 4. Truth transfer

Every real number structure at $\sigma$ implies the Axiom of Infinity
there, since its number sort admits an injective self-map omitting zero.
Thus if $H$ fails initially no such structure is possible. Otherwise
interpret first-order analysis at the initial point using $N,R$ and the
membership above. Use Frege sum and product, which persist on numbers
in C by [Lemma 3 of the arithmetic proof](c5-implies-necessity-of-arithmetic.html).
Where $H$ holds they are total and functional by Peano arithmetic, so a
false equation remains false under $H$ by persistence of the correct
output and conditional distinctness. Identity and successor are covered
by the same distinctness argument. Section 2 covers membership.

As in Sections 2 and 3 of the
[proof with necessary Rigid Comprehension](necessary-rigid-comprehension-and-rigid-power-imply-necessity-of-second-order-analysis.html),
induct on translated formulas with parameters in their designated domains.
Either sign of a formula persists conditionally on $H$. For a true
universal apply weak inextensibility of its domain to the test
$\lambda x.(H\to\varphi(x))$, with $\varphi$ the translated matrix.
For a false universal the counterexample persists in its domain with
the same sign under $H$.

At any possible real number structure the condition $H$ holds.
The least relation matching zeros and successors identifies its number
sort with $N$. Matching reals by corresponding members gives a bijection
by fullness and uniqueness on both sides. Thus the single verdict at the
initial point transfers to all such structures. This gives Necessity of Analysis.

## 5. Second-order analysis

With necessary Boolean Completeness apply Section 2 again, now to $R$
with $d^+$ the empty real. Both joins exist at every $H$-point, so $R^+$
represents every property of the nonempty reals uniquely.

For each fixed finite product of the two sorts use an injective code
in the nonempty reals. Replace a number by its singleton real, interleave
bits in the finitely many coordinates using sum and product, and insert
a leading one. For the empty tuple use the real $\{0\}$. These codes are
definable with the first-order sorts. At every $H$-point each relation
on the tuples is represented by the set of its codes via a member of
$R^+$. Conversely each such member defines a relation by testing codes
for membership. The distinguished empty real affects no code.

Agreement on the tuples suffices for analytical relation variables,
which occur by application. Quantifying over $R^+$ therefore represents
the second-order quantifiers. The induction in Section 4 extends to
this rigid domain. At the point of comparison relations transfer in
both directions along the two bijections by abstraction on tuples.
This gives Necessity of Second-Order Analysis.
