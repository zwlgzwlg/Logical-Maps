# Recovering a truth partition on a return

**Theorem.** Necessary Rigid Comprehension and local Atoms are self-atoms
at t imply Strong Actuality and that two-hat necessities are ND-necessary.
Thus 5-necessities are ND-necessary. With both premises boxed, all three
conclusions hold necessarily.

We use weak inextensibility by testing. A test necessary of every current
member holds for every member at every later point. The product of rigid
fields A and B admits this reasoning. Given a test $T(x,y)$ necessary of
every current pair, apply weak inextensibility of B at each current x,
then that of A to $\lambda x.\forall y(By\to T(x,y))$. Binary unions
of rigid fields are rigid by testing the two parts. Coextensive rigid
fields are identical by mutual testing and persistence.

## Original records

Take a true atom u by Rigid Comprehension implies Actuality. By hypothesis
it is a self-atom. Take $F^{tt}$ rigid with all propositions as its current
members. At every occurrence of u one has $\forall x\,Fx$, by atomicity
of u at the start. All original pairs of propositions necessarily pass
the test
$$
 x=y\quad\lor\quad\Box(u\to x\ne y).
$$
For equals use Necessity of Identity and for unequals use atomicity of u
and 4. Testing $F\times F$ proves that **distinct members of F at any
later point remain distinct at every further occurrence of u**.

A record is a pair of rigid properties $C,D$ of propositions whose
current extensions partition all the propositions. Take a rigid binary
relation $G^{(tt)(tt)t}$ whose current members are precisely the records.
At every occurrence of u all records there belong to G, by atomicity
of u. For each original record $C\lor D=F$ by rigid coextension, and
$\Box(u\to\neg\exists x(Cx\land Dx))$ by atomicity of u. These facts
and rigidity are necessary, so by weak inextensibility of G they hold of
each later G-pair. In particular wherever $\Diamond u$ holds each local
G-pair partitions F, since an overlap would persist to u.

## Matching

At any later point with $\Diamond u$, take rigid properties $C_+,C_-$
whose current extensions are the true and false parts of F, using Rigid
Comprehension there. Their union equals F. Every pair from their current
extensions consists of distinct members of F, so necessarily passes
$u\to x\ne y$ by the separation just proved. Testing $C_+\times C_-$
shows that the two fields are disjoint at every further occurrence of u.
Hence there they partition all propositions and constitute a member of G.

Some G-pair must already match this partition of F here. Otherwise each
current G-pair $C,D$ has a member of F in $C\cap C_-$ or $D\cap C_+$.
This membership persists. By disjointness at u every current G-pair
therefore necessarily satisfies $u\to C\ne C_+$. Weak inextensibility of
G here would exclude $C_+,C_-$ at all further occurrences of u,
contradicting $\Diamond u$.

## A local atom

Back at the start define
$$
 P_{C,D}=\Diamond u\land\forall x(Fx\to(Cx\leftrightarrow x)).
$$
For each original record P decides every original proposition x, since
membership in F and the assigned side persists and the two sides are
disjoint wherever u is possible. Thus if P is possible, it is an atom
at the start and hence a self-atom. Also $u\le\Diamond P$ in that case
since u is a true atom. Therefore every original record necessarily
passes the following test, using 4 on the boxed conjunct:
$$
 P_{C,D}\to
  \bigl(\operatorname{Atom}(P_{C,D})\land\Box(u\to\Diamond P_{C,D})\bigr).
$$
Weak inextensibility of G transfers this test to every later G-pair.
By matching, at every visit where u is possible there is a true atom P
satisfying
$$
             P\le\Diamond u,\qquad u\le\Diamond P .
$$
The first inclusion follows from the definition. No preimage of the
matching record at the start was assumed.

## Consequences

At such a visit suppose a local q splits u. At an occurrence of
$u\land q$ one has $\Box(u\to q)$ since u is a self-atom. At an
occurrence of $u\land\neg q$ similarly one has $\Box(u\to\neg q)$.
From each there is a further P occurrence. The two boxed conclusions
persist and P entails possibility of u. Thus $\Box(u\to q)$ splits
P, impossible. Hence u decides every scalar there. Where u is impossible
this holds trivially. This proves Strong Actuality.

Every local truth v follows from the true atom P, so $u\le\Diamond v$.
Thus u is ND-possible at the visit, since for each such v there is a
possible occurrence of $u\land\Diamond v$. Given a two-hat necessity p
at the start witnessed by the truth q, one has $u\le q$. At any visit
where u is possible it is ND-possible, so q is ND-possible and p holds.
Hence u witnesses ND-necessity of p. Apply the map's implication from
Actuality to 5-necessities being two-hat necessary. Necessitation and K
give the boxed versions from the boxed premises.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.
