# Transferring Atomicity by a join of singletons

Assume [[modal-b|B]] and [[rigid-comprehension-r|Rigid Comprehension]]
at the point of evaluation, with
[[necessary-boolean-completeness-r|Boolean Completeness necessarily]].
We shall find an atom below any non-bottom $W$ of any relational type $\rho$.
Only one field chosen at the outset must remain weakly inextensible at a later
point. There we need just one join at type $\rho t$.

## A classifier of current truth

Take a rigid $k^{tt}$ currently coextensive with $\lambda p^t.p$. For each
current proposition $p$,
$$
(p\to\Box kp)\land(\neg p\to\Box\neg kp).
\tag{1}
$$
The positive half follows by persistence. For the negative half, every
current $k$-member is distinct from $p$ and stays distinct by
[[modal-b-implies-distinctness-necessary-r|Prior's argument from B]].
Weak inextensibility of $k$, applied to $\lambda q.q\ne p$, gives
$\Box\neg kp$.

## Two rigid fields

Take rigid $F^{\rho t}$ and $P^{(\rho t)t}$ currently full on the relations
$X^\rho$ and their properties $H^{\rho t}$, respectively. At every accessible
point we have
$$
\begin{aligned}
&\forall X,Y\in F\quad (X\ne Y\to\Box(X\ne Y)),\\
&\forall H\in P\,\forall X\in F\quad
  ((k(HX)\to\Box k(HX))\land(\neg k(HX)\to\Box\neg k(HX))).
\end{aligned}
\tag{2}
$$
For each original pair the indicated matrix holds necessarily. In the first
line use ND or NI according as the pair is distinct or equal, and in the
second use (1) on $HX$. In each case use 4. To cover new members too, use
weak inextensibility twice. Given $\forall x\in A\,\forall y\in B\,\Box\varphi(x,y)$,
first obtain $\Box\forall y\in B\,\varphi(x,y)$ for each current $x\in A$,
then use the tester $\lambda x.\forall y\in B\,\varphi(x,y)$ on $A$.
Here $A,B$ are the respective rigid fields.

## Describing one instance

Suppose $W$ has no atom below it. For every current $H$ form
$$
Q_H=\lambda\bar z.\,W[\bar z]\land
  \forall X\in F\, .\, (k(HX)\leftrightarrow X[\bar z]).
$$
For every current $X$, membership in $F$ persists and (1) settles $k(HX)$.
Consequently $Q_H\le X$ or $Q_H\le\neg X$. A non-bottom $Q_H$ would therefore
be an [[atoms|atom]] below $W$. Thus $Q_H=\bot$ for each current $H$. NI
and weak inextensibility of $P$ give
$$
\Box\forall H\in P\, .\, Q_H=\bot .
\tag{3}
$$

Pass to an instance $W[\bar z]$, where the tuple can be new. Record how
each local $X\in F$ answers the question $X[\bar z]$. For this take $D$
to be the join of the singleton predicates of those that answer yes.
Precisely, the family whose join we take is
$$
 \lambda L^{\rho t}.\,\exists Y^\rho\,\bigl(FY\land Y[\bar z]\land
                    L=(\lambda V^\rho.\,V=Y)\bigr).
$$
This family is available by abstraction. Boolean Completeness gives its
join by duality.

Apply the [singleton join calculation](necessary-boolean-completeness-and-rigid-power-imply-necessity-of-second-order-analysis.html#recording-a-selection)
with the guard constantly true. For $X\in F$ satisfying $X[\bar z]$, its
singleton lies below $D$, giving $\Box DX$. For $X\in F$ failing
$X[\bar z]$, every generating $Y$ stays distinct from $X$ by (2), so the
exclusion gives $\Box\neg DX$. Only answers on $F$ matter. No later
point needs to compute the same join.

By (3) each local $H\in P$ has some $X\in F$ for which $k(HX)$ disagrees with
$DX$. The disagreement persists by (2) and the preceding paragraph. Put
$$
u=(\forall H\, .\, PH)\land\forall p\, .\, (kp\leftrightarrow p).
$$
This was true originally, so B makes it possible here. For each current
$H\in P$ we have $\Box(u\to H\ne D)$, since at $u$ equality would contradict
the retained disagreement. The transported $P$ is
[[rigid-necessary|still rigid]], so weak inextensibility gives
$\Box\forall H\in P\, .\, (u\to H\ne D)$. This excludes $u$, where $P$ would
have to contain $D$ itself.

The contradiction proves Atomicity, including $\rho=t$ with the empty tuple.

## Scope of the assumptions

The proof uses weak rigidity of $k$ and $F$ at the original point and
Boolean Completeness at $\rho t$ at the point of instantiation. Even for
propositional Atomicity the latter join is at $tt$. Only $P$ must also be weakly inextensible after
transport, for the last application to $u\to H\ne D$. Thus the
[[pinned-return-root|pinned return]], where necessary Rigid Comprehension fails,
still falls under the theorem.

Each of the three stated premises matters. The
[[cantor-loops-with-a-full-terminal-action|Cantor loops]] omit B.
The [[counted-random-graph-returns-construction-auxiliary|random graph with a marker]] omits
local Rigid Comprehension. The
[[asymmetric-support-retraction|retraction with asymmetric support]] omits
necessary Boolean Completeness. Each satisfies the other two and fails
Atomicity.
