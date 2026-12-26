# Vicinity and Finite Rigidity imply Finite Inextensibility

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026. The common argument below also uses
the localization proof of GPT-6.3 Astra (OpenAI) in separate sessions, prompted by Daniel Kodsi,
25 December 2026.

## A common condition deciding equality

Fix an inextensible relation $X$ of type $\tau=\bar\sigma t$. Write $x,y$
for tuples of its argument types. Suppose a proposition $s$ decides equality
for each pair of **current** instances $x,y$ of $X$, that is,
$$
 Z_x(y):=\bigl(s\le(y=x)\bigr)\lor\bigl(s\le(y\ne x)\bigr)
$$
holds for each such pair. Finite Rigidity at $\tau t$ alone gives
$$
 s\le\operatorname{Finite}(X).
$$
Vicinity and [[dot-three-and-finite-rigidity-imply-finite-inextensibility|.3]] supply a true $s$,
the latter with one further use of Finite Rigidity. For
[[atomic-localization-of-inextensible-relations|Atomicity at t]] we need this conclusion
even when $s$ is false at the starting point.

Let $o$ be the empty relation of type $\tau$. Define
$$
 L_x=\lambda y.\,s\land Xx\land y=x,\qquad
 R=\lambda z^\tau.\,z=o\lor\exists x\,(Xx\land z=L_x).
$$
Wherever $s$ holds, the labels $L_x$ distinguish the local instances of $X$.
We show that the property $R$ of labels, including the empty label, is rigid.

**Inextensibility.** At any accessible point, take a test $T$ necessary of
every current member of $R$. Then $\Box T(o)$ and $\Box T(L_x)$ for every
current $X$-instance $x$ there. Weak inextensibility of $X$ at that point
applied to $\lambda x.T(L_x)$ gives $\Box\forall x\,(Xx\to T(L_x))$.
Thus $R\le T$. This works at every point because $X$ is inextensible.

**Persistence.** The empty label remains a member. Fix an original instance $x$
of $X$. Each disjunct of $Z_x(y)$ persists by 4. Weak inextensibility of $X$
at the starting point therefore gives
$$
 \Box\forall y\,(Xy\to Z_x(y)).
$$
Now consider any accessible point. If $s\land Xx$ is impossible there,
Intensionality gives $L_x=o$. Otherwise there is a local instance $y$ of
$X$ with $\Diamond(s\land y=x)$. Indeed, if there were none, the test
$\lambda y.\neg(s\land y=x)$ and weak inextensibility of $X$ there would
give $\Box\forall y\,(Xy\to\neg(s\land y=x))$, contradicting
$\Diamond(s\land Xx)$. For such a $y$ the transported $Z_x(y)$ gives
$s\le(y=x)$. Hence $L_x=L_y$ by Intensionality, so $R(L_x)$ holds.

This gives weak persistence of $R$ at the starting point. By 4, the
test $\lambda z.\Box Rz$ necessarily accepts each current member of $R$.
Weak inextensibility therefore gives [[weakly-rigid-persistent|full persistence]].
Thus $R$ is rigid.

**Finiteness on $s$.** Finite Rigidity makes $R$ finite here. In fact
$\Box\operatorname{Finite}(R)$ by [[internally-finite-rigid-power|preservation of finiteness for weakly rigid predicates]].
For the short argument, every finite predicate $B$ has a necessarily finite
predicate $D$ necessarily accepting each current member of $B$. Induct on
the internal count of $B$, starting with the empty predicate and adjoining
each new member $b$ by $\lambda z.(Dz\lor z=b)$. This adds at most one
member at every point. For $B=R$, weak inextensibility gives $R\le D$,
so $R$ is finite everywhere by [[finite-subrelations-and-minimal-instances|finiteness of subrelations]].

Wherever $s$ holds, the graph $Xx\land z=L_x$ now injects $X$ into $R$.
Indeed $L_x$ holds of $x$ there, so $L_x=L_y$ gives $x=y$ for local instances.
An injection into a finite field makes the source finite even across types.
Induct on the target count, removing at most one preimage at each step.
This proves $s\le\operatorname{Finite}(X)$. The empty tuple case also follows
immediately since [[finite-relations|every proposition is finite]].

## Application to Vicinity

Let $s$ witness Vicinity, so $s$ holds and $s\le\Diamond q$ for every
current truth $q$. Identity persists. If $y\ne x$ then
$s\le\Diamond(y\ne x)\le(y\ne x)$ by Vicinity and Necessity of Identity.
Thus $s$ decides every required equality. Since $s$ is true, $X$ is finite.
