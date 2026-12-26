# Vicinity and Finite Rigidity imply Finite Inextensibility

OpenAI Codex, prompted by Daniel Kodsi, 24 December 2026.

## A common condition deciding equality

Fix an inextensible relation $X$. Suppose a single true proposition
$s$ decides equality of every pair of current instances of $X$.
Thus for each such pair $x,y$,
$$
 Z_x(y)=\bigl(s\le(y=x)\bigr)\lor\bigl(s\le(y\ne x)\bigr)
$$
holds. We show that Finite Rigidity implies that $X$ is finite.
Write $x,y$ for tuples
of its argument types, $z$ for a relation of its type and $o$ for the
empty relation of that type. Define

$$
 L_x=\lambda y.\,s\land Xx\land y=x,\qquad
 R=\lambda z.\,z=o\lor\exists x\,(Xx\land z=L_x).
$$

The labels $L_x$ distinguish the current instances of $X$ since $s$ holds.

**Inextensibility.** At any accessible point, take a test $T$ necessary of
every current member of $R$. Then $\Box T(o)$ and $\Box T(L_x)$ for every
current $X$-instance $x$ there. Weak inextensibility of $X$ at that point
applied to $\lambda x.T(L_x)$ gives $\Box\forall x\,(Xx\to T(L_x))$.
Thus $R\le T$.

**Weak persistence.** The empty relation remains a member. Fix a current
instance $x$ of $X$. For each current instance $y$, $Z_x(y)$ holds by hypothesis.
Both disjuncts persist by 4, so
weak inextensibility of $X$ in $y$ gives
$\Box\forall y\,(Xy\to Z_x(y))$.

Consider any accessible point. If $s\land Xx$ is impossible there,
Intensionality gives $L_x=o$. Otherwise there is a local instance $y$ of
$X$ with $\Diamond(s\land y=x)$. Indeed, if there were none, the test
$\lambda y.\neg(s\land y=x)$ and weak inextensibility of $X$ there would
contradict $\Diamond(s\land Xx)$. For such a $y$ the transported $Z_x(y)$
gives $s\le(y=x)$. Hence $L_x=L_y$ by Intensionality, so $R(L_x)$ holds.
This proves weak persistence.

**Finiteness.** Weak persistence and weak inextensibility of $R$ give
persistence, so $R$ is rigid. By Finite Rigidity it is finite. The current
injection into $R$ then gives finiteness of $X$ by the finite subrelation
and bijection lemmas.

## Application to Vicinity

Let $s$ witness Vicinity, so $s$ holds and $s\le\Diamond q$ for every
current truth $q$. Identity persists. If $y\ne x$ then
$s\le\Diamond(y\ne x)\le(y\ne x)$ by Vicinity and Necessity of Identity.
Thus this $s$ decides every equality required in the argument above.
