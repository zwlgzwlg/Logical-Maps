# □Actuality from Atomicity (type t), □Boolean Completeness and Intensional Choice

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026. Presentation by Claude Opus 5.6
(Anthropic), prompted by Cian Dorr, 31 December 2026.

**Theorem.** In C, Atomicity at $t$, □Boolean Completeness and Intensional Choice at $t$ imply
□[Actuality](../index.html#principle/actuality).

Boolean Completeness is used at the type $(tt)t$ as things are, and necessarily at the type $(tt)tt$.
Atomicity and Intensional Choice are not assumed to be necessary.

**Strategy.** Suppose Actuality could fail. By Atomicity some atom $a$ entails that it fails. Consider
the properties of propositions that necessarily, if $a$, hold of exactly one proposition, a true one.
There are enough of them, given $a$, to cover all the truths, but such a property may pick out different
truths in different possible circumstances. We form one join to collect the properties, and then, given
$a$, a second join to record which truth each of them picks out. The second join yields a truth that
entails every truth, contrary to the choice of $a$.

## Selectors

Fix the atom $a$. Call $X^{tt}$ a *selector* if
$$
\operatorname{Sel}(X):=\Box\bigl(\forall y\, .\,Xy\to a\land y\bigr)\land
\Box\bigl(a\to\exists!y\, .\,Xy\bigr).
$$
So a selector is necessarily empty if $a$ is false, and necessarily holds of exactly one proposition, a true
one, if $a$ is true. By 4, a selector is necessarily a selector.

(1) If $X$ and $Y$ are distinct selectors, then $\Box(a\to X\ne Y)$. Otherwise $\Diamond(a\land X=Y)$, so
$a\le(X=Y)$, as $a$ is an atom. Since $X$ and $Y$ are both necessarily empty if $a$ is false,
$\Box(X\equiv Y)$, and $X=Y$ by
[Intensionality](../index.html#background/necessity/intensionality-r).

## The first join

By Boolean Completeness at $(tt)t$, let $D$ be the least upper bound of the haecceities $H_X$ of the
selectors $X$.

(2) $D$ is persistent. If $X$ is a selector then $H_X\le D$, so $\Box DX$, so $\Box\Box DX$, so
$H_X\le\lambda Y\, .\,\Box DY$. So $\lambda Y\, .\,\Box DY$ is an upper bound of the haecceities, and
$D$ entails it.

(3) $D\le\operatorname{Sel}$, since $\operatorname{Sel}$ is an upper bound of the haecceities by 4.

(4) $\Box\forall X\,Y\, .\,DX\land DY\to\Lambda XY$, where
$$
\Lambda XY:=(X=Y)\lor\Box(a\to X\ne Y).
$$
Let $X$ be a selector. For every selector $Y$, $\Lambda XY$ by (1), and this is necessary, by the
necessity of identity and 4. So $\lambda Y\, .\,\Lambda XY$ is an upper bound of the haecceities, and
$\Box\forall Y\, .\,DY\to\Lambda XY$. As this holds for every selector $X$, the property
$\lambda X\, .\,\forall Y\, .\,DY\to\Lambda XY$ is an upper bound of the haecceities too, and $D$
entails it.

(5) $\Box(a\to\forall y\, .\,y\to\exists X\, .\,DX\land Xy)$. Put
$\operatorname{Miss}(y):=y\land\neg\exists X\, .\,DX\land Xy$. If (5) fails, then
$a\le\exists y\, .\,\operatorname{Miss}(y)$, as $a$ is an atom. So
$\lambda y\, .\,a\to\operatorname{Miss}(y)$ is necessarily instantiated, and Intensional Choice at $t$
gives a $G$ that entails it and is necessarily uniquely instantiated. Then
$X:=\lambda y\, .\,a\land Gy$ is a selector, so $\Box DX$. But necessarily, if $a$, the one instance $y$ of
$X$ has $\operatorname{Miss}(y)$, although $DX$ and $Xy$. So $a$ is impossible, which it is not.

## The second join

We now derive Actuality from $a$, using only what has been shown to be necessary. So suppose $a$. By
□Boolean Completeness at $(tt)tt$, let $E$ be the least upper bound of the relations
$$
\lambda Z\,z\, .\,Z=Y\land z=q,\qquad\text{where }DY\text{ and }Yq.
$$

(6) If $DX$ and $Xy$, then $\Box\forall z\, .\,a\land(EX)z\to z=y$. It is enough that
$$
\lambda Z\,z\, .\,a\land Z=X\to z=y
$$
is an upper bound of the relations that were joined. Let $DY$ and $Yq$. If $Y=X$, then $q=y$, since
$X$ is a selector by (3) and $a$ is true; and $q=y$ is then necessary. If $Y\ne X$, then
$\Box(a\to Y\ne X)$ by (4). In either case $\lambda Z\,z\, .\,Z=Y\land z=q$ entails the displayed relation.

Put
$$
w:=a\land\forall X\,y\, .\,DX\land(EX)y\to y .
$$

*$w$ is true.* Let $DX$ and $(EX)y$. By (3), $X$ holds of some truth $q$, and by (6), $y=q$.

*$w$ entails every truth.* Let $y$ be true. By (5) there is an $X$ with $DX$ and $Xy$. Then $\Box DX$ by
(2), and $\Box(EX)y$, since $E$ is an upper bound of the relations joined. So $\Box(w\to y)$.

So Actuality holds. The derivation shows that $a$ entails Actuality. But $a$ is possible and was chosen to
entail its negation. This is a contradiction, so Actuality is necessary. $\square$
