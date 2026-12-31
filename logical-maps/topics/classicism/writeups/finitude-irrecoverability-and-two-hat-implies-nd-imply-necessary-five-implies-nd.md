# Finitude, Irrecoverability and Two-hat necessities are ND-necessary imply □5-necessities are ND-necessary

**Theorem.** Suppose that Finitude and Irrecoverability hold and that every two-hat necessity is ND-necessary. Then
necessarily every 5-necessity is ND-necessary.

Let $S$ be the closed pure sentence saying that every 5-necessity is ND-necessary. Finitude is necessary if true, and it implies
□Actuality. So necessarily there is a [true atom](../index.html#background/atoms/true-atoms). Necessarily, given Actuality,
[every 5-necessity is two-hat necessary](actuality-implies-five-implies-two-hat.html). So $S$ is true, and necessarily, if
$\neg S$, then some two-hat necessity is not ND-necessary.

The proof assumes $\Diamond\neg S$ and derives Potential Infinity at $t$. Numbers are counted at type $t$ throughout.

## 1. Two lemmas on counting propositions

**Lemma 1.** Necessarily, if $\neg S$, $w$ is a true atom, and the number $n$ holds of some property of propositions, then
$$
\Diamond\bigl(\Diamond w\land\exists X^{tt}\, .\,(\operatorname{Suc}n)X\bigr).
$$

*Proof.* This is shown in the write-up on
[Finitude and a pure contingency](finitude-r-and-no-pure-contingency-r-imply-necessary-two-hat-implies-nd-necessity.html).
There $\operatorname{Good}(x)$ is the condition $(w\le x\lor w\le\neg x)\land(x\to w\le\Diamond x)$. By (a) and the counting
lemma of its §1, some $Y^{tt}$ is such that necessarily, if $\Diamond w$, then $nY$ and every instance of $Y$ is good. Since some
two-hat necessity is not ND-necessary, (1) of its §2 says that possibly $\Diamond w$ and some $x$ is not good. In that
case $\operatorname{Suc}n$ holds of $Y$ with $x$ added
([addition](../index.html#background/arithmetic/finite-cardinality-arithmetic)). $\square$

**Lemma 2.** If $S$, $a$ is a true atom, and the number $n$ holds of $\lambda p^t\, .\,\top$, then
$\Box(\Diamond a\to n(\lambda p\, .\,\top))$.

*Proof.* Say that $X^{tt}$ is *5-settled* if every $p$ has $\Box_5Xp$ or $\Box_5\neg Xp$. We show by induction that if a number
$n$ holds of a 5-settled $X$, then $\Box_5(nX)$. We use the fact that $\Box_5$ is an S5 operator, that identities and
distinctnesses are [$\Box_{\ne}$-necessary](../index.html#background/varieties/box-ne-identity-distinctness) and so
5-necessary, and the [Barcan formula for $\Box_5$](../index.html#background/varieties/box5-barcan).

* If $\mathbf 0X$, then $\Box_5\neg Xp$ for every $p$. So $\Box_5\forall p\, .\,\neg Xp$, which is $\Box_5(\mathbf 0X)$.
* If $(\operatorname{Suc}n)X$, let $Xp$ and $n(X-p)$. Then $\Box_5Xp$, and $X-p$ is 5-settled, so $\Box_5(n(X-p))$ by the
  induction hypothesis. Hence $\Box_5((\operatorname{Suc}n)X)$.

Now $\lambda p\, .\,\top$ is 5-settled, so $\Box_5(n(\lambda p\, .\,\top))$. By $S$, this is ND-necessary: some truth $r$ has
$\Box(\Diamond r\to n(\lambda p\, .\,\top))$. As $a\le r$, necessarily, if $\Diamond a$, then $\Diamond r$. $\square$

## 2. The use of Irrecoverability

Suppose $\Diamond\neg S$, and let $H:=S\land\Diamond\neg S$, which is true. By Irrecoverability it is possible that
$$
H\land\forall q^t\, .\,q\to\Box(\neg H\to\Box(H\to\Diamond q)).
\tag{3}
$$
Until the last sentence of the proof, we reason under the supposition of (3), as we may, since Finitude is
necessary. Let $a$ be a true atom, and let $n_0$ be a number that holds of $\lambda p\, .\,\top$. Then
$$
\Box\bigl(\neg H\to\Box(H\to\Diamond a)\bigr),\qquad
\Box\bigl(\Diamond a\to n_0(\lambda p\, .\,\top)\bigr),
\tag{4}
$$
the first by (3) and the second by Lemma 2.

**Necessarily, if $\neg S$, then $\neg\Diamond a$.** Suppose that $\neg S$ and $\Diamond a$, and let $w$ be a true atom. Then
$w\le\Diamond a$. By (4), $n_0$ holds of a property of propositions, so by Lemma 1 it is possible that $\Diamond w$ and that
$\operatorname{Suc}n_0$ holds of some $X^{tt}$. In that case $\Diamond a$, so $n_0(\lambda p\, .\,\top)$ by (4). For some
$x$ with $Xx$, $n_0(X-x)$. So $n_0$ holds of $\lambda p\, .\,\top$ and of a property that omits $x$, which is
[impossible](../index.html#background/arithmetic/finite-cardinality-arithmetic).

**For every number $n$, $\Diamond(\neg S\land\exists X^{tt}\, .\,nX)$.** The proof is by induction. For $\mathbf 0$, we have
$\Diamond\neg S$, and the empty property. For the step, by 4 and the necessity of numberhood, it is enough to show that necessarily, if $\neg S$
and $n$ holds of some property of propositions, then $\Diamond(\neg S\land\exists X\, .\,(\operatorname{Suc}n)X)$. Suppose
the antecedent, and let $w$ be a true atom. Then $w\le\neg S$. By what was just shown, $\neg\Diamond a$, so
$\Box\neg\Diamond a$. And $\neg H$, so $\Box(H\to\Diamond a)$ by (4). Hence $\Box\neg H$. By Lemma 1 it is possible that
$\Diamond w$ and $\exists X\, .\,(\operatorname{Suc}n)X$. In that case $\Diamond\neg S$, because $w\le\neg S$. As $\neg H$, it follows
that $\neg S$.

So Potential Infinity holds at $t$. But this is
[incompatible with Finitude](finitude-and-potential-infinity-t-incompatible.html), which is necessary. So (3) is impossible,
and therefore $\Box S$. $\square$

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 31 December 2026. Restated in the object language by Claude Opus 5.6
(Anthropic), prompted by Cian Dorr, 31 December 2026.
