# Irrecoverability and the loss of a truth

Write
$$
G(p)=\forall q\,[q\to\Box(\neg p\to\Box(p\to\Diamond q))],
\qquad J(p)=p\land G(p),\qquad L(p)=p\land\Box\neg J(p).
$$
Thus $L(p)$ says that $p$ is true but can never hold with the required recovery property.
[[irrecoverability|Irrecoverability]] excludes $L(p)$ for each current $p$.

## Which truths can be lost?

**Lemma.** Irrecoverability is equivalent in C to
$$
\forall p,q\, [q\to\Box(L(p)\to\Diamond q)]. \tag{1}
$$
In other words, if an original proposition holds somewhere although it can
never again hold with the recovery property, every original truth is still
possible there.

Suppose Irrecoverability holds. Take $q$ true and suppose
$v=L(p)\land\Box\neg q$ is possible. Apply Irrecoverability to the truth
$$
R=(q\land\Diamond v)\lor v .
$$
Wherever $v$ holds, $R$ is necessarily equivalent to $p$, since both
$\Box\neg q$ and $\Box\neg J(p)$ persist. There $G(p)$ fails, so $G(R)$ fails.
Wherever the first disjunct holds, go to $v$. Failure of $G(p)$ there lets us
lose $p$ and then regain it. This loses and regains $R$ too, with the truth
$q$ of the starting point now impossible. Again $G(R)$ fails. Thus $\Diamond J(R)$
is impossible, a contradiction.

Conversely, at an actual $L(p)$, failure of $G(p)$ gives a truth $q$
which is impossible after some loss and recovery of $p$. At that recovery
$L(p)$ still holds by 4, contradicting (1).

## Scalar Barcan gives necessary Irrecoverability

A possible failure would give
$$
\Diamond\exists p,q\, [L(p)\land q\land
                    \Diamond(\neg p\land\Diamond(p\land\Box\neg q))].
$$
Apply [[barcan-t|BF at type t]] in dual form twice, both times at the
original point. We obtain current $p,q$ for which this matrix is possible.
Now $\Diamond q$ is true here. At the indicated recovery of $p$,
$L(p)$ holds and even $\Diamond q$ is impossible by 4, contrary to
(1) with the truth $\Diamond q$. No Barcan instance at a later point is needed.

## An intermediate conclusion for the ND operator

Keep the distinction between
$$
\Theta=\forall p\,\Box\neg L(p)
\qquad\text{and}\qquad
\Box\forall p\,\neg L(p).
$$
Only the latter tests new propositions as well. For
$N=\Box_{\ne}$ and $D=\Diamond_{\ne}$, we claim
$$
\Theta\ \Longrightarrow\ \forall a\,\Box(a\to N D a). \tag{2}
$$
Fix a current $a$ and set $h=a\land\neg N D a$, $u=\neg D a\land\Diamond h$.
Wherever $h$ holds, $u$ is possible, since $\neg N D a$ applies to the
local truth $h$. At any $u$, take a local truth $q$ witnessing $N\neg a$,
so $\Box(a\to\Box\neg q)$. Go to $h$. This loses $u$ by $a\to D a$
and makes $q$ permanently impossible. Now return to $u$. Thus $G(u)$
fails wherever $u$ holds, so each occurrence of $u$ satisfies $L(u)$.
Since $u$ was formed from the original $a$, $\Theta$ excludes even
$\Diamond u$ and hence excludes $\Diamond h$. This proves (2).

The unboxed law $\forall a\,(a\to N D a)$ is equivalent to
[[two-hat-implies-nd-necessity|the two-hat comparison]].
A true $a$ witnesses two-hat necessity of $D a$. Conversely, if $a$ is
true and $\Box(D a\to b)$, then $N D a$ yields $N b$ by monotonicity.

Under [[necessary-irrecoverability|necessary Irrecoverability]], $\Theta$
holds everywhere by 4 and instantiation. Thus the B law for $N$ holds
necessarily by (2). Since $N$ already satisfies the N and K laws
necessarily, it is an S5 operator in the definition of $\Box_5$. Hence
$\Box_5 b\to N b$ necessarily for every $b$.

The other applications obtain $\Theta$ by
[[witnessing-excludes-the-second-hat-gap|witnessing]] or
[[irrecoverability-excludes-recurrent-splitting|a true strong atom]].
Only [[irrecoverability-propagates-by-delayed-recurrence|the stronger witnessing argument]]
there needs to pull a possible new counterexample back to the source.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.
Common proof using (1) and (2) by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi,
25 December 2026.
