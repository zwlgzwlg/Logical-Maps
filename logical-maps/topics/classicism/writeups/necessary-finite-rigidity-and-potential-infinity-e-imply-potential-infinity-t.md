# Splitting on returns

Under necessary Finite Rigidity, Potential Infinity at any fixed type
$\sigma$ implies Potential Infinity at $t$. The map takes $\sigma=e$.

## A last attainable count

Put $E=\operatorname{PotInf}_\sigma$. We have
$\Box(\Diamond E\to E)$ by [[potential-infinity-forms]]. Suppose $E$
is true but Potential Infinity at $t$ fails. For $n\in N_t$ write
$M(n)=\exists X^{tt}\,nX$. Some such $n$ satisfies $\Box\neg M(n)$.
Induct internally on $n$ to prove
$$
\Box\neg(E\land M(n))\ \to\
\Diamond\exists r\in N_t\,(E\land M(r)\land\Box\neg(E\land M(Sr))).
$$
At zero the antecedent is false. In the successor step, if $E\land M(n)$
is possible, go there and take $r=n$, using persistence of numberhood and
4. Otherwise apply the induction hypothesis. This gives the displayed
possibility without comparing counts at different points.

Work at the resulting point with $E$ and $r$. Any property counted by $r$
contains every proposition, since adjoining a missing one would realize
$Sr$ by [[finite-cardinality-arithmetic]]. Hence the propositions form
a finite field. The truths have a true meet $a$, obtained by starting
with top and meeting in one truth at a time by finite induction. Thus
$a$ is a true atom and witnesses Actuality.

## What remains full on a return

There is a rigid property $A$ of all the current propositions satisfying
$\Box(\Diamond a\to rA)$. To see this, strengthen the
[[internally-finite-rigid-power|finite representative argument]].
Induct on a count $n$, uniformly in $X$ counted by $n$, to give $X$
a rigid representative with the same current extension and count $n$
wherever $\Diamond a$. At zero use bottom. At a successor remove a
member $x$ and take a rigid representative $D$ of the remainder by
induction. Since $\neg Dx$ is true, $a\le\neg Dx$. Persistence of $D$
gives $\Box(\Diamond a\to\neg Dx)$. Thus adjoining the haecceity of
$x$ increases the count throughout the required region, and the union
is rigid.

Wherever $\Diamond a$, we have $E$ since $a\le E$ and
$\Box(\Diamond E\to E)$. Thus $A$ remains full there. Any missing
proposition would again give an instance of $Sr$.

Every atom $v\le\Diamond a$ is therefore a self-atom. For each current
proposition $z$ the disjunction $v\le z\lor v\le\neg z$ holds and
persists. By weak inextensibility of $A$ it holds necessarily for every
member of $A$. Wherever $v$ holds this covers every proposition, so
$v$ is an atom there.

## The consequence for individuals and other types

This is all the self-atomicity needed in
[[self-atomicity-t-implies-two-hat-implies-nd|the two-hat comparison]].
Indeed, if $\Diamond_{\ne}p$, use $a$ as the truth in its definition.
By [[finite-subrelations-and-minimal-instances|finite minimization]]
choose an atom $v\le p\land\Diamond a$. Then $a\le\Diamond v$, so
$v\le\Diamond(a\land\Diamond v)$. Wherever $v$ holds it entails each
truth $q$ there, giving $\Diamond(a\land\Diamond q)$.
Thus $v\le\Diamond_{\ne}a$. Since $a$ entails each present truth, the
comparison gives two-hat possibility of $p$.

By [[actuality-implies-five-implies-two-hat|Actuality]], every
5-necessity is two-hat necessary and hence
[[two-hat-implies-nd-and-five-implies-two-hat-imply-five-implies-nd|ND-necessary]].
With Actuality this gives
[[actuality-and-five-implies-nd-necessity-imply-inextensible-comprehension|Inextensible Comprehension]].
Finite Rigidity holds here by hypothesis, so
[[inextensible-comprehension-and-finite-rigidity-imply-finitude|Finitude]]
holds, in particular for the number type $(\sigma t)t$.
But $E$ gives an injective successor on the subfield $N_\sigma$ missing
zero, contrary to [[finite-subrelations-and-minimal-instances|Dedekind finiteness]].
Only the finitely many Finite Rigidity instances used for this type are
needed under the box.

GPT-6.3 Astra (OpenAI) in New R-to-T, prompted by Daniel Kodsi, 25 December 2026.
