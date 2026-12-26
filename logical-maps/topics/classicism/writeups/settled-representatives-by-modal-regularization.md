# Self-atoms under B and necessary .2

GPT-6.3 Astra (OpenAI) in separate sessions, prompted by Daniel Kodsi, 25 December 2026.

**Claim.** B and necessary .2 make every self-atom strong.

Assume [[modal-b|B]] and [[necessary-modal-dot-two|necessary .2]]. Let $X$ be a
self-atom of any relational type, and let $I(X)=\exists\bar x\, .\,X[\bar x]$.
We have $\Diamond I(X)$, hence $\Box\Diamond I(X)$ by 5, which follows at the
original point from [[modal-b-implies-distinctness-necessary-r|B via ND]] and
[[distinctness-necessary-t-implies-modal-five|its type-$t$ instance]].

Consider any accessible point and any $Y$ of the same type there. Suppose that
both $X\land Y$ and $X\land\neg Y$ are possibly instantiated. Where the first
is instantiated, $X$ is an atom and therefore $X\le Y$. Where the second is
instantiated, $X\le\neg Y$. Both entailments are persistent. In particular, for
$p=(X\le Y)$, we have $\Diamond\Box p$ at the point under consideration.

By .2 there we have $\Box\Diamond p$. Starting where $X\le\neg Y$, we can thus
reach a point with both entailments, where $X$ is bottom. This contradicts
$\Box\Diamond I(X)$ from the original point. So $X$ necessarily decides every
$Y$, as required for a strong atom. Only .2 was assumed under a box.

## Consequences for Gallin Extensional Comprehension

With Actuality a true atom exists and is a self-atom. Hence under B and Actuality,
necessary .2 gives [[actuality-and-self-atoms-are-strong-atoms-t-imply-strong-actuality|Strong Actuality]],
and [[strong-actuality-and-b-imply-necessary-dot-two|the converse holds]].
Plenitude gives [[plenitude-r-implies-actuality|Actuality]] and
[[plenitude-r-implies-distinctness-necessary-r|ND]], hence B by 5. Thus Plenitude
and necessary .2 suffice for [[nd-and-strong-actuality-imply-gallin-comprehension|Gallin Extensional Comprehension]].

The following direct argument also describes how to produce the settled representative.

## Settled representatives by modal regularization

Assume Plenitude and necessary .2. For a current relation $X$, code tuples by $c(\bar x)=\lambda R.R\bar x$. These relational codes are injective by testing coordinate equalities. Let $A(z)$ say that $z$ codes a tuple satisfying $X$.

Apply Plenitude to the functional relation assigning $\top$ when $A(z)$ and $\bot$ otherwise. Its representing operation $F$ has those literal outputs. Consequently $P(\bar x)=F(c(\bar x))$ is settled with the required truth value on every current tuple.

Put $Y=\lambda\bar x.\Box\Diamond P(\bar x)$. It is currently coextensive with $X$, since regularization preserves settled truth values. Positive persistence follows from 4. For negative persistence, at every accessible point,

$$\Diamond\Box\neg p\ \longrightarrow\ \Diamond\Box\Box\neg p\ \longrightarrow\ \Box\Diamond\Box\neg p,$$

by 4 and .2. This is $\neg\Box\Diamond p\to\Box\neg\Box\Diamond p$. Necessary .2 makes the argument available for all arguments there, not only transported current ones. Both required boxed conditions follow without necessitating Plenitude. For nullary relations simply choose the appropriate settled truth value.
