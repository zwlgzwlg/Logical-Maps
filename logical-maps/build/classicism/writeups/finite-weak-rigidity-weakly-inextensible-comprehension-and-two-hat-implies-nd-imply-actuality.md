# Finite Weak Rigidity, Weakly Inextensible Comprehension and Two-hat necessities are ND-necessary imply Actuality

**Theorem.** Suppose that every two-hat necessity is ND-necessary, and that some weakly inextensible $X^{tt}$ holds of every
proposition. Then some truth $a$ is such that the property of entailing $a$, $\lambda p^t\, .\,p\le a$, is weakly rigid.
With Finite Weak Rigidity, Actuality follows.

Weakly Inextensible Comprehension gives such an $X$, being applied to $\lambda p^t\, .\,\top$.

**The truth $a$.** Let $q:=\forall p^t\, .\,Xp$, which is true. By the definition of the
[hat of an operator](../index.html#background/varieties), $\Diamond_{\ne}q$ is two-hat necessary, since $q$ is true and
$\Box(\Diamond_{\ne}q\to\Diamond_{\ne}q)$. So it is ND-necessary: some truth $a$ has
$$
\Box(\Diamond a\to\Diamond_{\ne}q).
\tag{1}
$$

**The property $F:=\lambda p\, .\,p\le a$ is weakly rigid.** An entailment is necessary if true, so $F$ is persistent. For weak
inextensibility, let $Z^{tt}$ be such that $\Box Zp$ for every $p$ with $Fp$. We must show that $F\le Z$. Every $p$ has
$a\land p\le a$, so $\Box Z(a\land p)$, and $\Box\Box Z(a\land p)$ by 4. By the weak inextensibility of $X$, applied to
$\lambda p\, .\,\Box Z(a\land p)$,
$$
\Box\forall p\, .\,Xp\to\Box Z(a\land p).
\tag{2}
$$
We now argue that necessarily, if $p\le a$, then $Zp$. Let $p\le a$.

* Suppose $\neg\Diamond a$. Then $p=\bot$. Since $\bot\le a$, the assumption on $Z$ gives $\Box Z\bot$, so $Zp$.
* Suppose $\Diamond a$. By (1), $\Diamond_{\ne}q$. That is, every truth $r$ has $\Diamond(\Diamond r\land q)$. Suppose that
  $\neg Zp$. Then $\Diamond(\Diamond\neg Zp\land q)$. But necessarily, if $q$, then $Xp$, so $\Box Z(a\land p)$ by (2). As
  $p\le a$, necessarily $a\land p=p$, so $\Box Zp$. This contradicts $\Diamond\neg Zp$.

**Actuality.** By Finite Weak Rigidity, at type $tt$, $F$ is finite. So the property $\lambda p\, .\,Fp\land p$ is finite, and it
holds only of truths. By the lemma on
[finitely many truths](../index.html#background/atoms/finitely-many-truths), some truth $b$ entails each of its instances.
If $p$ is any truth, then $a\land p$ is one of them, so $b\le a\land p\le p$. So $b$ entails every truth. $\square$

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 31 December 2026. Restated in the object language by Claude Opus 5.6
(Anthropic), prompted by Cian Dorr, 31 December 2026.
