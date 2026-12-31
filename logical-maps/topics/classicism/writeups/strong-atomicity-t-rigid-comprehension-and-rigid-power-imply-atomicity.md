# Strong Atomicity (type t), Rigid Comprehension and Rigid Power imply Atomicity

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026; presentation by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026.

**Theorem.** In C, Rigid Comprehension and Rigid Power at $(\bar\sigma t)t$ and Strong Atomicity (type $t$) imply
Atomicity at $\bar\sigma t$. All premises are unboxed.

The proof develops that of
[the version with Atomicity (type $t$) and □Rigid Comprehension](atomicity-t-necessary-rigid-comprehension-and-rigid-power-imply-atomicity.html),
but forms no rigid relations by comprehension under $\Diamond$.

## Proof

Let $P^{\bar\sigma t}\ne\bot$. By Strong Atomicity (type $t$) let $w$ be a strong atom with
$w\le\exists\bar x\, .\,P[\bar x]$. Of $w$ we use only two things: it is an atom, and
$$
\Box(w\to\operatorname{Atom}(w)).\tag{1}
$$
Put $w^*:=\lambda\bar x^{\bar\sigma}\, .\,w$. By Rigid Comprehension let $A$ be rigid and coextensive with
$\lambda X^{\bar\sigma t}\, .\,X\le w^*$. Since $X\le w^*$ is necessary if true, the weak inextensibility of $A$ gives
$$
\Box\forall X\, .\,AX\to X\le w^* .\tag{2}
$$
For $Z^{(\bar\sigma t)t}$ put
$$
D_Z:=\lambda\bar x\, .\,w\land P[\bar x]\land\forall X\, .\,AX\to(ZX\leftrightarrow X[\bar x]).
$$

**Step 1. If $D_Z\ne\bot$, then $D_Z$ is an atom below $P$.** Clearly $D_Z\le P$. Let $Y^{\bar\sigma t}$, and put
$X:=\lambda\bar x\, .\,w\land Y[\bar x]$. Then $X\le w^*$, so $AX$, and so $\Box AX$. As $w$ is an atom, $w\le ZX$
or $w\le\neg ZX$. Necessarily, if $D_Z[\bar x]$ then $w$ is true and $ZX\leftrightarrow X[\bar x]$, and so
$ZX\leftrightarrow Y[\bar x]$. So $D_Z\le Y$ in the first case, and $D_Z\le\neg Y$ in the second. A relation other
than $\bot$ that entails each relation of its type or its negation is an atom.

It remains to show that $D_Z\ne\bot$ for some $Z$. Put
$B:=\lambda Z\, .\,\operatorname{Rigid}(Z)\land Z\le A$, which is rigid by Rigid Power.

**Step 2. It is enough that $\Diamond\exists Z\, .\,BZ\land\exists\bar x\, .\,D_Z[\bar x]$.** For if
$D_Z=\bot$ for every $Z$, then $\forall Z\, .\,BZ\to\Box\neg\exists\bar x\, .\,D_Z[\bar x]$, and by the weak
inextensibility of $B$, $\Box\forall Z\, .\,BZ\to\neg\exists\bar x\, .\,D_Z[\bar x]$,
contrary to the hypothesis.

**Step 3. Under the supposition that $w$ is true, there is such a $Z$.** Since $\Diamond w$, this establishes what
Step 2 requires. The rigidity of $A$ and of $B$, (1), (2) and $Aw^*$ are all necessary, so they may be used under the
supposition.

Suppose, then, that $w$ is true. By (1) $w$ is an atom, and $P[\bar y]$ for some $\bar y$. Put
$$
Z:=\lambda X\, .\,AX\land w\le X[\bar y].
$$
A true atom entails a proposition iff the proposition is true
([true atoms](../index.html#background/atoms/true-atoms)). So $ZX\leftrightarrow X[\bar y]$ for every $X$ with $AX$,
and therefore $D_Z[\bar y]$. Also $Z\le A$. So only the rigidity of $Z$ remains to be shown.

*$Z$ is persistent*, since $A$ is persistent and an entailment is necessary if true.

*$Z$ is inextensible.* For every $X$ with $AX$, $w\le X[\bar y]$ or $w\le\neg X[\bar y]$, because $w$ is an atom.
Whichever holds is necessary, so by the weak inextensibility of $A$
$$
\Box\forall X\, .\,AX\to w\le X[\bar y]\lor w\le\neg X[\bar y].\tag{3}
$$
We now show, using only necessary facts, that $Z$ is weakly inextensible; so it is so necessarily. Suppose that
$\forall X\, .\,ZX\to\Box TX$. We claim that $\forall X\, .\,AX\to\Box(ZX\to TX)$. Let $AX$.

- If $w\le X[\bar y]$, then $ZX$, so $\Box TX$.
- Otherwise $w\le\neg X[\bar y]$, by (3). Then necessarily, if $ZX$, then $w$ entails both $X[\bar y]$ and its
  negation, so $w=\bot$ and $w^*=\bot$; and since $X\le w^*$ by (2), $X=\bot=w^*$. Now $Zw^*$, since $Aw^*$ and
  $w\le w$. So $\Box Tw^*$. Hence, necessarily, if $ZX$ then $TX$.

By the weak inextensibility of $A$, $A\le\lambda X\, .\,ZX\to TX$. As $Z\le A$, $Z\le T$. $\square$

It matters that the relations in $A$ entail $w^*$. An $X$ with $w\le\neg X[\bar y]$ is not in $Z$, but it comes to be in $Z$
if $w$ is impossible, and we need to know that it is then identical to a relation already in $Z$.

## A weaker premise

By (1) and the choice of $w$, the proof needs only that every possible proposition is entailed by an atom that is also a
[self-atom](../index.html#background/atoms/self-atoms). This follows from Atomicity (type $t$) and
Self-Atomicity (type $t$) together. Let $s$ be a self-atom entailing the given proposition and $w$ an atom with $w\le s$.
Necessarily, if $w$ is true then $s$ is a true atom and $w\le s$ is possible, so $w=s$ and $w$ is an atom. So Strong
Atomicity (type $t$) can be replaced by these two principles, which it implies. (This remark is by
Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026.)
