# ND, Intensional Choice and □Rigid Comprehension imply □Atomicity

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026; presentation by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026.
The reduction to type $t$ is by Claude Opus 5.6.

**Theorem.** In C, ND, Intensional Choice and □Rigid Comprehension imply □Atomicity. ND and Intensional Choice are
unboxed.

## Preliminaries

**Reduction to type $t$.** Intensional Choice, Rigid Comprehension and □Atomicity (type $t$) imply □Atomicity,
[by a separate argument](intensional-choice-rigid-comprehension-and-necessary-atomicity-t-imply-necessary-atomicity.html). So it is
enough to prove □Atomicity (type $t$).

**What the premises give.** We use three known consequences.

1. *Atomicity (type $t$)*, unboxed. ND at type $t$ implies [5](distinctness-necessary-t-implies-modal-five.html) and
   hence [B](modal-five-implies-modal-b.html), and □Rigid Comprehension implies
   [□Boolean Completeness](necessary-rigid-comprehension-r-implies-necessary-boolean-completeness-r.html). These and
   Rigid Comprehension [imply Atomicity](modal-b-and-necessary-rigid-comprehension-imply-atomicity.html).
2. *Rigid Power*, unboxed: ND at type $t$ and Rigid Comprehension suffice, by Lemma 5 of
   [the proof of Weakly Rigid Power](distinctness-necessary-t-and-inextensible-comprehension-imply-weakly-rigid-power.html).
3. *Separation.* If $N$ is weakly rigid, then necessarily, distinct instances of $N$ are necessarily distinct. This is
   Lemma 3 of the same write-up, and uses ND at type $t$.

ND may not be assumed under $\Box$. What does hold under $\Box$ is the separation of the relation $N$ introduced next.

## Proof

Suppose for contradiction that Atomicity (type $t$) could fail. By Atomicity (type $t$) let $h$ be an atom entailing that it
fails. Call $X^{tt}$ a *selector* if
$$
\Box\bigl((h\to\exists!q\, .\,Xq)\land\forall q\, .\,Xq\to h\bigr),
$$
that is, if necessarily $X$ has exactly one instance if $h$ is true and none otherwise. By Rigid Comprehension let
$N^{(tt)t}$ be rigid and coextensive with the property of being a selector. That property is a boxed condition, so by 4 and the
weak inextensibility of $N$, necessarily every instance of $N$ is a selector.

**Step 1.** $\Box\bigl(h\to\forall q\, .\,\exists X\, .\,NX\land Xq\bigr)$.

*Proof.* Let $M:=\lambda q\, .\,\neg\exists X\, .\,NX\land Xq$. If the claim is false, then $h$, being an atom, entails
$\exists q\, .\,Mq$. So $\lambda q\, .\,h\to Mq$ is necessarily instantiated, and Intensional Choice gives a necessarily
uniquely instantiated $G\le\lambda q\, .\,h\to Mq$. Put $X:=\lambda q\, .\,h\land Gq$. This is a selector, so $NX$ and
$\Box NX$. But $h$ is possible, and necessarily, if $h$ is true, then the instance $q$ of $X$ is such that $Mq$, although
$NX\land Xq$: a contradiction. $\square$

**The supposition.** Since $h$ is possible and entails that Atomicity (type $t$) fails, it is possible that $h$ is true and
some possible proposition $p$ has no atom below it. Suppose that this is so. We derive a contradiction under this
supposition from necessary facts: the rigidity of $N$, its separation, that its instances are selectors, Step 1,
□Rigid Comprehension, and the rigidity of
$$
P:=\lambda Z^{(tt)t}\, .\,\operatorname{Rigid}(Z)\land Z\le N,
$$
which Rigid Power supplies.

**Step 2 (recording which selector selects which proposition).** By □Rigid Comprehension let $L^{(tt)tt}$ be rigid
and coextensive with $\lambda X\, .\,\lambda q\, .\,NX\land Xq$. Then
$$
\Box\forall X\,\forall q\,\forall r\, .\,(LX)q\land(LX)r\to q=r.\tag{1}
$$

*Proof.* Suppose $(LX)q$ and $(LY)r$. We show $\Box(X=Y\to q=r)$. If $X=Y$, then $Xq$ and $Xr$. As $X$ is a
selector and $h$ is true, $q=r$, and this is necessary. If $X\ne Y$, then $\Box(X\ne Y)$, by the separation of $N$. So
by two uses of the weak inextensibility of $L$, $\Box\forall X\,\forall q\,\forall Y\,\forall r\, .\,(LX)q\land(LY)r\to(X=Y\to q=r)$,
which gives (1). $\square$

**Step 3 (a proposition for each rigid part of $N$).** For $Z^{(tt)t}$ put
$$
u_Z:=p\land\forall X\, .\,NX\to\bigl(ZX\leftrightarrow\exists q\, .\,(LX)q\land q\bigr).
$$
Then $u_Z\ne\bot$ for some $Z$ with $PZ$.

*Proof.* First, $\Diamond\exists Z\, .\,PZ\land u_Z$. For possibly $p$ is true. If it is, take by □Rigid Comprehension
a rigid $Z$ coextensive with $\lambda X\, .\,NX\land\exists q\, .\,(LX)q\land q$. Since $N$ is persistent, the weak
inextensibility of $Z$ gives $Z\le N$. So $PZ$, and $u_Z$ is true. Now if $u_Z=\bot$ for every $Z$ with $PZ$, then
$\forall Z\, .\,PZ\to\Box\neg u_Z$, and the weak inextensibility of $P$ gives $\Box\forall Z\, .\,PZ\to\neg u_Z$, a
contradiction. $\square$

**Step 4 (such a proposition is an atom).** Let $Z$ be as in Step 3. Then $u_Z\le p$. We show that $u_Z$ entails $r$ or
$\neg r$, for every proposition $r$. As $h$ is true, Step 1 gives an $X$ with $NX$ and $Xr$. Then $(LX)r$. Both $NX$
and $(LX)r$ are necessary, so by (1) $\Box\forall q\, .\,(LX)q\leftrightarrow q=r$. Hence
$$
\Box\bigl(u_Z\to(ZX\leftrightarrow r)\bigr).
$$
If $ZX$, then $\Box ZX$, and $u_Z\le r$. Suppose $\neg ZX$. Every $Y$ with $ZY$ has $NY$ and is distinct from
$X$, so $\Box(Y\ne X)$, by the separation of $N$. By the weak inextensibility of $Z$,
$\Box\forall Y\, .\,ZY\to Y\ne X$, so $\Box\neg ZX$, and $u_Z\le\neg r$.

So $u_Z$ is an atom below $p$, contrary to the supposition. $\square$
