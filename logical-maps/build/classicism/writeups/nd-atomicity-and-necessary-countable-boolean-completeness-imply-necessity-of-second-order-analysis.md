# Necessity of Second-Order Analysis from ND, Atomicity and □Countable Boolean Completeness

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026. Presentation by Claude Opus 5.6
(Anthropic), prompted by Cian Dorr, 31 December 2026.

**Theorem.** In C, ND, Atomicity and □Countable Boolean Completeness imply the Necessity of Second-Order
Analysis.

Atomicity and Boolean Completeness [also imply it](atomicity-r-and-countable-boolean-completeness-r-imply-necessity-of-analysis.html).
That proof represents each relation among numbers and properties of numbers by a join, which need not be the
join of countably many things. Here ND is assumed instead, and no such join is needed: rather than compare what
is true with what an atom entails, we compare what two atoms entail.

ND is used in two forms: distinct numbers are necessarily distinct; and, at type $t$, whatever is possible is
necessarily possible ([5](../index.html#result/distinctness-necessary-t-implies-modal-five)).

## What has to be shown

Fix a type $\sigma$, and put $N:=\mathbb N_\sigma$ and $\nu:=\nu_\sigma$. We use the translation $A\mapsto A^N$
of the [write-up just cited](atomicity-r-and-countable-boolean-completeness-r-imply-necessity-of-analysis.html),
with its notation, its equivalence (1), $\operatorname{Real}_\sigma(\mathfrak R)\to(A(\mathfrak R)\leftrightarrow A^N)$,
and its steps (a)–(e), which need only Atomicity and Countable Boolean Completeness. In the translation,
relation variables range over *invariant* relations: those that are indifferent to replacing a property of
numbers by one that agrees with it on $N$. Say that a proposition *allows analysis* if it is an atom and entails
$\exists\mathfrak R\, .\,\operatorname{Real}_\sigma(\mathfrak R)$.

Suppose that the theorem fails for a second-order analytical sentence $A$. Then by (1) both
$\exists\mathfrak R\, .\,\operatorname{Real}_\sigma(\mathfrak R)\land A^N$ and
$\exists\mathfrak R\, .\,\operatorname{Real}_\sigma(\mathfrak R)\land\neg A^N$ are possible. By Atomicity there are
$p$ and $q$ that allow analysis, with $p\le A^N$ and $q\le\neg A^N$. So it is enough to show, for any $p$ and $q$ that
allow analysis,
$$
p\le A^N\ \leftrightarrow\ q\le A^N .
$$
Fix such $p$ and $q$.

## Rigid representatives of properties of numbers

For $X^{\nu t}$, $\hat X$ is the least upper bound of the haecceities of the numbers that have $X$. It exists by
Countable Boolean Completeness, and $\hat X\le N$, since the numbers are persistent.

**Lemma 1.** $\hat X$ is rigid.

*Proof.* $N$ is rigid, by
[□Countable Boolean Completeness](../index.html#result/necessary-countable-boolean-completeness-implies-arithmetic-necessitism).
If $n$ is a number with $Xn$, then $\Box\hat Xn$. So $\lambda n\, .\,\Box\hat Xn$ is an upper bound of the
haecceities that were joined, by 4, and $\hat X$ is persistent. If $n$ is a number with $\neg Xn$, then every number
$m$ with $Xm$ is distinct from $n$, and necessarily so by ND. So $\lambda m\, .\,m\ne n$ is an upper bound,
$\hat X$ entails it, and $\Box\neg\hat Xn$. So every number $n$ has
$\Box\hat Xn\lor\Box\neg\hat Xn$, and has it necessarily, by 4. As $N$ is weakly inextensible,
$$
\Box\forall n\in N\, .\,\Box\hat Xn\lor\Box\neg\hat Xn .
$$
It remains to show that, necessarily, $\hat X$ is weakly inextensible. Suppose that
$\forall n\, .\,\hat Xn\to\Box Zn$. By what was just shown, every number $n$ has $\Box(\hat Xn\to Zn)$, whether
$\Box\hat Xn$ or $\Box\neg\hat Xn$. As $N$ is weakly inextensible, $\Box\forall n\in N\, .\,\hat Xn\to Zn$, and since
$\hat X\le N$, $\hat X\le Z$. $\square$

So, by [the identity of coextensive weakly rigid relations](../index.html#background/rigidity/coextensive-weakly-rigid-identical),
$$
\Box\forall Y^{\nu t}\, .\,\operatorname{Rigid}(Y)\land Y\le N\land(\forall n\in N\, .\,Yn\leftrightarrow\hat Xn)\to Y=\hat X .
\tag{2}
$$

## The comparison of $p$ and $q$

A *standard tuple* is a tuple, of the sorts of a given relation variable, whose entries are numbers and properties
$\hat X$. Call a relation $Q$ of the corresponding type *balanced* if $p$ and $q$ both entail that $Q$ is invariant
and, for every standard tuple $u$, $p\le Q[u]$ iff $q\le Q[u]$.

**Lemma 2.** Let $\varphi$ be a translated second-order formula whose free variables take as values numbers,
properties $\hat X$ and balanced relations. Then $p\le\varphi$ iff $q\le\varphi$.

For a sentence, this is what has to be shown.

*Proof.* By induction on $\varphi$.

*Atomic formulas.* For identities, sums and products of numbers, for membership, and for agreement of
$\hat X$ and $\hat Y$ on $N$, steps (a), (b) and (d) say that $p$ and $q$ each entail the formula if it is true and
its negation if it is false. For $Q[u]$, $Q$ is balanced.

*Boolean operations.* These go through because $p$ and $q$ are atoms.

*Quantifiers over numbers and properties of numbers.* Suppose that $p\le\exists n\in N\, .\,\varphi(n)$. By (c),
$p\le\varphi(n)$ for some number $n$. So $q\le\varphi(n)$ by the induction hypothesis, and
$q\le\exists n\in N\, .\,\varphi(n)$. Similarly, suppose that $p\le\exists X\, .\,\varphi(X)$. Given $p$, $\varphi$ is
invariant in $X$, as its relation parameters are invariant. So by (e), $p\le\varphi(\hat X)$ for some $X$, and
$q\le\varphi(\hat X)$. The same holds with $p$ and $q$ exchanged.

*Quantifiers over relations.* Suppose that $p$ entails that some invariant $Y$ has $\varphi(Y)$. By Atomicity at the
type of properties of such relations, there is an atom $W$ that entails
$\lambda Y\, .\,p\land Y\text{ is invariant}\land\varphi(Y)$. The proposition $\exists Y\, .\,WY$ is possible and
entails the atom $p$, so it is $p$. For tuples $u$ and $v$ of the right sorts write $u\equiv v$ when their numbers are
identical and their properties agree on $N$. Put
$$
D:=\lambda u\, .\,\exists v\, .\,v\equiv u\land\Theta(v)\land\Diamond\exists Y\, .\,WY\land Y[v],
$$
where $\Theta(v)$ says that each property $Z$ among the entries of $v$ is rigid and has $Z\le N$. Necessarily, $D$ is
invariant.

(i) *Let $u$ be a standard tuple. If $W\le\lambda Y\, .\,Y[u]$, then $\Box D[u]$. Otherwise
$W\le\lambda Y\, .\,\neg Y[u]$ and $\Box\neg D[u]$.* By Lemma 1, $\Box\Theta(u)$. By (2), necessarily, a tuple $v$ with
$v\equiv u$ and $\Theta(v)$ is $u$. So
$$
\Box\bigl(D[u]\leftrightarrow\Diamond\exists Y\, .\,WY\land Y[u]\bigr) .
$$
If $W\le\lambda Y\, .\,Y[u]$, then $\exists Y\, .\,WY\land Y[u]$ is $p$, which is possible and so, by 5, necessarily
possible. Otherwise $W\le\lambda Y\, .\,\neg Y[u]$, as $W$ is an atom. Then $\exists Y\, .\,WY\land Y[u]$ is
impossible and so, by 4, necessarily impossible.

So $D$ is balanced.

(ii) *$p$ entails that every $Y$ with $WY$ agrees with $D$ on all tuples of the right sorts.* Otherwise $p$ entails that
some such tuple $v$ and some $Y$ with $WY$ have $\neg(Y[v]\leftrightarrow D[v])$. Given $p$, this condition on $v$ is
invariant, since $D$ and every $Y$ with $WY$ are. So (c) and (e), applied to one entry at a time, give a
standard tuple $u$ such that $p$ entails that some $Y$ with $WY$ has $\neg(Y[u]\leftrightarrow D[u])$. This contradicts
(i).

Since $p\le\exists Y\, .\,WY$, $p$ entails that some $Y$ with $\varphi(Y)$ agrees with $D$ on all tuples of the right
sorts. The truth of $\varphi(Y)$ depends only on which of these tuples $Y$ holds of, so $p\le\varphi(D)$. As $D$ is
balanced, $q\le\varphi(D)$ by the induction hypothesis, and $q$ entails that some invariant $Y$ has $\varphi(Y)$. The
same holds with $p$ and $q$ exchanged. $\square$
