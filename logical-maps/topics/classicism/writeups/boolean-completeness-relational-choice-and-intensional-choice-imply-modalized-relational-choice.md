# Modalized Relational Choice from Boolean Completeness and unboxed choice principles

OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 30 December 2026. Presentation by Claude Opus 5.6
(Anthropic), prompted by Cian Dorr, 31 December 2026.

**Theorem.** In C, Boolean Completeness and Relational Choice, together with either of the following,
imply Modalized Relational Choice:

* Intensional Choice;
* BF at relational types.

All the premises are unboxed.

**Strategy.** Given a necessarily serial $R$, take a maximal relation that entails $R$ and necessarily
relates each thing to at most one thing. If it could fail to relate something to anything, the additional
premise provides a way of extending it.

## The additional premise

Let $\tau$ be any type. What is used of Intensional Choice, and of BF, is this:

$$
\text{if }\Diamond\exists y\, .\,Py\text{, then some }G^{\tau t}\text{ has at most one instance, necessarily,
and }\Diamond\exists y\, .\,Py\land Gy .
\tag{1}
$$

*From Intensional Choice at $\tau$.* The property $\lambda y\, .\,Py\lor\neg\exists z\, .\,Pz$ is necessarily
instantiated, since every type is inhabited. Take a necessarily uniquely instantiated $G$ that entails it.
Necessarily, if $P$ has an instance, the instance of $G$ is one.

*From BF at $\tau t$.* Let $\operatorname{Uniq}(Q):=\forall y\,z\, .\,Qy\land Qz\to y=z$. Necessarily, if
$Py$, then the haecceity $H_y$ has $\operatorname{Uniq}(H_y)\land\exists z\, .\,Pz\land H_yz$. So
$\Diamond\exists Q^{\tau t}\, .\,\operatorname{Uniq}(Q)\land\exists z\, .\,Pz\land Qz$. By BF at $\tau t$, in
its dual form, some $Q$ has $\Diamond(\operatorname{Uniq}(Q)\land\exists z\, .\,Pz\land Qz)$. Put
$G:=\lambda y\, .\,Qy\land\operatorname{Uniq}(Q)$. The type $\tau t$ is relational even if $\tau$ is $e$.

## Partial selections

Fix $R^{\sigma\tau t}$ with $\Box\operatorname{Serial}(R)$. Call $S^{\sigma\tau t}$ a *partial selection* if
$S\le R$ and
$$
\Box\forall x\,y\,z\, .\,(Sx)y\land(Sx)z\to y=z .
$$

(2) If $X$ is a property of partial selections, any two of which are comparable by $\le$, then its least
upper bound $J$, which exists by Boolean Completeness at $\sigma\tau t$, is a partial selection.

*Proof.* $J\le R$, as $R$ is an upper bound of $X$. For a relation $T$ put
$\Gamma T:=\lambda x\,y\, .\,\forall z\, .\,(Tx)z\to z=y$. Then
$$
S\le\Gamma T\quad\text{iff}\quad\Box\forall x\,y\,z\, .\,(Sx)y\land(Tx)z\to z=y,
$$
which is symmetric in $S$ and $T$. Let $S$ and $T$ be instances of $X$. One of them entails the other,
and the other is a partial selection, so $S\le\Gamma T$. So for each instance $T$ of $X$, $\Gamma T$ is an
upper bound of $X$, and $J\le\Gamma T$. By symmetry $T\le\Gamma J$. So $\Gamma J$ is an upper bound of $X$
too, and $J\le\Gamma J$, which says that $J$ is a partial selection. $\square$

## A maximal partial selection

Zorn's Lemma follows from Boolean Completeness and Relational Choice, through
[Actuality](relational-choice-and-boolean-completeness-imply-actuality.html),
[Transversal](../index.html#result/actuality-implies-transversal),
[Transversal Choice](../index.html#result/transversal-and-relational-choice-imply-transversal-choice) and
[Zorn's Lemma](transversal-choice-r-implies-zorn-r.html). It concerns preorders of a whole type, so on
relations of type $\sigma\tau t$ let
$$
S\preccurlyeq T:=S\text{ is a partial selection}\to(T\text{ is a partial selection}\land S\le T) .
$$
This is reflexive and transitive, and whatever is not a partial selection is below everything. Let $X$ be a
property that $\preccurlyeq$ totally orders. The partial selections among its instances are pairwise
comparable by $\le$. By (2) their least upper bound is a partial selection, so it is an upper bound of $X$
for $\preccurlyeq$. By Zorn's Lemma at $\sigma\tau t$ something, $M$, is maximal for $\preccurlyeq$.

$M$ is a partial selection, since otherwise it would be below the partial selection $\bot$ and $\bot$ not below
it. So if $T$ is a partial selection with $M\le T$, then $T\le M$, and $T=M$.

## The maximal selection is necessarily functional

Let $\operatorname{Miss}(x):=\neg\exists y\, .\,(Mx)y$ and suppose that $\Diamond\exists x\, .\,\operatorname{Miss}(x)$.
Put
$$
P:=\lambda y\, .\,\exists x\, .\,\operatorname{Miss}(x)\land(Rx)y .
$$
Since $R$ is necessarily serial, $\Diamond\exists y\, .\,Py$. Take $G$ as in (1), and let
$$
M':=\lambda x\,y\, .\,(Mx)y\lor\bigl(\operatorname{Miss}(x)\land(Rx)y\land Gy\bigr) .
$$
$M'$ is a partial selection: it entails $R$, and necessarily, whatever has a value by $M$ has only that one,
and anything else is related by $M'$ only to the at most one instance of $G$. As $M\le M'$, $M'=M$. But
possibly some $y$ has $Py$ and $Gy$, and then some $x$ with $\operatorname{Miss}(x)$ has $(M'x)y$ and not
$(Mx)y$. This is a contradiction.

So necessarily $M$ relates everything to exactly one thing: $\Box\operatorname{Functional}(M)$ and
$M\le R$. $\square$

## Modal Well-Ordering

**Corollary.** Under Boolean Completeness, Modal Well-Ordering is equivalent to Relational Choice together with
Intensional Choice.

*Proof.* Modal Well-Ordering
[implies Modalized Relational Choice](../index.html#result/modal-well-ordering-implies-modalized-relational-choice),
and so both choice principles, without Boolean Completeness. Conversely, the theorem gives Modalized
Relational Choice, which
[implies its own necessitation](../index.html#result/modalized-relational-choice-implies-necessary-modalized-relational-choice)
and so □Relational Choice. With Boolean Completeness this gives
[□Transversal Choice](boolean-completeness-and-necessary-relational-choice-imply-necessary-transversal-choice.html),
hence [□Well-Ordering](../index.html#result/necessary-transversal-choice-r-implies-necessary-well-ordering-r),
hence, by Intensional Choice,
[Modal Well-Ordering](../index.html#result/necessary-well-ordering-and-intensional-choice-imply-modal-well-ordering).
$\square$
