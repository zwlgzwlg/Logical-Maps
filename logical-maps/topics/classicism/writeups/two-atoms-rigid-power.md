# Two applications of atomicity give Rigid Power

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 26 December 2026.

In C, **5 and necessary Atomicity at all relational types imply Rigid Power**. The 5 premise is local. In particular, ND, Gallin Extensional Comprehension, Plenitude or Functional Choice each suffice in place of 5.

Fix a rigid relation $F$ of type $\tau=\bar\sigma t$, allowing the empty tuple, and write
$$
P(Y) := \operatorname{Rigid}(Y) \land Y\le F.
$$
The required atomicity instances are necessary atomicity at $\tau t$ and actual atomicity at $(\tau t)t$. This argument uses the idea of deciding membership by an atom from Bacon's Lemma C.6, as in [[atomicity-and-rigid-comprehension-imply-rigid-power]]. Here the first atom selects a possible local obstruction and the second decides a subrelation at a further point.

## Restriction to a rigid field

Write $\operatorname{Settled}(p)$ for $\Box p\lor\Box\neg p$. Suppose $D$ has settled membership on every current member of $F$. By 4, each such tuple necessarily has settled membership in $D$. Weak inextensibility of $F$ applied to the test $\lambda x.\operatorname{Settled}(Dx)$ therefore gives
$$
\Box\forall x\,(Fx\to\operatorname{Settled}(Dx)).
$$
Here and below $x$ ranges over whole argument tuples. Thus $X=F\land D$ is rigid. At any point, persistence follows from the displayed condition and persistence of $F$. For weak inextensibility there, suppose $U$ necessarily accepts each current $X$-member. Each current $F$-member necessarily passes $\neg D\lor U$, using settledness when $D$ is false. Weak inextensibility of $F$ there gives $F\le\neg D\lor U$, hence $X\le U$.

## The two atoms

The property $P$ is persistent by 4. If it is not inextensible, at some possible point there is a test $T$ with
$$
\forall Y\,(PY\to\Box TY),\qquad P\land\neg T\ne\bot.
$$
At that point take an atom below $P\land\neg T$. Thus the following property is possibly instantiated.
$$
Q(Z) := \operatorname{Atom}(Z)\land
\exists T\,\big[\forall Y\,(PY\to\Box TY)\land Z\le P\land Z\le\neg T\big].
$$
At the original point take an atom $W\le Q$. For a tuple $x$ let $E_x=\lambda Y.Yx$ and set
$$
Dx := \Box\forall Z\,(WZ\to Z\le E_x),\qquad X=F\land D.
$$
Since $Dx$ is boxed, 4 and local 5 settle it for every current $x$. The restriction argument gives $P X$, which persists.

Fix a current $F$-member $x$. If $Dx$ holds, then necessarily every $Z$ with $WZ$ entails $E_x$, and $Xx$ persists. Otherwise atomicity of $W$ gives $W\le\lambda Z.\neg(Z\le E_x)$. Wherever $WZ$, atomicity of $Z$ there gives $Z\le\neg E_x$. Also $\neg Xx$ is then necessary by settledness of $Dx$. In both cases, using 4,
$$
\Box\forall Z\Big(WZ\to\Box\forall Y\big(ZY\to (Yx\leftrightarrow Xx)\big)\Big).
$$

Apply weak inextensibility of $F$ to the test inside the outer box. At any point with $WZ$, **every** local $F$-member now necessarily passes $\lambda x.\forall Y(ZY\to (Yx\leftrightarrow Xx))$. Apply weak inextensibility of $F$ again, at this point. Wherever $ZY$ subsequently holds, $Y$ and $X$ agree throughout $F$. Both entail $F$, so they are coextensive. Both are rigid, hence identical by Sun's coextensive weak rigidity lemma. Indeed each entails the other by testing weak inextensibility against the other's persistence.

Take a point with $WZ$, possible since $W$ is an atom, and take the witness $T$ from $Q(Z)$. There $P X$ gives $\Box T X$. Yet $Z$ is possible there and every subsequent $Z$-member is $X$ and fails $T$. This contradiction proves that $P$ is inextensible, as required.

The two applications of weak inextensibility handle the two successive quantifications over fresh arguments. No Barcan rule is needed.
