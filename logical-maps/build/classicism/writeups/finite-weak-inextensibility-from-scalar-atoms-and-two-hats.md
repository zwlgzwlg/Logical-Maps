# Weakly inextensible fields at a scalar atom

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

**Claim.** Over C, scalar Atomicity, Finite Weak Rigidity and the implication from two-hat necessity to ND-necessity imply Finite Weak Inextensibility. All hypotheses are local.

Suppose $X$ of type $\tau=\bar\sigma t$ is weakly inextensible and infinite. Write $x$ for a tuple of types $\bar\sigma$. Take a scalar atom $a$ below the conjunction of these two facts, the two-hat premise and the Finite Weak Rigidity instance on properties of objects of type $\tau$. The conjunction is true, so such an atom exists.

For each original $x$, either $a\le Xx$ or $a\le\neg Xx$. In either case, by 4 in the first case, we have
$$
\Box\big((a\land Xx)\to\Box(a\to Xx)\big).
$$
Weak inextensibility of $X$ at the original point therefore gives
$$
\Box\forall x\big((a\land Xx)\to\Box(a\to Xx)\big). \tag{1}
$$
This is the step that includes fresh tuples.

Work now at a possible point satisfying $a$. Here $X$ is still weakly inextensible and infinite, and (1) gives $\Box(a\to Xx)$ for every local member of $X$. The atom need no longer be an atom. Since $a$ is true here, $\Diamond_{\ne}a$ is two-hat necessary with witness $a$. Thus some true $b$ satisfies
$$
\Box(\Diamond b\to\Diamond_{\ne}a).
$$
Let $o$ be the empty relation of type $\tau$, and put
$$
L_x=\lambda z.\,(b\land z=x),\qquad
H(y)\ \longleftrightarrow\ y=o\ \lor
\exists x\,(\Box(a\to Xx)\land y=L_x).
$$
This field is persistent by 4 and necessity of identity. It is infinite, since each current $X$-tuple gives an $H$-member by (1), and the labels are injective here since $b$ is true. This uses just the finite subrelation and bijection lemmas.

Suppose $T$ necessarily accepts every current $H$-member. Then $\Box T(o)$, and for each current $X$-tuple we have $\Box\Box T(L_x)$. Apply weak inextensibility of $X$ **here** to obtain
$$
\Box\forall x\,(Xx\to\Box T(L_x)). \tag{2}
$$
If a later point has $Hy\land\neg Ty$, then $y\ne o$, so $y=L_x$ for some $x$ satisfying $\Box(a\to Xx)$. Nonemptiness in the sense $L_x\ne o$ gives $\Diamond b$, hence $\Diamond_{\ne}a$. Applied to the local truth $\neg Ty$, this gives a further point with $a\land\Diamond\neg Ty$. There $Xx$ holds, so (2) gives $\Box T(L_x)$, contradicting $y=L_x$ by necessity of identity. Hence $H\le T$.

Thus $H$ is weakly rigid and infinite at the chosen $a$-point, contradicting the Finite Weak Rigidity instance included in the conjunction. The two guards serve different purposes. The original atom makes membership repeat at its own occurrences, and the later guard $b$ makes that repetition sufficient even where $a$ is currently false.
