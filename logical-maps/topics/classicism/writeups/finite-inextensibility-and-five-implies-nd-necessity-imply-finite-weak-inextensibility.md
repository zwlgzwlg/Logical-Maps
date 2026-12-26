# Inextensibility and finiteness when 5-necessities are ND-necessary

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.

Assume locally that every 5-necessity is ND-necessary. We prove that every
weakly inextensible relation has an inextensible coextension. This yields
two implications, from Finite Inextensibility to Finite Weak Inextensibility
and from Weakly Inextensible Comprehension to Inextensible Comprehension.
A related construction gives Finite Weak Rigidity from Finite Rigidity.

## Transferring a test

Write $E=\Box_5$, $D=\Diamond_5$, and $\mathrm{WI}(U)$ for weak
inextensibility. Write $x$ for a tuple of any fixed argument types and $Ux$
for application to it. By the [background on varieties of necessity](../index.html#background/varieties),
$E$ is S5, satisfies Barcan at every type, and $\Box p\to Ep$.
Hence $\Box p\to E\Box p$ by 4 for $\Box$, and $D\Box p\to\Box p$
since $DEr\to r$ for $E$.

Suppose $U$ is weakly inextensible and $\Box\forall x\,(Ux\to EUx)$.
Then $E\,\mathrm{WI}(U)$. Indeed, for each test $Z$ put

$$
A(Z)=\forall x\,(Ux\to\Box Zx),\qquad
B(Z)=\Box\forall x\,(Ux\to Zx).
$$

If $DA(Z)$, then for every current member $x$ of $U$ we have $EUx$
and hence $D\Box Zx$, giving $\Box Zx$. Thus $A(Z)$, so $B(Z)$ and
therefore $EB(Z)$. Otherwise $E\neg A(Z)$. Either way we obtain
$E(A(Z)\to B(Z))$. Apply Barcan for $E$ on $Z$.

We will use this calculation in two cases.

1. If $X$ is weakly rigid, take $U=X$. Weak persistence gives
   $\Box\Box Xx$ for each current member by 4. Weak inextensibility
   against $\lambda x.\Box Xx$ gives persistence. Thus necessarily
   $Xx\to EXx$.
2. If $X$ is weakly inextensible, put $U=\lambda x.DXx$. Necessarily
   $Ux\to EUx$ by S5. We show that any $Z$ necessary of all current
   members of $X$ satisfies $U\le Z$. For each such member $\Box\Box Zx$
   by 4, so weak inextensibility gives $\Box\forall x\,(Xx\to\Box Zx)$.
   This boxed universal persists and implies its own 5-necessity.
   Thus necessarily $DXx$ implies $D\Box Zx$, and hence $Zx$.
   Since $X\le U$, this also proves weak inextensibility of $U$.

In either case $E\,\mathrm{WI}(U)$. The local premise now gives a truth
$s$ such that $\Box(\Diamond s\to\mathrm{WI}(U))$.

## Inextensible coextensions

Use case 2. Put $G=\mathrm{WI}(X)$ and

$$
V=\lambda x.\,\Diamond s\land (Xx\lor(\neg G\land Ux)).
$$

Then $V$ currently agrees with $X$, and $V\le U$. To prove inextensibility
of $V$, consider any accessible point.

* If $s$ is impossible, $V$ is necessarily empty.
* If $\Diamond s$ and $\neg G$, then $V$ currently agrees with $U$,
  which is weakly inextensible there. Every test necessary of the
  current $V$-members is therefore entailed by $U$, hence by $V$.
* If $\Diamond s$ and $G$, a test necessary of the current $V$-members
  is necessary of the current $X$-members. The calculation in case 2
  gives $U\le Z$ for this test $Z$, hence $V\le Z$. This calculation
  is in C and works with every test at the point in question.

Thus $V$ is inextensible. Under Finite Inextensibility, $V$ is finite
and so is its current coextension $X$. Under Weakly Inextensible
Comprehension, applying the construction to each witness gives
Inextensible Comprehension.

## Finiteness of weakly rigid relations

Use case 1 and let $o$ be the empty relation of the same type as $X$.
Define

$$
L_x=\lambda y.\,s\land y=x,\qquad
H=\lambda z.\,z=o\lor\exists x\,(Ux\land z=L_x).
$$

Persistence of $U$ and necessity of identity make $H$ persistent.
Wherever $\Diamond s$ holds, a test $R$ necessary of all current
$H$-members gives $\Box R(o)$ and $\Box R(L_x)$ for every current
$U$-member. Weak inextensibility of $U$ against $\lambda x.R(L_x)$
therefore gives $H\le R$. Where $\Diamond s$ fails all labels necessarily
equal $o$ by Intensionality, so $H$ is weakly inextensible there as well.

Consequently $H$ is rigid. Finite Rigidity gives its finiteness. Since
$s$ holds now, $x\mapsto L_x$ injects the current instances of $X$ into
$H$. The finite subrelation and bijection lemmas give finiteness of $X$.

Each proof uses finitely many premise instances for a fixed tuple of types.
Necessitating the conditional theorems and applying K gives the three
implications with all premises and conclusions boxed.
