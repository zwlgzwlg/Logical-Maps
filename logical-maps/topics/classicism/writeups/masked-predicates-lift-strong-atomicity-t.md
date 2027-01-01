# An atom from a rigid part

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

**Theorem.** Over C assume local Rigid Power. Either of the following suffices for Atomicity at all relational types.

1. Strong Atomicity at t and local Rigid Comprehension.
2. Atomicity at t and necessary Rigid Comprehension.

The first clause is entirely local. Necessitating gives the corresponding boxed conclusions from boxed hypotheses.

**Proof.** Fix a possible relation $P$ on tuples $\bar x$. Take a propositional atom $w$ below $\exists\bar x\,P[\bar x]$, strong in case 1. Write $wX$ for the pointwise conjunction of $w$ with $X$. By Rigid Comprehension take a rigid property $A$ whose current instances are precisely the relations $X=wX$. Thus every original $wX$ necessarily belongs to $A$. Conversely,
\[
 \Box\forall X\,(AX\to X=wX)
\]
by weak inextensibility applied to the persistent equality. Write $B$ for the property of being a rigid part of $A$. By power it is weakly inextensible.

For each $Z$ of the type of $A$ put
\[
 D_Z(\bar x) \ \equiv\ w\land P[\bar x]\land
 \forall X\,\bigl(AX\to(ZX\leftrightarrow X[\bar x])\bigr).
\]
Any nonzero $D_Z$ for an original $Z$ is already an atom below $P$. For each original test $X$, the atom $w$ decides $Z(wX)$, and on $D_Z$ this is equivalent to $X[\bar x]$, since $A(wX)$ holds necessarily.

So it suffices to find **possibly** a $Z$ with $BZ$ and $\exists\bar x\,D_Z(\bar x)$. Indeed, if all current $B$-instances had $D_Z$ necessarily empty, weak inextensibility would force this at every possible instance.

Go to a point where $w$ holds and fix a local tuple $\bar a$ satisfying $P$. In case 2 take the rigid copy of the current field of $X$ satisfying $AX\land X[\bar a]$. It lies below $A$ by weak inextensibility and gives the required $Z$.

In case 1 no comprehension at the new point is available. Put instead
\[
 Z X \ \equiv\ AX\land\Box(w\to X[\bar a]).
\]
This is persistent and agrees with $X[\bar a]$ on the current $A$ since $w$ is now a true atom. Here $w$ in an argument place stands for the constant relation $\lambda\bar x.w$. It is inhabited since $Aw$ holds and $Zw$ holds. Every current $A$-member satisfies one of
\[
 \Box(w\to X[\bar a]),\qquad \Box(w\to\neg X[\bar a]).
\]
Both alternatives persist. Thus weak inextensibility of $A$ at this point gives the disjunction for all $A$-members at all further points.

At any such further point take a test $T$ necessarily holding of every current $Z$-member. In particular $\Box T w$. For each current $A$-member $X$ we have $\Box(ZX\to TX)$. This follows directly if $ZX$ holds. Otherwise the second alternative holds, so if $ZX$ ever holds then $w$ is impossible there. At that point $X=wX=w=\bot$ and hence $TX$. Applying weak inextensibility of $A$ here to the implication $ZX\to TX$ gives $Z\le T$. This proves rigidity at the required point, and finishes the proof. $\square$

The choice to conjoin every old test with $w$ is essential to this argument. If $w$ becomes impossible, all the tests then coincide with a member which the tester must already accept.
