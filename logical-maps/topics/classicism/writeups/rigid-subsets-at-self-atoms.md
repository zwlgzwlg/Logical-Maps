# Recovering arbitrary relations at a true atom

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 1 January 2027.

The argument applies over C.

**BF at relational types, Rigid Comprehension, Rigid Power and Self-Atomicity at t imply necessary Rigid Comprehension.**

The new step extends [Labels restricted to a proposition](atomic-labels.html) from weakly rigid parts to arbitrary current subsets. A true atom $w$ permits us to read each label's membership by possibility at $w$. When $w$ becomes impossible all labels collapse to the same value.

## A rigid bound

In fact, given Rigid Comprehension, Rigid Power and scalar Self-Atomicity at the source, for every rigid $F$ we have necessarily

$$
   \forall X\,\exists H\;[\operatorname{Rigid}(H)\land H\le F\land
                 \forall x\,(Hx\leftrightarrow(Fx\land Xx))].
$$

Here $F,X,H$ have the same type $\tau=\bar\sigma t$ and $x$ is a tuple of argument types $\bar\sigma$. Suppose there is a possible failure. By Self-Atomicity choose a self-atom $w$ below the failure sentence, with $F$ still a parameter. At the source put

$$
 L(x)=\lambda y.(w\land y=x),\quad
 I(Y)(a)=\exists x\,(Yx\land a=L(x)),\quad A=I(F).
$$

Here $a$ has type $\tau$ and $A$ has type $\tau t$. As in the cited proof, images of rigid fields by this term are rigid. A witness persists, and composing a tester with $L$ gives weak inextensibility at each point. Every present rigid $Z\le A$ is $I(H)$ for a rigid $H\le F$. Take a rigid copy $H$ of $Fx\land Z(Lx)$. Weak inextensibility of $H$ and persistence of $F$ give $H\le F$. The coextensive rigid $I(H),Z$ are identical by weak inextensibility against each other. Existence of such an $H$ persists by the very same witness, using 4 and necessary identity. Rigid Power at $A$ thus gives by weak inextensibility
$$
 \Box\forall Z\,[(\operatorname{Rigid}(Z)\land Z\le A)
 \to \exists H\,(\operatorname{Rigid}(H)\land H\le F\land I(H)=Z)].
$$

## Current subsets

At a point where $w$ holds it is a true atom. Take a failing $X$ there. The current restriction $F\land X$ is nonempty since otherwise bottom works. Put
$$
 U=I(F\land X),\qquad Z(a)=A(a)\land (\neg\Diamond w\lor\Diamond(w\land U(a))).
$$
For each present $a\in A$, if $U(a)$ then $w$ entails $U(a)$, so $\Box Z(a)$ by persistence of $A$. Otherwise $w$ entails $\neg U(a)$, giving $\Box(\Diamond w\to\neg Z(a))$ by 4. Thus $Z$ agrees with $U$ here. Both alternatives persist, so weak inextensibility of $A$ gives
$$
 \Box\forall a\,[A(a)\to(\Box Z(a)\lor\Box(\Diamond w\to\neg Z(a)))].
$$

This gives persistence of $Z$. Under the second alternative a member can occur only when $w$ is impossible, in which case this condition persists and $A$ persists. Fix one original $a_0\in U$, hence necessarily in $Z$. Whenever $w$ is impossible every label equals bottom and every $A$-member is $a_0$ by the defining image formula.

Now at any subsequent point let $T$ necessarily cover each present $Z$-member. Every present $a\in A$ satisfies $\Box(Z(a)\to T(a))$. Under the first alternative it is a member already. Under the second, whenever it becomes a member it equals $a_0$, which already passes necessarily. Weak inextensibility of $A$ at that point gives $Z\le T$. This proves rigidity of $Z$. Apply the boxed lifting result to get $I(H)=Z$ there at the chosen $w$-point. As $w$ is true, $L$ is injective there, yielding $H$ coextensive with $F\land X$, a contradiction.

## From relational BF to the whole schema

At any relational type $\tau$ take a rigid copy of the universal unary property. Every present $a^\tau$ belongs to it necessarily. BF at $\tau$ gives that it is the universal property itself. Thus the preceding result applies to that bound, giving necessary Rigid Comprehension for unary predicates of relational arguments.

For an arbitrary tuple $x$ of types $\bar\sigma$, including individuals, use the singleton code $D(x)=\lambda y.\,y=x$ of relational type $\tau=\bar\sigma t$. At any point give the codes of the current $X$-members a coextensive rigid unary field $G$. Necessarily every member of $G$ is a singleton code, by weak inextensibility and the fact that each present code necessarily remains a code. Then $Y(x)=G(D(x))$ has the desired current extension and is persistent. For weak inextensibility at any subsequent point let $T$ necessarily cover each present $Y$-member. Every present $a\in G$ has the form $D(x)$ and necessarily satisfies $\forall y\,(a=D(y)\to T(y))$, using the necessary injectivity of the singleton coding at each point. Weak inextensibility of $G$ gives $Y\le T$. Thus $Y$ is rigid. The empty tuple is also immediate by choosing top or bottom.

This suffices as one map rule. Weakly Rigid Power implies both Tame Rigidity and Rigid Power, and Tame Rigidity upgrades Weak Rigid Comprehension to Rigid Comprehension by the existing rules.
