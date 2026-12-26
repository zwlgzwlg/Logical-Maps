# Relational Choice and weakly inextensible comprehension give Actuality

## From choice to a well-order of the propositions

The [[relational-choice-and-countable-boolean-completeness-t-imply-transversal-choice|common construction with countable Boolean completeness]], using its second finish, gives [[transversal-choice-r|Transversal Choice]] from Relational Choice and weakly inextensible comprehension. For the argument below we need only the well-order of the propositions that follows by [[transversal-choice-r-implies-zorn-r|Zorn]] and [[zorn-r-implies-well-ordering-r|well-ordering]]. These are current conclusions. In particular we have no need of a well-order that agrees with its transports.

## The remaining two instances

Over C only these two current instances are needed.

* $\exists R^{ttt}\,\operatorname{WO}(R)$, a well-order of the propositions.
* For each $X^{tt}$ there is a weakly inextensible $D^{tt}$ with $\forall x^t(Dx\leftrightarrow Xx)$.

Their conjunction implies Actuality at the point of evaluation, and hence 5-necessities are two-hat necessary. Write $p\perp q$ for $p\land q=\bot$ and $p\le q$ for $\Box(p\to q)$. All predicates, unions of partial attempts and tests below use typed abstraction. Only the modal test in the first step has to control transported values.

## A disjoint family of false propositions cannot cover

Say that $D^{tt}$ covers if every $x\ne\bot$ meets some $D$-member, where the meeting condition is $(x\land r)\ne\bot$. Formally, put
$$
C(D):=\forall x^t\bigl(x\ne\bot\to \exists r^t(Dr\land\neg(x\perp r))\bigr).
$$
Suppose some current pairwise disjoint family of false propositions covers. Use the second premise to name it by $D$ weakly inextensible. The single proposition below is true.
$$
u:=C(D)\land\forall r^t(Dr\to\neg r).
$$

For each fixed current $d$ with $Dd$, take
$$
Z_d:=\lambda r^t.\,r=d\lor r\perp d.
$$
Every current $D$-member $r$ necessarily satisfies this test. Indeed if $r=d$, use Necessity of Identity at $t$ with $r,d$. Otherwise $r\land d=\bot$ by disjointness, so use the very same instance of NI with $r\land d,\bot$. In either case K and necessitated propositional reasoning yield $\Box Z_d(r)$. Thus weak inextensibility gives
$$
D\le Z_d,\qquad\text{that is,}\qquad
\Box\forall r^t\,(Dr\to(r=d\lor r\perp d)).
$$

The universal statement inside this box implies $u\to\neg d$ by a C theorem. Indeed where $u\land d$ holds, $d\ne\bot$ and $C(D)$ gives a member meeting $d$. Equality to $d$ would make the member true, contrary to $u$, and disjointness contradicts meeting. This reasoning works for every local member, even one unavailable at the starting point. Necessitate the theorem and apply K to get $u\perp d$.

At the starting point this works separately for each $d$ with $Dd$. Hence $u$ meets no member. But $u$ is true, so nonzero, contradicting $C(D)$. In particular there is no need to combine the boxed facts about the several $d$ by Barcan. Neither coextension of two names nor the fact that all members are false was transported as a necessity.

## Greedy construction inside C

Assume Actuality fails. Every nonzero $x$ then has a nonzero false part. If $x$ is false, take $x$ itself. If $x$ is true, it cannot be a strongest truth, so there is a true $q$ with $x\not\le q$. Take $x\land\neg q$.

Let $\prec$ be the strict part of the current well-order $R$. We construct a current family $A^{tt}$ by the rule
$$
Ax\ \longleftrightarrow\
x\ne\bot\land\neg x\land\forall y^t\,((y\prec x\land Ay)\to y\perp x). \tag{1}
$$
Here are the details accounting for the range of predicate quantification. For $I,F$ of type $tt$, call $(I,F)$ an attempt if $I$ is downward closed under $\prec$, $F$ is included in $I$, and (1) with $F$ in place of $A$ holds for each $x$ in $I$. The two empty predicates give an attempt. Two attempts agree by value on their common domain. Otherwise the predicate of disagreements there has a least member, and all strictly earlier decisions agree, so the right sides, and hence the decisions there, agree too.

Let $U$ be the union of the domains and $A$ the union of the accepted fields. Explicitly $Ux$ is $\exists I^{tt}F^{tt}(\operatorname{Attempt}(I,F)\land Ix)$ and $Ax$ uses $Fx$ instead. Both are available by abstraction. The domain $U$ is downward closed. On each attempted domain, agreement makes $A$ identical in extension there to that attempt's accepted field. Thus $(U,A)$ satisfies (1) throughout $U$. If anything is omitted from $U$, take the least omitted $a$. All predecessors of $a$ are in $U$. Adjoin $a$ to $U$ and keep $A$ unchanged or adjoin $a$ to $A$ according as the right side of (1) at $a$ is false or true. Both new predicates are available by adjoining a singleton if required. Earlier decisions are unchanged since every element of $U$ precedes $a$. The new attempt contradicts the definition of $U$. This proves (1) on the whole type, without a joint choice of literal spellings for initial segments.

Thus $A$ is pairwise disjoint and consists of nonzero false elements. Every nonzero false $x$ meets a member, since it was either taken itself or rejected because an earlier member met it. Every nonzero $x$ has a nonzero false part, so $A$ covers. This contradicts the preceding step and proves Actuality.

The argument uses only the well-order and unary comprehension instances displayed above. Discharging them, necessitating the resulting theorem and applying K gives the boxed version.

OpenAI Codex, prompted by Daniel Kodsi, 24 December 2026.
