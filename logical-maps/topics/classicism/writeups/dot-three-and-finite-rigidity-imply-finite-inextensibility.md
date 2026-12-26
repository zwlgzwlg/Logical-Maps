# .3 and Finite Rigidity imply Finite Inextensibility

OpenAI Codex, prompted by Daniel Kodsi, 25 December 2026.

Assume **local** .3 and **local** Finite Rigidity. Fix an inextensible
relation $X$, writing $x,y$ for tuples of its argument types. The empty
tuple case is immediate since every proposition is finite. We use the
full inextensibility of $X$, so weak inextensibility is available at
every accessible point. We do not assume persistence of $X$.

At every such point, the pairs of current members of $X$ pass the
weak inextensibility test together. Indeed, suppose $\Box T(u,v)$
for each current pair. Testing in $v$ gives
$\Box\forall v\,(Xv\to T(u,v))$ for each current member $u$. Testing
in $u$ gives $\Box\forall u\,v\,(Xu\land Xv\to T(u,v))$.

## A rigid field of propositions

Put
$$
 L(x,y)=\Diamond(Xx\land Xy\land x\ne y),\qquad
 H(p)=(p=\bot)\lor\exists u\,v\,(Xu\land Xv\land p=L(u,v)).
$$
The field $H$ is inextensible. At any accessible point a test necessary
of every current member accepts bottom necessarily and accepts all
present pair labels necessarily. Apply the pair test to the composite
with $L$ to conclude that $H$ entails the test.

For weak persistence, fix an original pair $Xx,Xy$. We show
$\Box H(L(x,y))$. Write
$$
 D(x,y;u,v)=(x=u\land y=v),\qquad
 C(d,p)=\Box(\Box d\to p)\lor\Box(\Box p\to d).
$$
For every original pair $Xu,Xv$, local .3 gives both
$C(D,\neg L(x,y))$ and $C(D,\neg L(u,v))$. Each assertion persists
by 4, being a disjunction of boxes. Apply the pair test in $u,v$ at
the source to their conjunction. These two comparisons therefore hold
at every visit for **every local pair** from $X$, with $x,y$ fixed.
This step needs no assumption of necessary .3.

Consider such a visit. If $L(x,y)$ is false then it is necessarily
false by 4, so it equals bottom. Otherwise there is a local pair
$Xu,Xv$ with
$$
 \Diamond(Xx\land Xy\land x\ne y\land D).
$$
Indeed, if none existed, testing the local pairs against the negation
of the displayed matrix would contradict $L(x,y)$ by taking $u=x,v=y$
at an occurrence of that matrix's first three conjuncts.

At the indicated possibility $D$ is settled by Necessity of Identity
and both labels hold. Thus the first disjunct of each comparison is
false at the visit. The second disjuncts give
$\Box(\Box\neg L(x,y)\to D)$ and $\Box(\Box\neg L(u,v)\to D)$.
Either label, when false, is settled false by 4. A disagreement would
therefore force $D$, impossible by substitution. The labels are
necessarily equivalent and hence identical at the visit. Thus
$H(L(x,y))$ holds there, as required. Bottom also remains a member.

This proves weak persistence at the source. Weak inextensibility
applied to $\lambda p.\Box H(p)$ gives full persistence, by 4.
Together with inextensibility this makes $H$ rigid.

## Deciding equality and counting

By Finite Rigidity, $H$ is finite. Its true part is finite and so
has a true common lower bound $s$, by finite induction starting at top
and taking binary meets. For distinct current members $x,y$ of $X$,
the true member $L(x,y)$ of $H$ entails $x\ne y$ by Necessity of
Identity. Thus $s$ decides equality for all current pairs in $X$.

Apply the [common condition deciding equality](vicinity-and-finite-rigidity-imply-finite-inextensibility.html#a-common-condition-deciding-equality)
to this $s$ and $X$. It supplies the second rigid field $R$, consisting
of the empty relation and the labels $\lambda y.\,s\land Xx\land y=x$
for members $x$ of $X$. These labels distinguish the current members,
so finiteness of $R$ gives finiteness of $X$.

For each tuple type the proof uses only .3 and the Finite Rigidity
instances for $H$ and $R$. Necessitating the discharged implication
and applying K gives necessary Finite Inextensibility from necessary
.3 and necessary Finite Rigidity.
