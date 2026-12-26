# Short consequences of counting

OpenAI Codex, prompted by Daniel Kodsi, 24 December 2026.

## Standard finite sizes

For e and t, Potential Infinity and No Pure Contingency imply the corresponding Infinity schema. For each fixed positive integer n use the nth standard Frege numeral. Its possible instance gives possibly n distinct entities by successively removing elements n times. No Pure Contingency on the negation gives that many entities here.

## Potential Infinity and the strength of atoms at $t$

Suppose Potential Infinity holds at $t$ and every atom at $t$ is strong.
If the universal property of propositions were finite, every nonzero
proposition would have an atom below it. Indeed, apply
[[finite-subrelations-and-minimal-instances|finite minimization]]
to its nonzero subpropositions under entailment.
Thus Strong Atomicity would hold at $t$.

The following bound is due to OpenAI API investigators, prompted by Daniel
Kodsi, 10 December 2026 (Campaigns 246 and 282). It uses just Strong
Atomicity under the finiteness supposition. We will find a single
number whose successor cannot count a property even possibly. The number must
be chosen **before** passing under the box, since Potential Infinity concerns
each present number. All inductions are internal, so the argument includes
nonstandard finite cardinalities.

### Counting

Write $N(r)$ for $\operatorname{FiniteCardinality}_t(r)$, $S$ for successor
and $0$ for the empty count. A number has type $(tt)t$ and counts properties
of type $tt$. Write $X-y$ for deletion and $X+y$ for adjunction. Inclusion
$X\subseteq Y$ means $\forall p^t.\,Xp\to Yp$ locally. In contrast,
$p\le j$ for propositions means $\Box(p\to j)$.

For induction on numbers with conclusion $P(r)$ use the property
$\lambda r.\,N(r)\land P(r)$, of type $((tt)t)t$ even when $P$ contains
boxes. In particular $N(r)\to\Box N(r)$ by induction, using the necessitated
theorems that zero is a number and successor preserves numberhood.
Finite counts respect local coextension. We use the Background lemma
“Exchange, removal, addition and subproperties”. If $r$ counts $X$ and $Xy$ fails, $Sr$
counts $X+y$. If $Sr$ counts $X$, deleting any member leaves a property
counted by $r$.

Two consequences follow by induction on the count.

* A subproperty of a finite property is finite. For a successor count,
  delete a member of the larger property from both, use induction and add
  the member back to the smaller property if it was there.
* For any proposition $a$, the map $f(u)=u\land\neg a$ preserves the count
  of a property $L$ on which it is injective. Its image is
  $\lambda v.\,\exists u.\,Lu\land v=f(u)$. The empty image is empty.
  For a successor count delete a member $y$ and apply induction to the
  remainder. Injectivity makes $f(y)$ absent from its image, so addition
  gives the required count.

### A uniform bound for unions

Put

$$
\begin{aligned}
B_n(X)&:=\neg\exists L^{tt}.\,L\subseteq X\land (Sn)L,\\
U(n,m,k)&:=\forall X,Y.\,(B_n(X)\land B_m(Y))\to B_k(X\cup Y).
\end{aligned}
$$

For any numbers $n,m$ we have $\exists k.\,N(k)\land\Box U(n,m,k)$.
Fix $n$ and induct on $m$. Take $k=n$ at zero, since $B_0(Y)$ makes $Y$
empty. This implication holds necessarily by necessitating the general theorem.

For the step first argue locally from $N(m),N(k),U(n,m,k)$, given
$B_n(X),B_{Sm}(Y)$. If $Y$ has a member $y$, put $Y'=Y-y$. Then $B_m(Y')$,
since a subproperty counted by $Sm$ could be enlarged by $y$. If $Y$ is
empty, put $Y'=Y$, which also satisfies $B_m$ since a successor count
requires a member. Thus $B_k(X\cup Y')$. From any subproperty of $X\cup Y$
counted by $S(Sk)$, delete $y$ if it was removed and belongs to the
subproperty, and otherwise delete any member. The result lies in $X\cup Y'$
and has count $Sk$, a contradiction.

This proves the general step implication to $U(n,Sm,Sk)$. Necessitate it
and use $\Box N(m),\Box N(k),\Box U(n,m,k)$ to obtain the boxed step with
present witness $Sk$.

### Bounding the propositions below a join

Let $D(j)=\lambda p^t.\,p\le j$. Induct on $r$ to prove that for every
property $X$ counted by $r$ whose members are strong atoms there are $j,k$
with

$$
(\forall a.\,Xa\to a\le j)\land N(k)\land\Box B_k(D(j)).
$$

At zero use $j=\bot$ and $k=S0$. Necessarily $D(\bot)$ contains only $\bot$,
so no subproperty has count $S(S0)$. At a successor delete a member $a$,
obtain $j,k$ for the remainder and take $j\lor a$ as the new upper bound.

By the definition of a strong atom,
$\Box\forall p.\,(a\le p\lor a\le\neg p)$. Wherever this decision law
holds, split $D(j\lor a)$ according as $p\land a=\bot$ or not. The first
part lies in $D(j)$. In the second part $a\le p$, so

$$
p\land\neg a\le j,\qquad p=a\lor(p\land\neg a).
$$

These are Boolean algebra laws on propositions. Thus $p\mapsto p\land\neg a$
injects the second part into $D(j)$. Given $N(k)$ and $B_k(D(j))$, each
part satisfies $B_k$, by inclusion for the first and by counting the image
of any proposed subproperty of count $Sk$ for the second. Necessitate this
general implication and use the boxed decision law, numberhood and bound.
The union result for $k,k$ supplies a present number $\ell$ giving
$\Box B_\ell(D(j\lor a))$. This completes the induction.

Finally the strong atoms form a finite property under our supposition.
Apply the induction to that property. Its upper bound $j$ must be $\top$,
since otherwise Strong Atomicity supplies a possible strong atom below
$\neg j$ and hence below both $j$ and $\neg j$. Thus $\Box B_k(D(\top))$.
Necessarily every property is included in $D(\top)$, contradicting
$\Diamond\exists X^{tt}.\,(Sk)X$ by Potential Infinity at the present
number $Sk$.

This contradiction proves the Axiom of Infinity at $t$. For the boxed
version, necessitate the closed implication and apply K to the two
boxed hypotheses.

## Possible Infinity without the Infinity schema

For the converse test use the full action model on a chain W→V→Z with countably infinitely many parallel arrows V→Z, just one W→V and one W→Z, all composites forced. Fix natural individuals. All relational atoms are single tuples at single arrows. Whenever one is instantiated after a transport it is still an atom, since a continuation preserving that arrow is necessarily the identity by strict object order. Thus there is necessary Self-Atomicity at all relational types. Z is terminal and all arrow orders have finite height, giving necessary Grz, McKinsey and Irrecoverability. Full current extensions yield the necessary individual Axiom of Infinity and necessary Boolean Completeness at every type. At W there are eight propositions. At V the scalar sort is infinite by the parallel arrows, with the standard finite counts by full current extensions. Thus Possible Infinity at t holds at W but its Infinity schema fails.
