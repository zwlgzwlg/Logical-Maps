# A tail filter suffices for Transversal Choice

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 and 26 December 2026. Ordinary proof in C.

Assume [[relational-choice-r|Relational Choice]] at the current point. We give one
sufficient condition for [[transversal-choice-r|Transversal Choice]]. It follows from
each of [[vicinity|Vicinity]], [[countable-boolean-completeness-t|Countable Boolean Completeness at t]]
and [[weakly-inextensible-comprehension-r|Weakly Inextensible Comprehension]].
An example at the end shows it can hold even when all three fail.

Write $p\le q$ for necessary implication, $Dp$ for possibility and $p-q$ for
$p\land\neg q$. A name of a set is any predicate having that extension here.

**The tail condition.** If $t$ is infinite, require some truth $v$ with
the following property. Take any numerical list of nonzero, currently false
propositions $b_i\le v$ such that
$$
 f_i=Db_i,\qquad f_{i+1}\le f_i,\qquad b_i\le f_i-f_{i+1}.
$$
For some infinite sublist the filter of propositions entailed by all but
finitely many terms of that sublist has a name $G^{tt}$ with
$\forall q\,(Gq\to\Box Gq)$.

Here numbers are counted at $t$. The terms are disjoint. We need neither
a choice of sublists collectively nor a filter law at other points. Applying
$\lambda q.\Box Gq$ would even give a persistent name, by 4.

## Three ways to meet the condition

**Vicinity.** Its witness $v$ entails $Db$ for every nonzero $b$, ruling out
two successive terms.

**Countable Boolean Completeness at $t$.** Use only two joins
$p_a=\bigvee_n b_{2n+a}$ for $a=0,1$. Put $p=p_0\lor p_1$. Then $p\land f_i$
is the join of the tail starting at $i$. Indeed $f_i$ misses every earlier
term and includes all the others, and a fixed meet preserves existing joins
by Boolean adjunction. Likewise $p_a\land f_i$ is the join of the terms
of parity $a$ in that tail. If the first of them is $b_j$, this join lies
between $b_j$ and $f_j$, so its possibility is $f_j$. Thus
$$
 F(z)=D(p_0\land D(p_1\land z)),\qquad F(f_{2n})=f_{2n+2}.
$$
Let $M(z)$ assert membership in every predicate containing $f_0$ and
closed under $F$. Its present extension is exactly the even list of $f$'s,
by induction and its range predicate. Also $\Box M(f_{2n})$ holds for
each original $n$. Induct here on necessary membership, using the logical
base and closure laws and necessity of the step identities. Hence
$$
 G(q)\ \longleftrightarrow\ \exists z\,(M(z)\land(p\land z)\le q)
$$
names the filter of the whole list. Each present witness $f_{2n}$ still
works necessarily, since the inequality too is necessary when true.
No numerical graph is transported.

**Weakly Inextensible Comprehension.** Use just a weakly inextensible
name $H^{tt}$ of the range of an infinite sublist. Let $G(q)$ say the
$H$-members not entailing $q$ form a finite field. Given $G(q)$, some
prefix of the original list contains all exceptions. For each $n$ there
is a predicate $P$ with $\Box\operatorname{Finite}(P)$ and $\Box P(b_i)$
for every $i<n$. Induct here on this existence statement, adjoining one
haecceity at a time. Adjoining a singleton preserves finiteness even
when entries come to coincide. Taking $n$ long enough, each present
$H$-member necessarily satisfies $P(x)\lor x\le q$. Weak inextensibility
puts $H$ below this test, so necessarily the exceptions form a subfield
of a finite field. Thus $\Box G(q)$.

With unary Weakly Inextensible Comprehension on $t$ we get
[[relational-choice-and-weakly-inextensible-comprehension-imply-actuality|Actuality]]
as well. Full Boolean Completeness at $t$ gives
[[well-ordering-and-boolean-completeness-t-imply-vicinity|Actuality by a different argument]].

## Why the filter suffices

We use choice functions by their current graphs. Assume Transversal
Choice fails at type $Z$. No well-order of $Z$ exists, since least members
would give a transversal. By [[vicinity-and-relational-choice-imply-transversal-choice]],
Vicinity fails. Thus $t$ is infinite, since otherwise the meet of all
the truths would witness Vicinity. Fix $v$ from the tail condition. Use
internal induction and recursion as in Background, *Cardinality, arithmetic
and analysis*.

Write $pP=\lambda x.(p\land P(x))$ for masking. Call $e$ closed if $De=e$.
Nonzero closed propositions are true. The true closed propositions have no
nonzero common lower bound. Otherwise the possibility of such a bound
would be true and below $Dp$ for every true $p$, giving Vicinity.

### A diagonal argument

For a fixed record type $A$ let $J=tAt$ and $Y=JZt$. Suppose each predicate $P$ on $Y$ has a menu $L(P)$ of predicates on $Y$, given by one relation, with each menu admitting an injection into $A$. Some proper subset $S$ of $Y$ has **no name belonging to every menu of its names**.

Indeed, suppose otherwise. For each proper $S$ take all its names that belong to every such menu. At each of these names use one fixed choice function on literal predicates selecting an element outside the extension when possible. The resulting nonempty set of points outside $S$ depends only on $S$. It injects into $A$, since it is the image of a subfield of any one menu and Relational Choice chooses preimages on the image.

Build a prewellorder by appending this set as a tie after the preceding field. More precisely take all prewellorders each of whose ties is the set prescribed by the points strictly preceding it. Two attempts agree through the shorter by comparison of their well-ordered levels and first disagreement. This comparison uses the initial-segment relation on levels, with no choice of representatives of ties. The union by comprehension is itself an attempt. Each point and its entire initial segment occur together in some attempt, which supplies a least level of any inhabited subfield meeting that segment. A proper final field could be extended. Hence the field is $Y$.

Choose by Relational Choice injections into $A$ on all literal names of ties. For the name $T_x$ of the tie of $x$ obtained as the column of the tie relation, colour $x$ by the literal table in $J$ recording at each true $q$ its address for $qT_x$, by singleton bits. Two tied points have a common such input at the true proposition of universal agreement of their columns. Thus tied points of the same colour coincide, and every colour class is well-ordered by the levels.

For each $j$ in $J$ the total functional graphs of colour $j$ omit some value at input $j$, since otherwise first preimages would well-order $Z$. Relational Choice on $j$ gives a graph choosing an omitted value at each input. Its own colour gives a contradiction.

### What one choice function must miss

Put
$$
 W(G,P)=\lambda X.\exists q\,(Gq\land qP=qX),\qquad G:tt,\quad X:Yt.
$$
Use one choice graph $s$ selecting a member of every inhabited predicate on $Yt$, with a default otherwise. Let $H(P)$ consist of
$$
 rP,\qquad r\,s(\gamma W(G,uP))
$$
for arbitrary propositions $r,\gamma,u$ and arbitrary $G:tt$, using current graph evaluation for $s$. Let $L(P)$ consist of those $U$ for which every nonzero proposition has a nonzero refinement $q$ with $qU\in H(P)$. Masking $P$ can only shrink both menus, by composition.

The record type $A$ can be fixed before $Y$. Use a relation on $q$, a case bit and the slots $r,\gamma,u,G$. Record exactly the $q$ with $qU\in H(P)$, giving one instruction for each by choice. For fixed $P$ this record determines $U$ literally. If two candidates differed, the nonzero proposition asserting an argument of disagreement would have a nonzero refinement on which their masks were identical. This is impossible. Choice of records on $U$ therefore yields the required injection. Apply the diagonal argument with this $A$.

Since the zero predicate belongs to every menu, $S$ is inhabited. Start with a name $P_0$ of $S$ masked by $v$ and put $e_0=\top$. Given $P_i$ and a true closed $e_i$, choose a name $Q$ of $S$ with $e_i P_i\notin L(Q)$. This is possible since $e_iP_i$ is a name of $S$. Mask $Q$ and $P_i$ by their true universal agreement, obtaining the same literal predicate $P_{i+1}$. Then $e_iP_i\notin L(P_{i+1})$. Some nonzero $r_i$ satisfies
$$
 (q\land e_i)P_i\notin H(P_{i+1})\quad (0\ne q\le r_i).
$$
Put $c_i=\exists x\,P_i(x)$. For $k\ge i$, $P_k=c_kP_i$ and $c_k\le c_i$. As $H(P_{i+1})$ contains zero and every mask of $P_{i+1}$,
$r_i\le e_i\land c_i\land\neg c_{i+1}$. A part outside $e_i$ or $c_i$ would give zero, and on a part under $c_{i+1}$ the predicates agree.

Choose a true closed $v_i$ missing a nonzero part of $r_i$. Put
$$
 b_i=r_i\land\neg v_i,\qquad f_i=Db_i,\qquad e_{i+1}=v_i\land f_i.
$$
Relational Choice on literal states and recursion give this one admitted sequence. Finite tuples may be coded by relations testing literal equality of the coordinates. All $e_i,f_i$ are true closed, $f_i\le e_i$, and
$$
 0\ne b_i\le f_i\land\neg f_{i+1},\qquad b_i\le c_i\land\neg c_{i+1},\qquad b_iP_i\notin H(P_{i+1}). \tag{1}
$$

### One request

By construction $b_i\le c_i\le v$, and (1) gives precisely the list required
by the tail condition. Take $G$ as there. It is now a proper filter, since the union of two finite exception sets
is finite and none of the infinitely many terms entails bottom. Each
$c_i$ belongs to it since $b_k\le c_i$ whenever $k\ge i$. Consequently
$\Box G(c_i)$ holds for each original $i$.

Let $\gamma$ be the true proposition that $G$ is a proper filter. Throughout
$\gamma$, the tests $W(G,P_i)$ and $W(G,P_0)$ agree on all arguments. In
either direction intersect the witnessing $q$ with $c_i$, using
$P_i=c_iP_0$ and $G(c_i)$. Thus $\gamma W(G,P_i)=\gamma W(G,P_0)$
literally for each original $i$.

The common request contains $P_0$ now. Its one chosen answer $X$ has
$qX=qP_0$ for some $q$ in $G$. Since the selected sublist is infinite,
take $b_i\le q$. Then $b_iP_i=b_iX$, and the same answer was selected
from the request formed with $P_{i+1}$. Hence $b_iX\in H(P_{i+1})$,
contrary to (1).

## Why the hypothesis is weaker

In ZFC take the one-object action with moves $[0,\omega_1]$, composition
minimum, identity $\omega_1$ and a single individual. For each relation
take all tables on the moves with arbitrary rows on the entire lower tuple
domain, constant on the intervals of a finite partition cut just after
countable ordinals. Evaluate at the identity. A move $k$ truncates a
table $A$ to the table with row $A(\min(l,k))$ at $l$. Use the individual
and top relations for constants.

The whole shifted value of a parameter is constant as $k$ varies within a
cell of its partition. Thus abstraction on all local arguments uses the
common finite partition of the parameters. Precomposition gives substitution
and transport, and a difference of tables is witnessed on a row and tuple.
This gives C by the action interpretation. Constant tables provide all
current relations, so Relational Choice holds and the numbers are ordinary.

Every countable list of false propositions lies below $[0,\alpha]$ for
some countable $\alpha$. Name its tail filter using the full row through
$\alpha$ and the present filter thereafter. Every later index fixes all
list entries under truncation and hence preserves their entailments. This
works for every list in the condition.

Vicinity fails by the true tails $(\alpha,\omega_1]$, each equal to its
own possibility. The singleton even naturals have no join since any upper
bound contains a removable odd point near $\omega$. Finally the singletons
of zero and of successor ordinals below $\omega_1$ form a disjoint family
of false propositions meeting every nonzero proposition. By the
[cover argument](relational-choice-and-weakly-inextensible-comprehension-imply-actuality.html)
this rules out even Weakly Inextensible Comprehension for predicates on $t$.
