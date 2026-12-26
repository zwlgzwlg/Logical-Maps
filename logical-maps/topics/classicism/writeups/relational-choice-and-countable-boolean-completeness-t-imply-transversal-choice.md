# Two ways of recovering Transversal Choice from Relational Choice

OpenAI Codex, prompted by Daniel Kodsi, 24 December 2026. Ordinary proofs in C.

Assume [[relational-choice-r|Relational Choice]]. Either of the following suffices for
[[transversal-choice-r|Transversal Choice]].

* [[countable-boolean-completeness-t|Countable Boolean Completeness at t]]. Only two joins are needed, each of a disjoint numerical list of currently false propositions, counting at $t$.
* [[weakly-inextensible-comprehension-r|Weakly Inextensible Comprehension]]. Only a weakly inextensible presentation of one countable field of propositions is needed.

In the second case one can go further and [[relational-choice-and-weakly-inextensible-comprehension-imply-actuality|derive Actuality]].

Both arguments are local. In particular neither assumes that the choice functions remain functional necessarily. In the terminology below a name of a set is any predicate having that extension now. A function obtained by choice is used by its graph.

## The common construction

Suppose Transversal Choice fails at type $Z$. No well-order of $Z$ exists, since least members would give a transversal. By [[vicinity-and-relational-choice-imply-transversal-choice]], Vicinity fails. Thus $t$ is infinite, since otherwise the meet of all the truths would witness Vicinity. Use the internal numbers counted at $t$ and their induction and recursion, as in Background, *Cardinality, arithmetic and analysis*.

Write $p\le q$ for necessary implication, $Dp$ for possibility, and $pP$ for the mask $\lambda x.(p\land P(x))$. Call $v$ closed if $Dv=v$. Nonzero closed propositions are true. The true closed propositions have no nonzero common lower bound. Otherwise the possibility of such a bound would be true and below $Dp$ for every true $p$, giving Vicinity.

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

Start with any name $P_0$ of the resulting $S$ and $e_0=\top$. Given $P_i$ and a true closed $e_i$, choose a name $Q$ of $S$ with $e_i P_i\notin L(Q)$. This is possible since $e_iP_i$ is a name of $S$. Mask $Q$ and $P_i$ by their true universal agreement, obtaining the same literal predicate $P_{i+1}$. Then $e_iP_i\notin L(P_{i+1})$. Some nonzero $r_i$ satisfies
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

### The contradiction from a filter

It suffices to construct a predicate $G$ which is now a proper filter, with $\Box G(c_i)$ for each original $i$, and with each current member above some $b_i$.

Let $\gamma$ be the true proposition that $G$ is a proper filter. Throughout $\gamma$, the tests $W(G,P_i)$ and $W(G,P_0)$ agree on all arguments. In either direction intersect the witnessing $q$ with $c_i$, using $P_i=c_iP_0$ and $G(c_i)$. The requests $\gamma W(G,P_i)$ are therefore literally identical. This argument uses each original $i$ separately.

The common request contains $P_0$ now. Its one chosen answer $X$ has $qX=qP_0$ for some $q$ in $G$. Take $b_i\le q$. Then $b_iP_i=b_iX$, and the same answer was selected from the request formed with $P_{i+1}$. Hence $b_iX\in H(P_{i+1})$, contrary to (1).

## First finish with countable joins

Set $E_i=f_i\land\neg f_{i+1}$. Take the joins $p=\bigvee_n E_{2n}$ and $B=\bigvee_i b_i$. Both lists are disjoint and currently false, with injections into the numbers supplied by their graphs and (1). Also $DE_i=f_i$ by (1). Intersect $f_i$ with the colour of the next band, using $p$ for an even band and $\neg p$ for an odd one. The result lies between $E_{i+1}$ and $f_{i+1}$, so its possibility is $f_{i+1}$. Consequently
$$
 F(z)=D(p\land D(\neg p\land z)),\qquad F(f_{2n})=f_{2n+2}.
$$
And $B\land f_k\le c_k$, since earlier pieces miss $f_k$ and later ones lie below $c_k$. A fixed meet preserves existing joins by Boolean adjunction.

Let $M(z)$ assert membership in every predicate containing $f_0$ and closed under $F$. Its present extension is exactly the even list, by induction and its range predicate. Moreover $\Box M(f_{2n})$ for each original $n$. The base and closure laws are theorems with arbitrary parameters. Induct here on necessary membership of the entry at $2n$, using necessity of the true identities $F(f_{2n})=f_{2n+2}$. No numerical graph is transported.

Take $G(q)$ to mean $\exists z\,(M(z)\land (B\land z)\le q)$. The generators $B\land f_{2n}$ decrease and contain $b_{2n}\ne 0$. For each $i$ the witness $f_{2i}$ gives $\Box G(c_i)$, by necessary membership and necessity of the inequality. This supplies the filter.

## Second finish with weak inextensibility

Instead take a weakly inextensible name $D_0$ of the range of the $b_i$. Let $G(q)$ assert that the subfield of $D_0$ consisting of $x$ with $x\not\le q$ is finite. This is now a proper filter since the list is injective, and any current member is above some $b_i$.

For each original $i$ there exists a predicate $F$ with $\Box\operatorname{Finite}(F)$ and $\Box F(b_j)$ for all $j<i$. Induct here on that existence assertion. Start with the empty predicate and adjoin the haecceity of $b_i$ at the successor step. Adjoining one point preserves finiteness necessarily, even if entries come to coincide. This is internal induction, including at nonstandard indices.

Every present $D_0$-member necessarily satisfies $F(x)\lor x\le c_i$, using (1) for all later entries. Weak inextensibility gives $D_0\le\lambda x.(F(x)\lor x\le c_i)$. Thus the exceptions are necessarily a subfield of a finite predicate, so $\Box G(c_i)$. This supplies the same filter without either join.
