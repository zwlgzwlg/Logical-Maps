# Coding propositions on later pieces

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 26 December 2026. Ordinary proof in C.

**Theorem.** If the propositions admit a well-order and every property of propositions has a meet, then Vicinity holds. Both assumptions are local.

**Consequence for Choice.** Relational Choice and Boolean Completeness at $t$ imply **Actuality**. Indeed, Boolean Completeness gives [[boolean-completeness-t-implies-countable-boolean-completeness-t|countable completeness]], so the [[relational-choice-and-countable-boolean-completeness-t-imply-transversal-choice|countable result]] gives Transversal Choice. Pass through [[transversal-choice-r-implies-zorn-r|Zorn's Lemma]] to [[zorn-r-implies-well-ordering-r|Well-Ordering]]. The theorem supplies the remaining premise of [[vicinity-boolean-completeness-t-and-relational-choice-imply-actuality]].

Suppose Vicinity fails. We will partition a true proposition into well-ordered pieces. Each part of a proposition can be encoded on a later piece, beyond the view of the piece it describes. This lets us decide the proposition one piece at a time so as to contradict a predicate that reads its truth from the code.

## A partition with closed tails

Write $D$ for possibility, $x\le y$ for necessary implication, and call $x$ closed if $Dx=x$. A meet of closed propositions is closed by monotonicity of $D$ and reflexivity. Every nonzero closed proposition is true. The meet of all nonzero closed propositions must therefore be zero. Otherwise it would be true and entail $Dq$ for every true $q$, witnessing Vicinity.

Fix a well-order of $t$. Among its initial segments, allowing the whole order, take the shortest $I$ on which there is a list $(c_i)$ of nonzero closed propositions with meet zero. The whole order works by listing each nonzero closed proposition at its own position and top elsewhere. If any proper segment works, take the least possible first omitted point.

Set
$$
 f_i=\bigwedge_{k<i} c_k,\qquad d_i=f_i\land\neg c_i.
$$
Each $f_i$ is nonzero by minimality, hence true by closedness. There is no last index since $f_i\land c_i$ is true. The $d_i$ are disjoint, possibly zero, and
$$
 \bigvee_{i\ge\alpha}d_i=f_\alpha\qquad(\alpha\in I).
$$
Indeed a remainder below $f_\alpha$ disjoint from these pieces lies below every $c_i$ by induction, so is zero. No proper initial segment maps cofinally into $I$. Listing the $f$-values at the images of such a map would give an earlier list with meet zero, since for each $k$ some image lies strictly above $k$.

All lists and functions in the proof are current relations. We use the current range predicates for meets and joins. Recursion with uniquely specified values works by taking the union of partial solution graphs on initial segments. They agree by first disagreement, their union is given by comprehension, and a first missing input could be filled by the rule. This uses uniqueness of values, with no need to choose names for the graphs.

## Finding later destinations

Order $B_i=\{x:x\le d_i\}$ by the fixed well-order of $t$. Compare two such orders by taking the union of the isomorphisms between their initial segments. These agree on overlaps by first disagreement and the union exhausts at least one side, since otherwise we could match the two least unused points. Thus one order embeds onto an initial segment of the other, uniquely as a graph of values.

Call $i$ bad if eventually every $B_j$ is isomorphic to a **proper** initial segment of $B_i$. Bad indices are bounded. Otherwise fix a bad $b$. Among the bad $i$ beyond its threshold, choose one for which the corresponding initial segment of $B_b$ has least omitted point. A still later bad $j$ beyond both thresholds gives a smaller omitted point by composition, a contradiction.

Start at $\alpha$ beyond all bad indices. For $i\ge\alpha$ choose recursively the first $j(i)>i$ above all previous destinations such that $B_i$ embeds onto an initial segment of $B_{j(i)}$. The earlier destinations are bounded by the noncofinality just proved, extending the earlier list back to the start by a constant if needed. Suitable indices are cofinal since $i$ is not bad. Write $u_i$ for the unique initial embedding.

For $p\le f_\alpha$ define
$$
 c(p)=\bigvee_{i\ge\alpha}u_i(p\land d_i).
$$
This code is injective. Intersecting with $d_{j(i)}$ recovers the $i$th stored value, hence $p\land d_i$, and these parts join to $p$. Here and below intersection with a fixed proposition preserves existing joins by Boolean adjunction.

## Reading the code

Let $C(a,z)$ be the current graph of the code. Fix the literal predicate
$$
 K=\lambda z.\exists a\,(a\le f_\alpha\land C(a,z)\land a).
$$
Thus $K(c(p))\leftrightarrow p$ holds here. Now form
$$
 a_i=\bigvee_{\alpha\le k<i}p_k,\qquad
 p_i=d_i\land\neg K(c(a_i)),\qquad
 p=\bigvee_{i\ge\alpha}p_i .
$$
In the recursion the test for the next **whole proposition** $y$ is
$\exists z\,(C(a_i,z)\land y=(d_i\land\neg K(z)))$.
Only the current graph is used.

Fix $i$ and write $z_i=c(a_i)$ and $z=c(p)$. The two inputs agree on every piece before $i$. All later contributions to either code, including the one from $i$, lie below $f_{i+1}$ since $j(k)>k$. Hence
$$
 \neg f_{i+1}\le (z_i\leftrightarrow z).
$$
By 4 and K, $x\le y$ implies $\Box x\le\Box y$. Closedness of $f_{i+1}$ now gives
$$
 d_i\le\neg f_{i+1}=\Box\neg f_{i+1}
 \le\Box(z_i\leftrightarrow z).
$$
By the [[modalized-fregean|Modalized Fregean Axiom]] and substitution, $K(z_i)$ and $K(z)$ agree throughout $d_i$. No persistence of the coding graph has been assumed. Since $p\land d_i=p_i$, we obtain
$$
 d_i\le(p\leftrightarrow\neg K(z)).
$$
The right side is the same for every $i$. Joining gives the equivalence throughout $f_\alpha$, which is true. This contradicts $K(z)\leftrightarrow p$ here.
