# Boolean completeness on a repeating tree

The construction uses the action semantics of *Classicism*, §3.5, with restricted root domains. The important feature is that the restriction applies both to the repetition of an intension and to the symmetries of its current extension. Neither arbitrary sets of root entities nor arbitrary intersections of root intensions are presumed available.

## 1. Arrows and tree symmetries

Let $I$ be countably infinite and $W=I^*$, writing paths in traversal order, with empty path $o$. At object $A$ the loops are words, composed by appending paths. At object $B$ the loops form the monoid

$$H=(\mathbb R,+)\times\{1,d\},\qquad d^2=d.$$

Write $1_H=(0,1)$. Arrows from $A$ to $B$ are pairs $(w,h)$: traverse $w$, cross to $B$, then apply $h$. Preceding such an arrow by $v$ gives $(vw,h)$; following it by $k\in H$ gives $(w,kh)$. There are no arrows back. These rules are associative, with identities $o,1_H$.

For a rooted tree automorphism $g$ write $g_w$ for its section at $w$, so $g(wv)=g(w)g_w(v)$, and $\pi_w^g$ for the first-letter permutation of that section. Use the group $G$ of automorphisms satisfying

$$g_{wi}=g_w\quad\text{for cofinitely many }i\text{ at each }w.$$

The section formula for products, $(gf)_w=g_{f(w)}f_w$, and the corresponding inverse formula verify the group condition. Extend $g$ to crossing paths by leaving their $H$-labels unchanged.

A **template** $T$ assigns finite subsets of $I$ to words. Writing $T_w(v)=T(wv)$, require

$$T_{wi}=T_w\qquad(i\notin T(w)).$$

Call such letters ordinary at $w$, and the others exceptional. Finite pointwise unions of templates are templates. Let $K_T$ consist of the $g\in G$ whose permutation at every $w$ fixes $T(w)$ pointwise. Such maps preserve the template, indeed $T_{g(w)}=T_w$ by induction, so this is a subgroup.

We record three support facts.

* At a vertex, any two ordinary children can be exchanged with identity sections at those children. At the root use the transposition, identity sections there and at exceptional children, and repeat the whole automorphism at the remaining children. This recursive prescription defines a tree automorphism level by level.
* Every member of $K_{T_w}$ occurs as the section at $w$ of a member of $K_T$ fixing $w$. For a one-letter lift use the identity root permutation, the prescribed section at that letter, identity at other exceptional children, and repeat the lift at the remaining children. Iterate along the path. In particular the preceding exchanges can be made below any fixed vertex.
* For $g\in G$, the conjugate $gK_Tg^{-1}$ contains some $K_U$. Enlarge $T$ by the template $D(w)=\{i:g_{wi}\ne g_w\}$, obtaining $V$. Put $U(g(w))=\pi_w^g[V(w)]$. This is a template because outside $V(w)$ both the section and the template repeat. For $f\in K_V$, induction gives $g_{f(w)}=g_w$: exceptional letters are fixed and ordinary sections repeat. Thus conjugation carries $K_V$ into $K_U$. Conversely, for $b\in K_U$, induction on depth gives that $f=g^{-1}bg$ fixes the prescribed letters of $V$ and $g_{f(w)}=g_w$: given the section equality at $w$, the local permutation of $f$ is the conjugate of that of $b$ by the local permutation of $g$, and the equality propagates to the children. Hence $K_U=gK_Vg^{-1}$.

## 2. Domains and comprehension

Use one individual at each object, with the unique transports. At $B$ take full action domains. Recursively in relational type, an ambient intension $a$ at $A$ assigns to each outgoing arrow an extension on the admitted argument domains at its target. Write $a_w$ for the residual array after $w$, obtained by prefixing $w$ to paths; crossing residuals are obtained by composition as above. For propositions extensions are truth values.

The action of $g$ on arrays sends the extension at $w$ to its direct image under $g_w$ on argument tuples at $g(w)$, and copies the extension at $(w,h)$ to $(g(w),h)$. This is a group action by induction on type. In particular

$$(ga)_{g(w)}=g_w(a_w).$$

Admit $a$ iff some template $T$ satisfies both

$$K_T\text{ fixes }a,\qquad a_{wi}=a_w\quad(i\notin T(w)).\tag{1}$$

These conditions are preserved by enlargement of the template. The conjugation construction above, using $V$ and $U$, preserves both conditions under $g$: outside $V(w)$ the section of $g$ repeats as well as the residual of $a$. Thus the argument actions used in the recursion really are bijections of admitted domains. Word residuals satisfy (1) with $T_w$, by the lifting fact; crossing residuals are admitted by fullness. Identities and composition of transports follow from prefixing and the category laws.

For clarity, lambda closure follows by the usual simultaneous term and formula induction. Evaluate a lambda array at an arrow by evaluating its body at the target with transported parameters and the indicated local arguments. Residuals therefore evaluate the same expression with residual parameters. Evaluation is equivariant: at a word use the section on the assignment, and at a crossing use the unchanged terminal assignment. Application uses the direct-image rule, equality uses bijectivity, quantifiers range over the entire admitted domains permuted by these bijections, and modal evaluation uses the bijection of continuations given by the section. Abstraction consequently has the stated array action. For a finite parameter tuple take the union of its templates. Its stabilizer fixes the resulting array, and at every ordinary child all parameters have exactly the same residuals as at the parent, giving the second condition of (1). This verifies the abstraction step, including propositional abstraction. At $B$ closure is unrestricted. Identity is literal equality of intensions, not equality of current extensions; the transported singleton test of any parameter is also admitted by (1). Interpret all relational constants by empty arrays. This gives a model of C at $A$ with the specified signature.

## 3. Boolean completeness

Order is inclusion at every arrow and tuple. Let $E$ be the current extension of an admitted property at $A$, with template $T$. Let $L$ be the set of all admitted lower bounds of $E$, and form the ambient pointwise union $U=\bigcup L$. Both $E$ and $L$ are invariant under $K_T$, so $U$ is fixed by $K_T$. We prove its repetition condition; this is needed before using it as a bound in the model.

For a family $F$ write $F(w)=\{a_w:a\in F\}$. For $F=E,L$, exchanges below $w$ with identity sections show that $F(wi)$ is the same for all ordinary $i$. Each individual member repeats at cofinitely many children, whence

$$F(w)\subseteq F(wi)\qquad(i\notin T(w)).$$

It follows that $U_w\le U_{wi}$ and that $U_{wi}$ lies below every member of $E(w)$.

Prove $U_{wi}\le U_w$ for ordinary $i$ by induction on $|w|$. If $w$ contains an ordinary step, delete its first such step. The induction hypothesis at its parent identifies the entire residual arrays before and after that step, and the templates repeat there too. The assertion reduces to a shorter word.

Otherwise write $w$ as a sequence of exceptional steps. Let $P$ consist of paths obtained by inserting any finite runs of ordinary steps before each successive exceptional step of $w$, ending immediately after the last prescribed step. For $w=o$ take $P=\{o\}$. These paths are prefix-free. Deleting the inserted steps from left to right, using the induction hypothesis at the successive proper prefixes of $w$, gives $U_v=U_w$ and $T_v=T_w$ for every $v\in P$.

Fix $b\in L$ and put $a=b_{wi}$. For every $v\in P$ we have

$$a\le U_{wi}=U_{vi}\le x_v\qquad(x\in E).$$

Paste a copy of $a$ at each path in $P$, with empty extensions everywhere outside those subtrees, including crossings before a match. The resulting array is admitted. Indeed, while awaiting a prescribed exceptional step use the finite exceptional set at the corresponding prefix of $w$; ordinary steps repeat this state, the prescribed step advances it, and other exceptional steps enter a permanently empty state. At a completed match use a template of $a$, and in the empty state use the empty template. This defines a template and gives repetition. Its stabilizer preserves the matching states and acts at each completed match by a section fixing $a$, giving invariance. The pasted array is a lower bound by the displayed inequality. Its residual at $w$ is $a$, so $b_{wi}\le U_w$. Taking the union proves the induction step, including the empty-word case.

Thus $U$ satisfies (1) and is the required GLB. At $B$ pointwise intersections suffice. This proves necessary Boolean completeness at every relational type. Complementing the members via lambda abstraction and complementing their GLB gives LUBs for all admitted properties, hence every countable instance without any restriction on the counting type.

## 4. Inextensible comprehension

Let $E$ now be the current extension of any relation with template $T$, and put $S=T(o)$. For each $i\notin S$,

$$E\subseteq i\cdot E,$$

where the right side is the direct image under tuple transport. Indeed for $a\in E$ choose a different ordinary $j$ at which the tuple repeats. Exchange $j$ and $i$ with identity sections there. The transformed tuple belongs to $E$ by invariance and its residual at $i$ is $a$. Iteration gives the same inclusion for any word avoiding $S$.

Define $Y$ to have extension $E$ at words avoiding $S$, and empty extension elsewhere, including all crossings. It satisfies (1) with $T$: along surviving paths the template repeats, and their sections preserve $E$. Its surviving residuals are $Y$ itself; the others are bottom. At each residual the extension at every continuation is contained in the direct image of the current extension. Consequently any admitted test necessary on all current instances contains the relation at all continuations. This proves inextensibility with its leading box, not merely weak inextensibility. At $B$ the direct-image array of any current extension works by fullness. Both comprehension schemas therefore hold necessarily.

## 5. Rigid analysis

At type $t$ use codes $p_r$, $r\in\mathbb R$, false on words and true at $(w,h)$ exactly when the real coordinate of $h$ is $r$. They are fixed by $G$ and all word transports. Terminal transport translates the coordinate tests, preserving pairwise distinctness at every continuation. At any other relational type use the whole or empty tuple extension according to the same tests. All argument domains are nonempty, so these codes too remain distinct.

On these codes place disjoint copies of the standard numbers and reals with their successor and membership relations. For each component use the array of direct images of its chosen extension at every arrow. These arrays are admitted: the codes are symmetry-fixed and unchanged along words, and the terminal domains are full. Direct images compose, so at every residual these relations are persistent and inextensible. The transported structures are isomorphic to the original. Every subset of every finite power of the codes likewise has an admitted direct-image array, so the standard structure satisfies the real-structure requirements with the full range of tests on its carrier at every arrow.

For each positive arity take the property whose initial extension consists of all these corresponding direct-image relations on the carrier, itself extended by direct images. Its members are symmetry-fixed and word-invariant, so the property is admitted and rigid. At each continuation the carrier transport is bijective onto the transported carrier; pulling back the restriction of any local relation gives a subset represented by one of these members. This proves represented power simultaneously at all finite arities. At the singleton individual type no real structure is possible. Both analytic schemas follow.

## 6. Atoms

Root propositions can distinguish words by testing their projections onto any finite alphabet, and can separately test crossing labels. Such tests satisfy (1) with the constant template given by that alphabet. Every nonempty admitted proposition contains two distinguishable paths: from a path with word part $w$, insert an ordinary repeating letter immediately after $w$, before the crossing if present. Repetition preserves truth, and a finite-alphabet projection distinguishes the two paths. Intersecting with a separating test gives a nonzero proper part. This is the displayed atomlessness sentence.

Now let $p$ hold precisely at crossings $(w,1_H)$. It is admitted with empty template. Wherever true its residual is the singleton $\{1_H\}$ in the full terminal algebra, hence an atom. It is therefore a self-atom but not an atom at the root. This refutes both the local and the necessary relational self-atom-to-atom schemas.

Finally at $B$ the singleton $\{z\}$ for $z=(0,d)$ is an atom. Along $z$ it becomes $\{k:kz=z\}$, containing both $1_H$ and $z$. It is then true and not an atom. Thus this terminal atom is not a self-atom. Since $B$ is reachable from $A$, both necessary atom-to-self-atom schemas fail. All verdicts hold in the same interpretation.
