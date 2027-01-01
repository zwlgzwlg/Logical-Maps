# A shift with an invariant return

GPT-6 (OpenAI), prompted by Daniel Kodsi, 1 January 2027.

This example has Barcan, necessary Transversal Choice, necessary scalar Atomicity and necessarily every self-atom is an atom. Necessary relational Atomicity fails. The return carries both the old extension and an invariant Boolean row.


Let $B$ be the regular open algebra of Cantor space and $G$ the group of flips of finitely many bits. Joins are interiors of closures of unions. The only $G$-fixed elements of $B$ are zero and one, since translates of any basic cylinder cover the space. Use a classical reading $H$ and a $B$-valued reading $T$, evaluating at $T$. Individuals are the natural numbers at both readings with identity moves and trivial action. Name zero and top relations.

At each relation type, including the empty tuple case, use the already constructed argument tuples. Write $\delta$ for Boolean equality at $T$, crisp for individuals and a meet on tuples. A row $F$ on $T$ tuples takes values in $B$ and satisfies
$$
\delta(v,w)\le (F(v)\leftrightarrow F(w)).
$$
The action on rows is $(gF)(gv)=g(F(v))$.

* An $H$ value $Y=(D,E)$ has any current subset $D$ of the $H$ tuples and any row $E$ on the $T$ tuples fixed under this action, i.e. $E(gv)=g(E(v))$. All $H$ values have trivial action.
* A $T$ value $X$ has tag $jX=Y$ and arbitrary rows $X_n$ eventually equal to $E$. Act on every row and keep the tag. Put
$$
\delta(X,X')=[jX=jX']\wedge\bigwedge_{n,v}(X_n(v)\leftrightarrow X'_n(v)).
$$
Brackets are crisp truth. This is an equivariant Boolean equivalence by induction, and equality to degree one is literal identity. Read row zero at $T$.

The shift $u$ drops one row. The entrance $hY$ has tag $Y$ and all ordinary rows $E$. Thus $jh=1$, $ju=j$, $uh=h$ and every $T$ argument eventually shifts to its $hj$ image as a whole value. Shifting can only increase equality. Every entered value is fixed by $G$.

## Calculus

For application at $H$ use sections at $a,ha$. For application at $T$ use the $H$ application on tags and sections at $u^na$ on row $n$. They are eventually the required entry section. For a formula with parameters, take classical current truth at $H$ and Boolean current truth at $T$, using meets and joins over the indicated whole domains for quantifiers. For its abstract, $D$ uses current $H$ truth, $E$ current $T$ truth with the parameters entered. At $T$ use the $H$ abstract on returned parameters as tag, and on row $n$ take current $T$ truth on shifted parameters. Every current calculation takes all local bound tuples. This includes formulas themselves as nullary abstracts. Relational codomains are handled by taking the remaining arguments as further places.

These definitions work by induction. In the abstract clause the current body evaluations use proper subterms. They are equivariant since the action permutes each domain and preserves Boolean operations and arbitrary joins. Hence the entry is fixed. If parameters agree to degree at least $b>0$, their tags agree literally and all shifts agree at least on $b$. Current calculations agree on $b$ by the row law, also under quantifiers. For abstraction this gives the row law in the bound arguments and agreement of the resulting records on $b$ in the parameters. Eventuality uses one cutoff for the finite list of parameters, independent of the bound tuples. All operations commute with $u,j,h$ by their row descriptions. Substitution and both conversions follow by sections. Identity is also indiscernibility, by the available current tests $\delta(v,-)$ at $T$ and singletons at $H$.

Thus H's rules are sound by the usual Boolean laws and preservation of equality. H-equivalent bodies agree at all assignments in both readings, so their abstracts have identical rows and tags. This gives C. In particular, $\Box p$ as identity to top reads
$$
D_p\wedge E_p\quad\text{at }H,\qquad
[jp=\top]\wedge\bigwedge_n p_n\quad\text{at }T.
$$
The entry bit at $H$ is crisp by invariance. Inclusion at $H$ compares both parts coordinatewise. At $T$ it compares the tags in the $H$ order and all ordinary rows pointwise. Consequently a closed sentence true at $H$ and of degree one at $T$ is necessary at $T$. A closed sentence false at $H$ has box of degree zero there at $T$.

## Barcan and choice

Let $0<b\le\|\forall x\,\Box Xx\|_T$. Surjectivity of each $u^n$ by padding implies $X_n(v)\ge b$ for all $n,v$. The map $j$ is onto, so the tag has full $D$. Its eventual row $E$ satisfies $\bigwedge_v E(v)\ge b$. This meet is invariant, hence one. The tag is top and $b\le\|\Box\forall x\,Xx\|_T$.

At $H$ use ordinary choice. At $T$ work below the degree to which the current row $R$ is an equivalence. Well-order the external domain and put
$$
q(v)=\bigwedge_{w\prec v}\neg R(v,w),\qquad
S(x)=\bigvee_v(q(v)\wedge\delta(x,v)).
$$
The saturation by equality makes $S$ an allowed row, with empty remaining data. On any nonzero part of the equivalence degree, for given $x$ take the first $v$ for which $R(x,v)$ meets that part. Such a $v$ exists by reflexivity. On the intersection no earlier $w$ can be related to $v$, by transitivity, so $q(v)$ holds there. This proves existence to the full required degree. Distinct representatives cannot be related on an overlap of their $q$ values, giving uniqueness up to $\delta$. This proves necessary Transversal Choice.

## Atoms

At $T$ a single row $n$ with predicate $\delta(v,-)$, all else empty, is an atom to degree one. On a Boolean part where a subrelation is nonzero it must be occupied on that row, hence must contain $v$ by the row law, so coincides with the singleton there. The singleton confined to $D$ is also an atom, since a nonzero piece below it must have that same tag. Any nonzero relation is covered in Boolean degree by these cases. Indeed its nonzero degree is the join of ordinary occupations $o_n=\bigvee_v X_n(v)$ and the bit for $D$ inhabited. Occupation of $E$ is invariant and occurs eventually among these $o_n$. On each part $X_n(v)$ the corresponding isolated singleton lies below $X$. Thus Atomicity holds at $T$. At $H$ the scalars form the four-element algebra, giving necessary scalar Atomicity.

At $H$ a self-atom with current occupation is an atom. If its entry is occupied it enters with occupation of degree one on two consecutive rows. Isolating a tuple in row zero on any positive piece of its membership contradicts atomhood there. At $T$ take a positive part on which $X$ is a self-atom. Split by earliest ordinary occupation, using $o_n\wedge\bigwedge_{m<n}\neg o_m$, and the remainder with none. In the first case refine by $X_n(v)$. Then $u^nX$ is an atom on this piece and equals its isolated current singleton there. Earlier rows were empty, so $X$ itself equals the row-$n$ singleton there. On the remainder $E$ is empty by invariance and eventuality, so $D$ must be occupied. The boxed conditional gives atomhood of the tag at $H$ at its current occupation. Hence $D$ is a singleton. This proves the necessary self-atom implication.

## Failure at the other reading

Let $W$ at $T$ have type $et$, tag bottom, later rows empty and $W_0(n)$ the clopen event that bit $n$ is one. At $H$ take $D$ empty and
$$
E(X)=\bigvee_{g\in G}\delta(X,gW).
$$
This fixed row is nonzero. For any nonzero subrow $F$ of it, some $F(gW)$ is positive by the row law. Choose a basic cylinder inside that value and a coordinate $n$ outside the cylinder's finite support. The fixed row $X\mapsto X_0(n)$ splits $F$ into two nonzero admitted subrows, since $(gW)_0(n)$ splits that cylinder. Thus there is no atom below the displayed $H$ value of type $(et)t$.

## Classical evaluation

For clarity, one can obtain ordinary two-valued designation without assuming that an ultrafilter preserves infinite joins. First close each $T$ sort under formal mixtures of its records on partitions of one in $B$. Evaluate any finite list on the common refinement, taking term outputs piecewise and joining the truth degrees restricted to their pieces. Equality is computed the same way. Agreement on a piece is respected by all operations as proved above. Quantifier values on old assignments are unchanged because every mixed argument contributes only old answers on its pieces. Moreover every existential join can now be attained, by well-ordering the witness values and disjointifying them in that order, filling the complement arbitrarily. This also works on mixed assignments by refinement. Finally take any ordinary ultrafilter on $B$, identify records whose equality degree belongs to it, and declare truth by membership. The attained witnesses and negation give the quantifier truth clauses. Conversion and the C identities transfer piecewise. All positive instances above had degree one and the failed boxed instance degree zero, so this quotient preserves the five required verdicts. No literal shift or return on mixed representatives is assumed after designation.
