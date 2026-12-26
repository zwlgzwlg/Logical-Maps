# Dyadic stabilizers over a terminal site

The propositions have two independent truth bits, so both propositional algebras are atomic. To separate relational Atomicity from Weakly Rigid Power, allow a symmetry to move each terminal ultrafilter but force it to fix the individual members of any weakly rigid image.

## The two sites

Let $M$ be the Lebesgue probability algebra, $G$ its measure-preserving automorphism group and $G_n$ the pointwise stabilizer of the level-$n$ dyadic partition. Use only $h:r\to s$ and the identities. At $s$ take the ultrafilters of $M$ together with a fixed point $*$ as individuals. The sole individual at $r$ maps to $*$. Interpret individual names by these points and relational names by top.

At $s$ use full tables, with the induced action of $G$ at every type. At $r$ use any current extension and any terminal extension invariant under some $G_n$. Transport reads the terminal extension. Permuting the entire target domain preserves evaluation with relabelled parameters, including at higher quantifiers. A finite tuple of transported parameters is fixed by some common $G_n$, so every abstract has an admitted terminal row. Its current row is unrestricted. Sections commute with transport and necessary coextension is equality of both rows. This verifies the action interpretation of C.

## The least partition fixing a tuple

For a finite measurable partition $P$, let $G(P)$ fix each of its cells. The subgroups $G(P)$ and $G(Q)$ generate $G(R)$ for the finest common coarsening $R$ of $P,Q$. To see this, make the nonzero intersection cells into a graph, adjacent when they share a $P$- or $Q$-cell. Its connected components give the $R$-cells.

Equal-measure pieces of adjacent cells can be exchanged within one of the two subgroups. Along a simple path, transpositions through auxiliary pieces of the same measure exchange the endpoints and restore the intermediates. Subdivide into finitely many smaller pieces if necessary, using atomlessness and the isomorphism of equal-measure Lebesgue pieces. Thus within each component we can exchange equal-measure pieces in any two cells. Given an $R$-preserving automorphism, correct the images of the intersection cells successively by swapping their excess and deficit, subdividing by intersection cells. The final permutation fixes each intersection cell, so belongs to both subgroups.

For a tuple $a$ fixed by some $G_k$ there is therefore a coarsest finite partition $P(a)$ whose stabilizer fixes it. Minimize the number of cells among qualifying coarsenings of the level-$k$ partition. Taking the finest common coarsening with any competing partition shows that the minimum coarsens the competitor too. The cells of $P(a)$ are unions of dyadic cells. Conjugation gives $P(ga)=gP(a)$, even if this last partition is not dyadic.

## Weakly Rigid Power

Take a weakly rigid relation at $r$ with current extension $E$ and terminal extension $B$ invariant under $G_n$. Persistence gives $h[E]\subseteq B$. For every $l$ the tester with full current row and terminal row $G_l\cdot h[E]$ necessarily accepts every current member. Weak inextensibility therefore gives
$$
 B\subseteq G_l\cdot h[E].
$$
Each tuple of $h[E]$ is individually fixed at some level. Taking $l=0$ gives a coarsest partition $P(b)$ for each $b\in B$. Taking $l=n+1$ shows that each cell of $P(b)$ has dyadic measure of intersection with each level-$(n+1)$ cell. Indeed $b$ is a $G_{n+1}$-translate of a tuple with dyadic partition.

The same holds for $gb$ whenever $g\in G_n$, since $B$ is invariant. If a cell of $P(b)$ split a level-$n$ cell into two positive pieces, a rearrangement within that level-$n$ cell could give it irrational measure of intersection with the first half. The possible measures fill an interval of positive length. This contradiction shows that $G_n$ fixes $b$ individually. The test at $l=n$ now gives $B=h[E]$, with all its tuples fixed by the same $G_n$.

Every current weakly rigid part thus transports to a subset of $B$. Conversely any terminal subset $U$ of $B$ lifts with current extension $E\cap h^{-1}[U]$ and terminal extension $U$. The terminal row is admitted by pointwise fixation. Its exact-image lift is rigid and below the given relation. The power property itself therefore has exact images. For the rigidity of exact images see [hyperfinite retracts](hyperfinite-retracts-of-infinite-sites.html). At the terminal site the assertion is immediate. This proves necessary Weakly Rigid Power.

## Atomicity

The singleton rows of the scalar algebra at $r$ are strong atoms, and $s$ is terminal. But the individual predicate empty currently and containing precisely the ultrafilters terminally has no atom below it. Any nonempty subrow fixed as a set by $G_n$ contains an ultrafilter choosing some level-$n$ cell. Exchanging the halves of that cell gives ultrafilters in the subrow choosing either half. Restriction to the first half is an admitted proper nonempty refinement, using $G_{n+1}$.
