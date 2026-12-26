# Homogeneous priorities with paired and unpaired individuals

OpenAI Codex, prompted by Daniel Kodsi, 25 December 2026.

In ZFC there is one model of C with necessary Boolean Completeness at
$t$, necessary Finite Weak Rigidity at every relational type, and an
infinite inextensible property of individuals. We combine
[[homogeneous-priority-tables]] with
[the ordinary priority model on paired and unpaired individuals](paired-and-unpaired-priorities.html).
The extra requirement that the rows respect target permutations makes
each scalar row with a fixed finite pin range over only finitely many
possibilities.

## Tables and C

Take the countable individual domain $D$ of the latter construction,
with infinitely many disjoint pairs, infinitely many unpaired points
$E$, and $s\in E$. Write $x\sim y$ for distinct mates. Use the monoid
$M$ of all selfmaps $h$ of $D$ fixing $s$ and satisfying
$$h(x)\sim h(y)\ \Longrightarrow\ x\sim y.$$
Let $\Gamma$ be the group of permutations fixing $s$ and preserving
the partition into pairs and unpaired points. Write $gh=g\circ h$.

As in *Homogeneous priority tables*, use
$I=\omega_1\times\mathbb Q$ in lexicographic order and a free
ultrafilter $\mathcal U$ on $\omega$. Every countable subset of $I$
has a strict upper bound and bounded initial segments are countable.
The order automorphisms fixing the initial segment through $c$ act
transitively above $c$, by homogeneity inside bounded open intervals.
Call this subgroup $G_c$. Priority support means invariance under some
$G_c$. Order automorphisms act on priority indices and on the arguments
in extensions, fixing individuals and ordinary maps.

At each relational type, with lower argument product $A$ already
constructed, a raw row $p(w,h)$ is a subset of $A$, with
$w=\epsilon$ or $(i,n)\in I\times\omega$ and $h\in M$. Use the
singleton product for propositions. Impose the following conditions.

1. One finite pin $S\subset D$ determines the entire dependence on $h$.
   Maps agreeing on $S$ give the same rows for every $w$.
2. $p(w,\gamma h)=\gamma[p(w,h)]$ for $\gamma\in\Gamma$, where
   permutations act by transport on the lower arguments.
3. Each entry has priority support. For all $i$ above one cutoff and
   all $n,h$, $p((i,n),h)=p(\epsilon,h)$.

For a fixed pin the restrictions $h|S$ have only finitely many orbits
under postcomposition by $\Gamma$. The equality, mate and unpaired
patterns and occurrences of $s$ determine the orbit, by extending a
finite isomorphism of the occupied blocks. Consequently the whole raw
table has priority support. Take a common bound for the cutoff and
the supports at finitely many orbit representatives in each of the
countably many relevant rows. Ordinary permutations commute with the
priority action.

Use exact equality at $\epsilon$ and equality for $\mathcal U$-almost
all $n$ at each $i$, in both cases simultaneously for every $h$ and
on whole extension sets. Read the current extension at $(\epsilon,1)$.
Ordinary transport by $g$ replaces $h$ by $hg$, so it takes a pin $S$
to $g[S]$. It preserves the three conditions and acts on classes.
A priority shift $H_{i,n}$ prefixes $(i,n)$, reducing by keeping the
first occurrence of the least priority. Individuals ignore priority
shifts and move by the ordinary map. These shifts commute. The
priority shift is on representatives. For equivalent representatives
the shifted classes agree for almost all $n$ at each $i$, uniformly
in the ordinary maps, by the residual calculation of *Homogeneous
priority tables*.

Here are the changes in its verification of C. Evaluate each extension
at the shifted assignment of classes, using all local arguments for
abstraction. Common finite pins and cutoff bounds suffice for a
finite assignment, since agreement on a pin is preserved under all
postcompositions. Target equivariance holds by induction: the
assignment at $(w,\gamma h)$ is the $\gamma$-transport of that at
$(w,h)$ and $\gamma$ acts bijectively on every domain. The same
argument gives priority equivariance under order automorphisms and
support of the output entries. Representative changes preserve the
entire shifted parameter tuple on a common large set of columns at
each $i$, simultaneously in $h$, independently of bound arguments.
The same prefix and composition calculations therefore give
substitution and conversion. Use $s$ and top as signature constants.

Every current field $U$ with priority support and fixed setwise by
the permutations fixing some finite $S$ is available. At every $w$
put $\gamma[U]$ at $h$ if $h|S=\gamma|S$ for some $\gamma\in\Gamma$,
and the empty set otherwise. This is well defined by the stabilizer
condition. It includes singleton tests, since a pin of an entity
makes it fixed by permutations fixing that pin. These facts verify H.
H-equivalent bodies give identical rows on every shifted assignment,
giving Logical Equivalence. Every true closed sentence is necessary
because all signature constants are uniform. Finiteness is ordinary
finiteness: finite deletions and adjunctions are admitted, and the
standard Frege iterates form an invariant current inductive field.

## Propositional joins

For a scalar with pin $T$, each function $h\mapsto p((i,n),h)$ is
constant on the finitely many target orbits of restrictions to $T$.
Thus at each $i$ the ultrafilter selects one **whole function** $p_i$
of $h$, attained on a large set of $n$. Write $p_\epsilon$ for the
initial function. Order is pointwise in all these functions, and the
tail equals $p_\epsilon$.

Let $L$ be an admitted current field of propositions. Fix a pin $S$
for its predicate, enlarged to contain $s$ and closed under mates.
Then $L$ is invariant under permutations in $\Gamma$ fixing $S$
pointwise. Take $c$ such that $G_c$ fixes $L$. Set
$$
 J_i(h)=1\quad\Longleftrightarrow\quad
 \exists p\in L\ \exists g\in M\,
 (g|S=h|S\land p_i(g)=1).
$$
These functions are pinned by $S$ and invariant under target
permutations by applying the same permutation to $g$. Transitivity
above $c$ makes them constant there as functions of $h$. Use their
tail for $J_\epsilon$ and repeat $J_i$ in every column at $i$. This
is an admitted upper bound, including at $\epsilon$ by each member's
stabilization.

For leastness let $Z$ be an upper bound with pin $B$, and suppose
$J_i(h)=1$ as witnessed by $p,g$. Take a pin $T$ of $p$, enlarging
$T$ and $B$ to contain $S$. Choose an involution $\sigma\in\Gamma$ fixing $S$
pointwise and exchanging the blocks meeting $T\setminus S$ with fresh
blocks of the same sizes disjoint from $T\cup B$. Then
$\sigma[T]\cap B=S$. There is $f\in M$ agreeing with $h$ on $B$ and
satisfying
$$
                 f\sigma|T=\tau g|T
$$
for some $\tau\in\Gamma$ fixing $h[S]=g[S]$ pointwise. Indeed no
point outside $S$ can be sent by either map to the mate of an image
of $S$, by reflection of mates and closure of $S$. Thus every image
in $g[T]\setminus h[S]$ occupies a block disjoint from $h[S]$.
Move these blocks by $\tau$ to fresh blocks disjoint from $h[B]$.
The two prescriptions for $f$ now agree on $S$ and introduce no
forbidden cross-pair. Assign $s$ elsewhere.

Since $\sigma p\in L$, we get
$$
 Z_i(h)=Z_i(f)\ \ge\ (\sigma p)_i(f)
       =p_i(f\sigma)=p_i(g)=1.
$$
Stabilization gives leastness also at $\epsilon$. Complements give
the greatest lower bounds in the stated Boolean Completeness scheme.

## An infinite inextensible property

Give $F$ the extension $E$ at every row. This is target equivariant.
If a tester necessarily accepts each of its current members, take
$x\in E$ off its pin and distinct from $s$. At $\epsilon$ and at
almost every column of each priority the tester accepts $h(x)$ for
all $h$ simultaneously. There change $h(x)$ alone to any given
unpaired point. The tester row is unchanged and the modified map is
allowed. This proves inclusion. Since all shifts fix $F$, weak
inextensibility holds necessarily. Its field is infinite.

## Finite Weak Rigidity

Let $P$ be weakly rigid, with current field $U$ and pin $S$ closed
under mates and containing $s$. Every $g$ fixing $S$ maps $U$ into
$U$ by weak persistence. We show that such maps actually fix each
member, adapting Section 4 of *Paired and unpaired priorities*.

Write $d_b$ for deletion of $b$ to $s$, fixing all other points.
For paired $b\notin S$ choose $z\in E\setminus S$. Use the tester
which, when $h(z)$ is paired with $m$, accepts just the tuples fixed
by $d_m$, and otherwise accepts everything. This is independent of
priority, pinned by $z$ and target equivariant since the deletions
conjugate under permutations. All transported tuples pass because
$d_m h=h$ in the tested case. Hence $P$ is included in the tester.
Use the map fixing $S$ and sending $z$ to the mate of $b$, with all
other points outside $S$ sent to $s$. At the empty row this shows
$d_b y=y$ for every $y\in U$.

For unpaired $x\notin S$ take a pin of $y$ enlarged by $S,x$. Send
$x$ to a fresh paired $b$, fix the remaining pin and send all other
points to $s$, calling the resulting map $f$. Since $fy\in U$ the
paired case gives $fy=d_b fy=d_x y$. Changing just $b$ back to $x$
gives $y=d_x y$. Deleting the finitely many extra pins of any tuple
therefore shows that the map fixing $S$ and sending all other points
to $s$ fixes that tuple in $U$. Applying this map to its representatives
gives representatives pinned by $S$.

If $U$ is infinite take distinct $b_n\in U$ and priorities $j<i$
above the cutoffs of $P$ and of representatives of all the $b_n$.
Use a tester full except at $(i,n)$, where it omits $\gamma b_n$
at $h$ when $h|S=\gamma|S$ for some $\gamma\in\Gamma$. Each $b_n$
is fixed by the stabilizer of $S$, so this prescription is well
defined. It is target equivariant, pinned by $S$, and countably many
priority supports admit a common bound.

For any fixed member take representatives $a$ pinned by $S$. A miss
in column $n$ requires $H_{i,n}a=b_n$ in tuple classes, since at
the tested $h$ its shifted value is exactly $\gamma H_{i,n}a$.
After a shift of priority $j$ the equality gives $H_{j,m}a=b_n$
for almost every $m$, by least-priority reduction and the cutoffs.
Thus two distinct columns cannot both give a miss. Each member passes
necessarily, yet inclusion fails in every column at $i$ at the
identity. This contradiction proves Finite Weak Rigidity. Both this
scheme and Boolean Completeness at $t$ hold necessarily by uniformity
of closed sentences.
