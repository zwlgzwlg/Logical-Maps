# Paired entrances to a Cantor family of exits

Strong Atomicity holds at the root. Weakly Rigid Weak Rigidity and Barcan
hold necessarily. Yet one successor lacks even propositional Atomicity.

Use [[models|action models]] in ZFC. Individual domains are singletons everywhere. For a relation type on a finite tuple, let $E(F)$ denote its current extension on the local tuple domain, including the one possible empty tuple in the nullary case. Arrow maps on tuple domains are componentwise. All choices used to build domains are external.

Call $F$ exact if $E(fF)=f[E(F)]$ for every outgoing arrow $f$, identity included. Exactness persists by composition. It implies weak persistence and weak inextensibility. For the latter, any test necessarily accepting each current member contains their images and thus the entire transported extension. Conversely weak persistence gives the inclusion of all current images into each transported extension. We will get equality for every weakly rigid $F$. We will also have lifts of exact objects along every arrow to exact objects at the source. Thus the local predicate of weak rigidity will itself be exact, which gives necessary Weakly Rigid Weak Rigidity.

## The terminal site and its two predecessors

At a terminal object $o$ use the full finite type hierarchy. At $w$ with one exit $b$ to $o$, take arbitrary pairs of a local extension and a terminal object. Projection to the latter is $b$. Weak rigidity here implies exactness. Otherwise the test formed from the current extension and its exact image at $o$ would violate weak inextensibility. All terminal objects have lifts, including exact lifts obtained from a choice of tuple preimages by induction. The finite domains at $w$ also use the ordinary full hierarchy of such pairs at every order.

Give $v$ one arrow $h_x$ to $o$ for each $x$ in Cantor space $K$.
Use [finite partition symmetry](cantor-cluster-with-finite-exits.html).
An object consists of a current extension and a terminal section.
Homeomorphisms of $K$ relabel the current arguments recursively and
permute exit indices, acting trivially on terminal values. Admit objects
fixed by the stabilizer of some finite clopen partition (each cell
preserved setwise). Homeomorphisms preserve the domains since they
carry partitions to partitions. Evaluation, including quantification,
is equivariant, so a common refinement of parameter partitions supports
the whole abstract. Current singletons with blank terminal rows use the
partition of their tuple. Blank current rows and a constant terminal
section give designated lifts of terminal objects.

The stabilizer is transitive inside each cell. Each nonempty clopen
cell is homeomorphic to Cantor space and its homeomorphisms extend by
identity. Consequently any section is constant on each supporting cell.
More importantly, **the set of images of all current members is also
constant on each cell**. For a relation $V$ at $v$, a homeomorphism
sending $x$ to $x'$ within the cell permutes $E(V)$ and carries $h_x$
to $h_{x'}$. Hence the profile with current extension $E(V)$ and
terminal rows $h_x[E(V)]$ is admitted with the same partition. It
necessarily accepts all current members. For weakly rigid $V$, weak
inextensibility and persistence force equality with this profile.

The scalar true at every exit and false at $v$ has no atom below it,
since every nonempty clopen cell splits. Every terminal relation has
an exact lift at $v$ by taking the union of the haecceities of designated
lifts of its finitely many tuples, using bottom for the empty union.

## One pair per exit

Give the root $r$ an arrow $a$ to $v$ and two arrows $s_x,u_x$ to $w$
per $x\in K$. Impose $bu_x=h_xa$ and leave every $bs_x$ separate.
Take just these arrows and their composites and identities.

A root relation $F$ has arbitrary current extension, a $v$-value $V$
and $w$-values $S_x,U_x$, subject to
$$
 bU_x=h_x V,\qquad S_x=U_x\ \text{for all but finitely many }x.
$$
The first equality holds everywhere. The second compares whole objects,
so the union of the finite exception sets for the parameters works for
each abstraction, even on fresh arguments at $w$. The projections respect
composition, and the first equality follows for terms by the common
composite. This gives the ordinary action semantics at all types.
Distinct tables are separated by an observation and a local tuple.
Use top for relational names.

## Strong atomicity and exact images

The isolated rows are the identity, $a$, each $s_x,u_x$ and each
$bs_x$. A single tuple at such a row with everything else empty is
admitted, using at most one exceptional pair. These are strong atoms
since after any arrow a singleton of this kind is still a singleton
or blank. If an occupied tuple occurs at $h_xa$, it occurs throughout
a clopen cell of indices. Choose $x'$ there outside the exceptional
pairs. That tuple occurs also at $bs_{x'}$. Hence every nonzero relation
at the root contains a strong atom.

For weakly rigid $F$ we have exact images at the isolated rows. Otherwise
the complement of a missing singleton contradicts weak inextensibility.
In particular $E(V)=a[E(F)]$. At every nonexceptional $x$, exactness in
the isolated rows gives
$$
 E(h_xV)=E(bS_x)=b[E(S_x)]=b[E(U_x)]=bu_x[E(F)]=h_x[E(V)].
$$
Both ends are constant on each cell of a supporting partition of $V$.
Every cell contains a nonexceptional point. This proves exactness on
all remaining rows, and so at all four sites.

## Lifting exact relations

All objects lift along $a$, $s$, $u$ and the terminal arrows. For $a$ use any $V$ and equal $w$ components lifting $h_x V$. For $s$ or $u$ prescribe the desired $w$ component at the given index, take $V$ a designated lift of its $b$-image and use that $w$ component everywhere. The following constructions give exact lifts. Use the unique individual for any argument of individual type.

* For exact $V$ at $v$, lift each $m$ in $E(V)$ to a root tuple with $a$-image $m$ and identical $w$ components at each $x$ given by some choice of $b$-preimages of $h_x m$. This is allowed for the individual tuple components by the root definition. Use precisely these tuples as current extension of a new relation, prescribe $V$, and give its $w$ components the current images of the chosen tuples and terminal rows $h_x V$. The resulting object is exact since $V$ is.
* For exact $L$ at $w$, lift each $z$ in $E(L)$ to a root tuple whose $w$ components are all $z$ and whose $v$ component is the designated lift of $bz$. Use these root tuples for the extension and $L$ at every $w$ entrance. Give the $v$ component the finite union of haecceities of those designated tuples. It has precisely the intended extension and constant terminal image $bL$. This yields an exact lift along every $s$ and $u$.
* Terminal lifts compose. The constructions work also for the empty tuple, whose sole value is fixed.

The image of the weakly rigid relations under each arrow therefore consists
of all weakly rigid relations at its target. One inclusion uses persistence
of exactness and the other uses exact lifts. The predicate of weak rigidity
is itself exact at every site and hence weakly rigid. In addition all domain maps are onto, giving necessary Barcan. The failure of Atomicity at $v$ proves the failure of necessary propositional Atomicity.

## Further consequences of the same rows

Each site isolates its identity by a scalar singleton, proving necessary
Strong Actuality. At $v$ a nonzero relation with empty current extension
contains a subrelation supported on one terminal tuple throughout a
nonempty clopen cell. Wherever instantiated this is a singleton at the
terminal. Together with the current singletons and the strong atoms
at the other sites this gives necessary Self-Atomicity at every type.

Choose distinct $x_n\in K$. The root singletons at $bs_{x_n}$ form
a countable family. Arbitrary current extensions give the indexing
graph on the Frege numerals at $t$, distinct by the finite sets of
root propositions of each size. Any least upper bound must be empty
at the other isolated rows, by their complementary singletons. In
particular it vanishes at every $bs_x$ outside the sequence. Its
central terminal bit is therefore false on a dense set, since it agrees
with that bit off finitely many indices and no nonempty clopen set is
countable. Continuity makes the central bit everywhere false. Then
the infinitely many required true bits at $bs_{x_n}$ contradict the
finite-exception condition. This refutes Countable Boolean Completeness
already at $t$.
