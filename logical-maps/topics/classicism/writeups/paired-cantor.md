# Paired observations over a Cantor set

In ZFC there is a root at which **Strong Atomicity** and **necessary Weakly Rigid Power** hold
at every relational type. **Necessary Atomicity at $t$**, **necessary Atoms
are self-atoms at $t$** and even unboxed **Barcan at $t$** fail there. The two
failures of necessitation already occur at the same accessible site S.

## The observation spaces

Write K for the full sequence site with natural-number shifts. Put
H₀ = K. Each Hⱼ₊₁ has a current observation and two arrows to Hⱼ,
with all continuations. We specify exits to Hⱼ from S and from the
root R. The root has an arrow to S as well.

We use the following elementary construction repeatedly. To a compact
metrizable zero-dimensional space Z add countably many isolated points
over prescribed points of Z. Concretely retain Z at height zero and put
the new points over their prescribed locations at distinct heights
1, 1/2, 1/3, … . The result is still compact, metrizable and
zero-dimensional. Projection to Z is a continuous retraction. Two new
points over the same location become arbitrarily close outside a finite
list. All function spaces used below as *targets* of continuous maps
are discrete.

### Exits from S

The exits to Hⱼ are indexed by a space Zⱼ. Start with Z₀ the disjoint
union of Cantor space and a singleton. Construct Zⱼ₊₁ by adding isolated
points to Zⱼ. Each point of Zⱼ₊₁ specifies two children in Zⱼ.

* At a retained point z the children are (z,z).
* Choose nested finite clopen partitions of Zⱼ with mesh tending to zero.
  In each cell C choose a representative r(C), retaining that choice in
  the child cell containing it. For every cell C and every child cell D
  in the next partition add two isolated points over r(C), with children
  respectively (r(C),r(D)) and (r(C),r(C)).

The child maps are continuous. Along any infinite sequence of distinct
added points the depths tend to infinity, so the two displayed children
approach each other.

### Exits from R

The root exits to Hⱼ are indexed by Wⱼ containing Zⱼ, the latter
indexing the composites through S. Construct Wⱼ by adding isolated
points to Zⱼ, and write πⱼ for the projection. At every level include
isolated copies over a countable dense subset of Zⱼ, each repeated
infinitely often. Include all isolated points of Zⱼ in this subset.
In particular the added points are dense in Wⱼ. A copy at a positive
level has exactly the two original children, both in the lower Z space.

For W₀ these are all the additions. At level j+1 add also, for each
w in Wⱼ outside Zⱼ, two isolated points over the retained diagonal point
of Zⱼ₊₁ corresponding to z = πⱼ(w). Their children in Wⱼ are
$$
 (w,z)\quad\text{and}\quad (z,z).
$$
Again the maps are continuous, since w and its projection become
arbitrarily close off finite lists. Crucially an added point has at most
one child outside the lower Z space, and every descendant of a Z point
is a Z point.

## Interpretation

Use one individual throughout. At each relational type a current row is
an arbitrary set of local tuples, a bit for the empty tuple. Define the
domains by induction on type.

* K has all sequences of rows, with evaluation at time zero and transport
  by tail shifts. An Hⱼ₊₁ object has a current row and two arbitrary Hⱼ
  objects at this type.
* An S object has a current row and continuous maps from Zⱼ to Hⱼ objects
  at each j, satisfying the displayed child equations. On Z₀ use only
  constant K sequences.
* An R object has an arbitrary current row, an S object, and continuous
  maps from Wⱼ to Hⱼ objects satisfying the child equations and restricting
  to the S maps on Zⱼ. The K sequences at added points of W₀ are arbitrary.

Equivalently, choose the independent current rows at R and S, the level-zero
sequence map and each positive level's current row map continuously, subject
to the level-zero restriction. The full H values are then continuous by
induction on level. In particular an edit of one independent row on a
clopen piece is admissible after recomputing the prescribed children.

Use the specified projections and all composites, identifying successive
child projections with their designated lower indices. Use top relations
and the unique individual for names. Compute each row of a term on the projected assignment, taking sections for application and ranging over all tuples at the observation site for abstraction. The computations commute with projection by composition of the parameter maps.
For closure at a fixed level, finitely many parameter images are locally
constant as *whole* objects. Hence the entire value of any term, including
its extension over all local tuples for an abstraction, is locally
constant too. Shift-fixed parameters at K give shift-fixed results, as
needed on Z₀. Child compatibility follows by evaluating at the same
projected assignments. The rowwise classical clauses, full local
quantification, beta, eta and substitution give H. Current predicates
separate all objects, equality tests every observation, and H-equivalence
gives identical abstracted tables everywhere. This proves C. Necessary
inclusion is inclusion of the rows at all observations.

## Uniformity and Weakly Rigid Power

Use the [common comparison argument](tower-of-paired-observations.html#common-comparison-argument) for the isolated tests. Write E for the current tuples of a weakly rigid F, and call rows exact when they are the direct images of E. At K and each H site it
is exact by arbitrary choice of the individual rows. At S it is exact at
each isolated positive-level observation, by a tester full except for an
offending tuple there. This edit is admitted because the index is clopen.
At R the same reasoning works at all added points and at the current
observation of S. At a level-zero added point one can edit a single
K time. In each case the dependent children repeat exactly the designated
rows, so no original tuple fails this tester.

We now prove that, for each fixed j, the maps sending an index at level j
to the projected tuple in Hⱼ, for **all** tuples in E, are simultaneously
constant on the cells of a single finite clopen partition. The partition
may depend on j and F.

First work on Zⱼ. For the two isolated observations testing C,D at level
j+1, use the points themselves at S. At R use one distinct added copy
of each of them, which has the same children. Either way their current
rows in F agree at all sufficiently large depths, uniformly over C,D.
Indeed the two observation points approach one another uniformly, also
for the added copies, and the row map is continuous from a compact
metric space to a discrete space. Hence by the comparison argument, for each e in E, its projections at r(C) and r(D) coincide as whole
Hⱼ tuples. From some common finite depth onward, these equalities propagate down the partition tree.
The representatives of descendants are dense in each cell at this depth. Continuity
for each e proves simultaneous constancy on that cell.

At R compare also the two added tests for w and z = πⱼ(w). Their rows
agree off a finite list of w by the same compactness argument. Exactness
and the diagonal again show that all e in E have identical projections
at w and z there. Pull the partition back by πⱼ and separate the finitely
many exceptions as singletons. This proves the assertion on Wⱼ.

For every subset B of E, the image prescription h[B] now gives an admitted
relation. Indeed its row maps are continuous by these simultaneous
partitions. At level zero the *sequence* of K images at all times is
constant on each cell, and on Z₀ it is shift-fixed because every projected
tuple is. The S current row at R is the direct image under the arrow to
S. All other child equations follow by composition. The claim about
subsets at H sites and K follows directly from their unrestricted tables.

Thus the common inverse-image lift proves Weakly Rigid Power at every site.

## Atoms and other signs

At R use a singleton tuple at just one independent address. The address
may be the current row of R or S, the current row at an added positive-level
point, or a single time at an added level-zero point. Leave every other
independent row empty. These singletons are strong. In any H subtree
there is at most one path at a given lower level to a point outside Z,
and at K a shift preserves a one-time singleton or deletes it. An S
current singleton has empty exits. Thus each residual is bottom or an
atom. By density of the added points and continuity, every nonzero
relation contains such a singleton. This proves Strong Atomicity at R.

At S take the scalar supported only on the Cantor summand of Z₀ with
K value constantly true there. Every nonzero subscalar corresponds to
a nonempty clopen part of Cantor space, hence splits. In contrast the
scalar supported only on the singleton summand is an atom, since K
values there must be constant. Its K image is true top, split by the
time-zero bit. Thus even scalar Atomicity and Atoms are self-atoms both
fail at S.

For failure of Barcan at t take an added point of W₁ with equal children,
and a local scalar there with unequal children. No original scalar has
that image. The tester full except for omitting it at that point accepts
every original scalar necessarily but fails there.

The current-only truth at each site witnesses Strong Actuality and
Vanishing Actuality. Current-only copies give Inextensible Comprehension
everywhere. A fixed well-order of each site's domain repeated at every
observation of that site gives Modal Well-Ordering. No selection of
representatives at the limit observations is used.

For a related use of pairs of observations with internal rather than continuous rows, see [paired observations over an ultrafilter retraction](paired-ultra.html).

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.
