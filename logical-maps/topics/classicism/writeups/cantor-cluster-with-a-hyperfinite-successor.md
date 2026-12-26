# A Cantor cluster with a hyperfinite successor

We use two clusters with every site in the first seeing every site
in the second. The second is an ultraproduct of finite clusters.
There are enough symmetries to split each nonempty relation coming
from the first cluster, although the second treats its propositions
as finite in number.

## The second cluster

For $n\ge 1$ take the full S5 cluster on $W_n=2^n$, the binary strings of
length $n$, with a singleton individual domain. At each relational type
use all tables assigning an extension to each site. The domains are
constant throughout this cluster and all transports are identities.
Relational constants denote top. Take the many-sorted ultraproduct
along a nonprincipal ultrafilter on the positive integers, including
the world sort and the application relations at worlds. Write $W$
for the world sort and $D_\sigma$ for each entity sort.

Use all arrows within $W$ and identity transport. Formula evaluation
is componentwise modulo the ultrafilter. Indeed the application,
Boolean and quantifier clauses are the first-order clauses on the
sorts, and each abstraction is interpreted by the sequence of its
table values in the factors. The corresponding extension identities
transfer by Łoś's theorem. Two distinct relations differ at some
world on some tuple, again by transfer. Thus the resulting domains
satisfy the action-model clauses, without requiring external fullness.
In particular Potential Infinity at type $t$ fails throughout $W$.
In each factor the Frege number one past the number of propositions
is a finite cardinality with no instance anywhere. Equivalently one
can take the ultraproduct of these particular witnesses.

For $m\ge0$ partition $W$ by the first $m$ bits, ignoring $n<m$
in the factors. Each such cylinder admits two nonempty subcylinders
at the next level. Let $G_m$ consist of the permutations induced by
sequences of permutations of the $W_n$ preserving each length-$m$
cylinder for almost all $n$. They act at every type by the induced
table action and commute with the semantics. The group acts
transitively within each length-$m$ cylinder by choosing exchanges
in the factors. The groups decrease with $m$. An entity fixed by
$G_m$ therefore has its set of worlds of instantiation a union of
length-$m$ cylinders. This applies even when its arguments themselves
are moved. Such an entity may be restricted to a subcylinder of
length $m+1$, with empty extensions elsewhere. This is a componentwise
table operation in the finite factors and gives an entity fixed by
$G_{m+1}$.

## The first cluster and transfers

Let the first cluster be $K=2^\omega$ with all arrows between its
points, identity transport, and a singleton individual domain. Add one
arrow from each point of $K$ to each world of $W$, with no arrows back.
At a relational type $\sigma$, suppose the product $A$ of the first
cluster's argument domains is already defined. Use pairs
$$
 (E,u),\qquad E:K\to\mathcal P(A),\qquad u\in D_\sigma.
$$
Require $u$ to be fixed by some $G_m$. Require $E$ to be supported
by a finite clopen partition of $K$, meaning that all homeomorphisms
preserving its cells setwise fix $E$ under simultaneous relabeling
of the points and the arguments. This action is defined inductively,
leaving the $u$ coordinates unchanged. Transport carries supports
to their images under homeomorphisms. At a point $k$ the current
extension is $E(k)$. Each arrow from the first cluster into the
second sends the pair to $u$. Use top for relational constants.

For an abstract use its extension on all local arguments throughout
$K$ and take the whole abstract on the projected parameters in the
second cluster. The first part is supported by a common refinement
of the parameter partitions. Indeed homeomorphisms permute all
domains bijectively and preserve the evaluation clauses, acting
trivially on the second cluster. The second part is fixed by $G_m$
for a common sufficiently large $m$ by equivariance at $W$. The
same checks apply to slices at arguments. These prescriptions
commute with transport, giving substitution and the conversions.
Singleton tests use the same supports. Distinct pairs differ on
some extension, in the second cluster if needed. Thus literal
identity and necessary coextension agree and the model validates C.

## The verdicts

At every point in either cluster, any two worlds seen from it are
comparable by accessibility, with unique arrows. This proves .3
necessarily. The failure of Potential Infinity at $t$ in the second
cluster refutes its necessitation at the first.

For any nonbottom $(E,u)$ with a tuple in some $E(k)$, refine the
partition also by that tuple's supports. The tuple is present in
every extension throughout the refined cell of $k$, by transitivity
of the cell-preserving homeomorphisms. Restrict to a proper nonempty
clopen part of this cell, with bottom second component. If instead
$u$ is nonbottom, its worlds of instantiation include a whole
length-$m$ cylinder as above. Restrict $u$ to one of its two
subcylinders and take the first component empty. In either case
this is a proper nonzero part. In particular the first cluster
satisfies Atomlessness.

In fact the first cluster has no self-atoms at any relational type.
Instantiation there already prevents selfhood, by the argument just
given. And a nonbottom second component splits by subcylinders even
in $W$, so it is instantiated at a point of $W$ where it is not an
atom. Within $W$ the order of relations is constant throughout the
cluster. Every self-atom is instantiated somewhere and hence is an
atom throughout, so it is strong. Thus necessarily all self-atoms
are strong.
