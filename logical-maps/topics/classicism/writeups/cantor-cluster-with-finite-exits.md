# A Cantor cluster with finite exits

We attach a family of finite diagrams to an atomless cluster. Partition
symmetry ensures that the cluster itself introduces no atoms, while
preserving countable joins even at higher types. The construction uses
either of the [finite diagrams](mergers-and-cantor-entrances.html) without
any canonical cones.

## Sites and symmetry

Take two copies $K,Z$ of Cantor space. Use one site per $k\in K$, with
one arrow between any two. For each $z\in Z$ attach a separate copy of
one fixed diagram, with one entrance from each $k$ to its initial site
and all resulting composites. All paths inside the cluster before an
entrance give the same entrance from their starting point. Use one
individual at each cluster site and initially in each diagram. Choose
one of the following finite parts.

- The merger has arrows $d:U\to L$, $a,b:L\to V$ with $ad=bd=h$ and
  $a\ne b$. All individual domains are singletons and all relational
  tables are full.
- The other diagram has one arrow $U\to F$, sending the individual to
  $0$ in a full classical terminal model on $0,1,2$. At $U$ take an
  unrestricted current extension and a terminal extension invariant
  under interchange of $1$ and $2$ acting recursively on all arguments.

Use identical domains across the cluster with identity transports.
At a relational type write $A$ for the product of the previously
constructed cluster argument domains. Write $D_U$ for the domain at
the initial finite site at this type. A cluster relation consists of
$$
 E:K\to\mathcal P(A),\qquad T:Z\to D_U.
$$
Its current extension at $k$ is $E(k)$ and its image at entrance $z$
is $T(z)$. Impose one support condition. Act by independent
homeomorphisms of $K$ and $Z$, relabeling the arguments of $E$ by the
same action at lower types and leaving the diagram values themselves
unchanged. Require that some finite clopen partitions of $K,Z$ support
the relation, meaning that all homeomorphisms preserving each cell
setwise fix it. The domains are stable under these actions, since
partitions can be transported. Use top for all relational constants
and the unique starting individual for individual constants.

At every arrow form extensions of an abstract by evaluating its body on
the transported parameters and arbitrary target arguments. In each
diagram take the whole resulting abstract for the $T$ coordinate.
On the cluster a common refinement of the parameter supports suffices.
Indeed the homeomorphisms permute the sites and diagram copies, carrying
the full local domains bijectively, respecting application and reindexing
the continuations. Formula evaluation is thus equivariant by induction,
including for quantified bodies. Slicing uses the same argument. The
finite restrictions are preserved by equivariance at the terminal model.
These operations commute with transport. Singleton tests are admitted
by the same support argument. All extensions are inspected by arrows,
so equality is literal, necessarily coextensive abstracts coincide, and
the relation order is inclusion throughout. This verifies the action
interpretation of C.

## Atomlessness, vicinity and finite targets

If $E(k)$ contains a tuple, refine by that tuple's support. The tuple
is present throughout the cell of $k$, since homeomorphisms of each
nonempty clopen cell are transitive. Restrict $E$ to a nonempty proper
clopen part of this cell and empty all exits to obtain a nonzero proper
part. If instead $T(z)$ is nonbottom, it is constant throughout its
cell. Restrict to a proper nonempty clopen part and empty the cluster
component. Thus there are no cluster atoms at any relational type.

The proposition selecting the cluster witnesses Vicinity there, since
the cluster sites see each other. A proposition supported only at the
current identity witnesses Vicinity at each finite site. At the terminal
site the third successor of zero at counting type $t$ is a finite
cardinality with no possible instance, since there are only two
propositions there. This refutes necessary Potential Infinity at $t$.

## Countable joins

At the finite sites arbitrary unions of extensions are admitted,
including in the invariant terminal coordinates. In the cluster fix
any counting type. Every standard iterate of the Frege successor on
zero is fixed by the full group by equivariance of the pure terms.
The set of these iterates is an admitted inductive predicate, using
this constant extension on the cluster and empty exit values. Hence
the finite cardinalities consist exactly of the iterates, even if
some coincide.

Suppose a property at $k$ has a current injection into those numbers.
Take a common supporting partition for the property and a witnessing
graph, and let $H$ be its cell-preserving group. The subgroup $H_k$
fixing $k$ preserves both current extensions and fixes the numbers.
By injectivity it fixes every member individually.

In fact each member $x$ is fixed by $H$. Refine the partitions also
by a support of $x$. A homeomorphism preserving the refinement moves
$k$ to another point $k'$ of its original cell and fixes $x$. The
group $H_k$ is transitive on the other points of that cell. Indeed
one can exchange disjoint clopen neighborhoods of any two of them
by a homeomorphism while fixing $k$. Composing the move to $k'$ with
such maps sends $k$ to any desired point of its cell while fixing $x$.
Together with $H_k$ these maps give all of $H$.

Consequently the coordinatewise union of the member tables has the
original common support. Its exit entries are joins in the finite
diagrams. This is an admitted least upper bound, for every counting
type and every relational type at every site.

## The two cases

In the merger, every atom at a finite site is supported by one tuple
at one arrow. When its transport is instantiated, it is a current-only
singleton because no nonidentity continuation fixes that arrow.
This gives necessary selfhood at all types. The scalar atom of $h$
at $U$ splits between $a,b$ at $L$, refuting necessary strength.

In the second diagram every arrow is onto on propositions. For an
entrance use a constant exit assignment, and at $U$ both terminal truth
values are allowed. Thus Barcan at type $t$ holds necessarily, since
every target proposition is a transported one. But the relation at
$U$ supported on $\{1,2\}$ at the terminal site alone is an atom that
becomes an instantiated nonatom at $F$. This refutes necessary selfhood.
All scalar atoms in this diagram remain atoms or become bottom, since
there is just one arrow besides the identities. With no cluster atoms,
this gives necessary strength at type $t$.
