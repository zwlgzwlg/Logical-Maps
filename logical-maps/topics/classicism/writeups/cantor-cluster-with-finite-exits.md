# Cantor clusters with finite or hyperfinite exits

A cluster has no atoms when we can split every occupied region
both inside the cluster and on exit. We can split between copies of
a diagram or [inside a single successor](cantor-cluster-with-a-hyperfinite-successor.html).

## Sites and symmetry

Use one site per point of Cantor space $K$, with a unique arrow between
any two sites and identity transport. Use one individual and top
relational names. From each point enter a copy of the same diagram
for each $z\in Z$, where $Z$ is Cantor space or a singleton. Earlier
cluster moves have no effect on entry. Include all composites in the
diagram, with no return.

Write $A$ for the product of the previously constructed cluster argument
domains and $D$ for the allowed whole values at the diagram entrance.
These must include top and bottom and be closed under sections and
evaluation of terms on projected parameters, using all local arguments
at binders. A cluster relation consists of
$$
 E:K\to\mathcal P(A),\qquad T:Z\to D.
$$
It has extension $E(k)$ at $k$ and projects to $T(z)$ in copy $z$.
Act by independent homeomorphisms of $K,Z$, relabelling the arguments
of $E$ recursively and leaving the diagram values themselves unchanged.
Require the pair to be fixed by the stabilizer of some finite clopen
partitions of $K,Z$, preserving each cell setwise. Homeomorphisms
transport supports and therefore permute the domains.

For an abstract take its current extension at each cluster site and
the whole abstract in each copy on the transported parameters. A
common refinement of the parameter supports suffices. Indeed the
homeomorphisms permute the sites, continuations and local domains,
preserving application. Evaluation is therefore equivariant by
induction, including the quantifiers. Sections work the same way.
These prescriptions commute with transport. Singleton tests use
the tuple's support. Every extension is inspected by an arrow, so
necessary coextension is literal identity and order is inclusion
throughout. This verifies the action interpretation of C.

## Splitting

If $E(k)$ contains a tuple, refine by the tuple's support. It is
present throughout the refined cell of $k$ by transitivity within
the cell. Restrict to a proper nonempty clopen part and empty the
exits. If $T(z)$ is nonbottom and $Z$ is Cantor space, split
its cell instead, since $T$ is constant there. For singleton $Z$
it suffices that each nonzero allowed value has a nonzero proper
part in $D$. Each operation gives a supported proper nonzero part,
so there are no atoms at the cluster at any relational type.

## A Cantor family of finite diagrams

Take $Z$ Cantor and $D$ the whole entrance domain. Each diagram
starts with a single individual.

* Use the [full merger](mergers-and-cantor-entrances.html)
  $d:U\to L$, $a,b:L\to V$, $a\ne b$, $ad=bd=h$, with singleton
  individuals throughout.
* Or take a single arrow $U\to F$ carrying the individual to $0$
  in a full classical terminal on $0,1,2$. At $U$ use any current
  extension and a terminal extension invariant under interchange of
  $1,2$ acting recursively on arguments. Equivariance at $F$ preserves
  this restriction for sections and abstracts.

The proposition selecting the cluster witnesses Vicinity there, since
the cluster sites see each other. A proposition supported only at the
current identity witnesses Vicinity at each finite site. At the terminal
site the third successor of zero at counting type $t$ is a finite
cardinality with no possible instance, since there are only two
propositions there. This refutes necessary Potential Infinity at $t$.

### Countable joins in the finite settings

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

### Atoms in the two finite settings

For the merger the [finite table argument](mergers-and-cantor-entrances.html)
gives selfhood at every finite site. Thus selfhood holds necessarily.
The atom on $h$ splits at $L$, refuting necessary strength at $t$.

In the second diagram every arrow is onto on propositions. For an
entrance use a constant exit assignment, and at $U$ both terminal truth
values are allowed. Thus Barcan at type $t$ holds necessarily, since
every target proposition is a transported one. But the relation at
$U$ supported on $\{1,2\}$ at the terminal site alone is an atom that
becomes an instantiated nonatom at $F$. This refutes necessary selfhood.
All scalar atoms in this diagram remain atoms or become bottom, since
there is just one arrow besides the identities. With no cluster atoms,
this gives necessary strength at type $t$.
