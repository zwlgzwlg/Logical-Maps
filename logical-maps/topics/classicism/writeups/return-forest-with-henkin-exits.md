# Converging exits over a tree of Henkin models

OpenAI Codex, prompted by Daniel Kodsi, 25 December 2026.

Here is a way to impose **local** Barcan before a component that may
itself violate Barcan. It preserves a boxed finite bound when the
component has it. This uses the unrestricted [return forest](return-forest.html).

## Old nodes

Fix a consistent pure theory of C. Use a Henkin action tree realizing
the theory at its first node. Recall the construction from
[Witnessing, sections and involutions](witnessing-excludes-the-second-hat-gap.html).
At each node complete the theory with fresh parameters and existential
witnesses. At a node with completed theory $T$, for each
$\neg\Box B\in T$ give it a child with initial requirements
$$
 \{A:\Box A\in T\}\cup\{\neg B\}.
$$
Finite consistency follows by normality and necessitation. Retain
earlier parameters, supplying new ones for witnesses. These are
ordinary local theories, without necessitation of the added hypotheses.
Use all finite stages. At each node take classes of closed terms modulo
current equality. Every value has a name and the existential witnesses
give the quantifier clause. Along each edge $f:v\to w$ take the map
sending each class to the class of the same term. Necessary identity
makes the map well defined, and substitution shows that it commutes
with every term operation, including abstraction with parameters.
T and 4 propagate the boxed requirements. In particular:

* A proposition at $v$ unequal to top has a child where its image is
  currently false. Indeed for a name $B$ of the proposition, being top
  is exactly $\Box B$ at $v$.
* Every boxed sentence at the first node holds boxed at every node.
  Thus the sentence itself has value top at every node.

We retain the whole old evaluation at each node.

## New data

Use the [full return forest](return-forest.html) with extra coordinates
at its root. To index these coordinates, start with a copy of the first
old node and, at every copy $a$ of a node $v$, put **countably many**
copies $a(f,n)$ of $w$ for each edge $f:v\to w$. Continue through all
finite depths. In every type an extra datum is a vector $x$ having at
each copy an entity in its old domain, subject just to
$$
 x_{a(f,n)}=f(x_a)\quad\text{for all sufficiently large }n
 \quad\text{for each fixed }a,f.
$$
Here equality is of whole entities. Every single projection is onto.
Choose the desired value at that node, assigning the prescribed image
on all other edges recursively downwards from an arbitrary initial
value. Only the incoming edge to the selected node need be exceptional.

Use the vectors themselves for individuals at every forest height,
with identity transports in the forest. For each relational type
give the root an independent vector in addition to its exact tables.
Carry this vector unchanged on ordinal words and inherit it from the
bottom of each positive stack. Use the resulting enlarged lower domains
for all forest extension tables. Interpret individual names by one
fixed vector and relational names by top.

A term is evaluated at every extra coordinate on the corresponding
projected parameters in the old model. This respects the condition on
vectors because only finitely many parameters occur, so for each edge
one threshold works for them all, and the old edge map commutes with the
term. In particular the coordinate of an abstract is the old abstract,
quantifying there over the entire old domains. For the forest entries
use the original shifted-assignment clauses. Every residual equality
on the ordinal words and every broad-tree agreement of the parameters
includes literal agreement of their vectors. Thus the calculation of
the forest rows, including uniformity over all bound arguments, works
unchanged. Every forest observation preserves the vectors. Substitution
and conversion therefore hold in the forest rows and in the vectors.
Current singletons separate the enlarged domains. H-equivalent bodies
give equal abstract data by the original calculation for the forest
entries and by Logical Equivalence separately at every old coordinate.
This verifies C. Necessity tests all the forest entries as before and
equality to top in every extra coordinate.

## The new root

Suppose every original argument necessarily passes $X$. The exact
forest observations remain onto. When prescribing a residual table or
a particular exact positive stack, take the desired vector throughout
the source and perform the original graft, which only changes extension
tables. Thus the universal passes all forest observations.

At any extra copy $a$ every old argument currently passes $X_a$, by
surjectivity of that projection. In fact the universal has value **top**
at every copy. Otherwise take an edge $f$ at $a$ falsifying the universal
at its target. For sufficiently large $n$, the predicate in copy
$a(f,n)$ is exactly $f(X_a)$. Its current universal is false there by
commutation with terms, contrary to the preceding observation. This proves
Barcan at the new root without imposing it anywhere in the old tree.

The [positive-height tests and return to the root](return-forest.html)
give Finite Inextensibility at every forest height. Both testers extend
by the top vector, which satisfies every convergence equation. A letter
fixing the forest data also fixes the vector. Thus the exact first lift
is still inextensible, and returning its finite bound recovers the original
field. Current finiteness is ordinary finiteness by unrestricted current
extensions.

Consequently if the old theory contains necessary Finite Inextensibility,
the root has it too. If the old theory contains only necessary Finite
Rigidity, the root still has necessary Finite Rigidity, since every
rigid relation is inextensible. These inferences use the required bound
both throughout the forest and as a top value at every extra copy. A
sentence false at the first old node cannot be necessary at the new root.

## Application to Rigid Power

[Growing returns with new rigid parts](new-rigid-parts.html) refute necessary Rigid Power.
Use that failed instance in the old theory. The corresponding Rigid Power sentence
is unequal to top at the first node. This suffices to refute necessary Rigid Power
at the new root even with local Barcan and local Finite Inextensibility there.
