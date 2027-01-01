# GCH and Transversal imply Transversal Choice

OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 December 2026. Ordinary mathematical proof.

Work in C at the current world. Fix any type $\sigma$, including $e$, and let $X$
be its entire domain. We will well-order $X$. All subsets, orders, injections and
isomorphisms in the proof are given by admitted relations. At no stage do we
select a well-order from each isomorphism class.

## What Transversal supplies

For a field $A$ of objects of type $\alpha$, apply Transversal at $\alpha$.
Keep just those selected properties whose instances all belong to $A$.
Application now gives a power set $P(A)$ with exactly one code for each
current subset of $A$. Indeed, for an arbitrary property first intersect it
with $A$, then take its unique representative. Membership in the field of
codes and the relation assigning codes are both definable with the
transversal as a parameter. The construction can be repeated at $\alpha t$.

If $X$ is finite, induction on its Frege cardinality gives a well-order.
The empty order starts the induction. For a successor, order the remainder
after deleting a point and put the deleted point last.

Otherwise the Axiom of Infinity at $\sigma$ holds, so the Frege numbers
$N$ at $\sigma$ satisfy the Peano conditions (Background, *The forms of
Potential Infinity*). Thus no separate infinity axiom is needed. Form
$D=X\times N$, coding a pair by the binary singleton of its two coordinates.
The domain $X$ is inhabited. Hence $D$ contains a copy of $N$ and two
disjoint copies of $D$ itself, using even and odd second coordinates.
Any field containing a copy of $N$ is infinite. Otherwise this copy would
be a finite subfield in bijection with its own proper successor image.

## Coding the Hartogs order

Write $P^0(D)=D$ and take three successive represented powers. Use the two
disjoint injections $l,r:D\to D$ to code an ordered pair $(a,b)$ by the
code of $\{l(a),r(b)\}$ in $P(D)$. A reflexive well-order of a subset of
$D$ is then coded by its graph in $P^2(D)$. The diagonal recovers its
field, also for the empty order. Finally the set of all graph codes
isomorphic to a given order has a unique code in $P^3(D)$. Let $H$ be
the field of these class codes, ordered by isomorphism to a proper initial
segment.

Here are the internal Hartogs facts used below.

* Initial isomorphisms between two well-orders agree wherever they overlap,
  by least disagreement. Their union is given by the relation “some initial
  isomorphism matches these points”. It exhausts at least one side, since
  otherwise it extends by the first unused point on either side. No order
  is isomorphic to a proper initial segment of itself, by comparison with
  the identity. These arguments give a strict linear order on the classes.
* The predecessors of a class are ordered exactly like any representative.
  Send each point to the class of the segment strictly below it. This is
  an isomorphism by comparison. It follows that $H$ is well-ordered. In
  any nonempty subset take one member and, if necessary, find the least
  smaller member in its predecessor segment.
* There is no injection of $H$ into $D$. Transporting the order along such
  an injection, with its diagonal added, would produce a class in $H$
  whose predecessors are isomorphic to the whole of $H$.

## Where GCH is used

Take the first $j$ among $1,2,3$ for which $H$ embeds by an injection into
$P^j(D)$. There is one since $H$ is a subfield of $P^3(D)$. Each power
contains a copy of its predecessor by the singleton injection, so
$P^{j-1}(D)$ is infinite. Apply GCH to the image of $H$ in $P^j(D)$.

An injection of that image into $P^{j-1}(D)$ would contradict either
minimality or, for $j=1$, the last Hartogs fact. Hence the image is in
bijection with all of $P^j(D)$. Transfer the well-order of $H$ across
this bijection and restrict along the singleton injections and the copy
$x\mapsto(x,0)$ to well-order $X$.

The least member of each equivalence class now gives a transversal. Since
Transversal Choice itself supplies Transversal by applying it to coextension,
**over C with GCH the two principles are equivalent**.
