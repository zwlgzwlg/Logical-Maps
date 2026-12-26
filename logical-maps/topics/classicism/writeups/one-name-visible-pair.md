# One proposition name and a visible pair

Work in ZFC with just one nonlogical constant $c$, of type $t$. The same
assignment by prefixes gives three examples.

* A finite middle site lets a root atom split. We realize Witnessed Possibility.
* With free paths through the middle site, the same splitting is compatible
  with Possibly Witnessed Possibility.
* Without the middle site, Possibly Witnessed Possibility holds and self-atoms
  are necessarily strong at every relational type.

In all three examples the terminal site has just four propositions at every
continuation. Thus even the fifth successor of zero at type $t$ cannot possibly
have an instance there, so necessary Potential Infinity at $t$ fails at the root.

## Terminal arrows and paths

Use a root $r$, an optional middle site $b$, and a terminal site $l$ with
loop group $K=\mathbb Z/2$. There are no arrows back from $l$ or from $b$ to
$r$. In all three cases the arrows $r\to l$ form the $K$-set
$$
E=\{v_0,v_1,h_0,h_1\}.
$$
Postcomposition by $1$ interchanges the visible arrows $v_0,v_1$ and fixes the
hidden arrows $h_0,h_1$. When present, the arrows $b\to l$ form the $K$-set
$K\times 2$, with $K$ acting by addition in the first coordinate.

**Direct exits or free paths.** In the direct case use just $r,l$. In the free
case include $b$. Between nonterminal sites use free paths, in traversal
order. For every allowed pair $x,y$ of nonterminal sites and each equivariant
map from the terminal arrows of $y$ to those of $x$, put an edge $x\to y$.
This map specifies precomposition on terminal arrows. Give each nonterminal
site uncountably many additional dummy loops inducing the identity map.
Keep the paths themselves distinct even when they act by the same map.
Compose the maps in reverse traversal order. Equivariance ensures compatibility
with further composition at $l$.

**Finite middle site.** Here only $r$ has free paths. At $b$ the endomorphisms
form another copy of $K$, and precomposition by either loop fixes all
passages $b\to l$. The set of arrows $r\to b$ is $F=E\times 2$. Both loops at
$b$ fix these incoming arrows. Following $(e,j)\in F$ by $(d,i):b\to l$
gives $d\cdot e\in E$, independently of $j,i$.

Use root words with a letter for every pair of maps $\alpha:E\to E$,
$\beta:F\to F$ satisfying
$$
\alpha(g\cdot e)=g\cdot\alpha(e),\qquad
\operatorname{pr}_1\beta(e,j)=\alpha(e).
$$
These prescribe precomposition on $E,F$, respectively. Again take uncountably
many dummy loops acting by the identity, and compose the maps in reverse
traversal order. The two displayed conditions ensure compatibility with
passage through $b$ and with the loops at $l$.

## Domains

Individuals form a singleton throughout. Use the [[models|action semantics]].
At $l$, and at $b$ in the finite case, take full domains. At each site with
free paths a relational object gives an extension on the entire target
argument product at every arrow. Rows to the full sites are arbitrary.
On paths between free sites the rows must factor through erasure of all
dummy loops outside some countable set. Impose this at every relational
type by induction on the argument types.

Erasure commutes with concatenation. Thus transport preserves this restriction,
and paths agreeing after the relevant erasure give identical whole transports.
For continuations into the full sites this uses the identity action of
the erased letters. Consequently application respects the restriction, and
the union of the supports of finitely many parameters suffices for any
abstraction. Its body is evaluated with identical transported parameters
and the same entire target domains, including for higher quantifiers and
modalities. This verifies closure under the action clauses for C. Evaluate at
the empty path at $r$ and transport $c$ as a root parameter throughout.

## Realizing witnesses

For each site $y$ with free paths and each pure formula with one specified free
variable of type $t$ having a witness there, choose such a witness $p_j$.
There are only countably many requests up to renaming variables. They are
independent of the interpretation of $c$.

Set $c(v_i)=c(h_i)=i$. For every request there is an edge $a_j:r\to y$
that pulls these bits back to the terminal bits of $p_j$. Indeed, send each
fixed arrow to the hidden arrow of the desired bit. On each exchanged pair
use the visible pair in the correct orientation if the desired bits differ,
and the constant hidden arrow of that bit otherwise. In the finite case we
must also arrange the rows into $b$. Put $c(e,i)=i$ on $F$. For the chosen
map $\alpha$ on $E$ take $\beta(e,i)=(\alpha(e),p_j(e,i))$.

Choose distinct dummy loops $d_j$ at $r$. Retain them together with the
countable union of the supports of all the $p_j$. On paths from $r$ ending
at a free site, erase the remaining dummy loops. If the resulting path begins
with $d_j a_j$, give $c$ the bit of $p_j$ on the remaining suffix. Otherwise
give it zero. The prefixes are disjoint and this prescription is admitted.
After $d_j a_j$ the transport of $c$ is literally $p_j$, both on all further
paths and on all arrows to full sites.

This gives Witnessed Possibility in all three cases. For the free and direct
cases it also gives Possibly Witnessed Possibility. A possible witness lies
either at a free site or at $l$. At $l$ the four terminal transports of $c$
are precisely the four bit patterns on the two loops. Pure satisfaction at
a site depends only on the local assignment. With this signature the only
other instances have empty tuple and hold immediately.

The finite case separates the two witnessing principles. Let $M$ be the
pure assertion that there are exactly 64 propositions, written using
quantifiers and identity. This singles out $b$. Its six outgoing arrows
give $2^6$ propositions, whereas $l$ has four and $r$ has infinitely many
by the distinct tests for occurrence of individual dummy letters.
The identity singleton at $b$ witnesses the possible condition
$$
M\land p\land\Diamond(M\land\neg p).
$$
Both loops at $b$ fix each arrow into $b$ from the root. So no transport
of $c$ into $b$ can change truth at a continuation where $M$ still holds.
This refutes Possibly Witnessed Possibility.

## Atoms

A proposition true on a path between free sites cannot be an atom. A test
for occurrence of a fresh dummy loop splits it. Indeed, erase that loop from
an occupied path, then append it at the same target, choosing the loop there
outside the support. The two paths still belong to the proposition. This
also applies at any free site reached by a path. Thus a root self-atom cannot
hold on such a path. In the finite case a self-atom cannot hold at an arrow
in $F$ either, since its transport would be true on both loops at $b$.

Neither hidden arrow can belong to a root self-atom, since both loops at
$l$ preserve it. Occupying both visible arrows likewise makes the transport
true at both loops. Each visible singleton alone is a self-atom and an atom.
Hence Self-atoms are atoms holds at the root at every relational type by the
[[self-atoms-are-atoms-t-implies-self-atoms-are-atoms-r|projection argument]].

With either middle site, $\{v_0\}$ pulls back to the pair of passages
$(0,0),(0,1)$ at $b$. In the finite case use $(v_0,0)\in F$. In the free
case use the edge sending $(d,i)$ to $v_d$. Either passage singleton splits
this pair, and at each occupied passage the pair pulls back to the terminal
identity singleton. Thus it is still a self-atom at $b$. The root singleton
is not strong, and even necessary Self-atoms are atoms fails at type $t$.

With direct exits only, the inverse image of a visible singleton under an
equivariant endomap of $E$ is empty or a visible singleton. A terminal
transport likewise gives the empty set or a singleton. Thus the root
self-atoms are strong. At $l$ all propositional self-atoms are singletons
and remain so under translation. This proves the necessary scalar principle,
and [[necessary-self-atoms-are-strong-atoms-t-implies-necessary-self-atoms-are-strong-atoms-r|its relational form]] follows.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026.
