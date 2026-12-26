# A line with Cantor marks

Every interval contains a mark outside any given finite support. Two
ways of using the same order illustrate what the labels on moves do.

| Moves | Consequences |
|---|---|
| Keep the symmetry as a label, add a terminal | Modal Well-Ordering and necessary McKinsey |
| Restrict to the future along the line | Necessary Inextensible Comprehension and necessary Atomlessness |

Both interpretations have necessary Barcan and .3. At an ordinary time
two hats imply ND-necessity but 5-necessity exceeds two hats. At a
marked time even the first implication fails.

## Times and supports

Work in ZFC. Take disjoint Cantor sets $K_i$ in the real line, one inside
each member of a countable open base. At each step use a subinterval
missing the finitely many earlier sets. Take a countable dense set $D$ of
cuts outside their union. Use two kinds of times.

* Ordinary times $W$ lie outside the sets and the cuts.
* Marked times $V$ are points of a $K_i$ approached from both sides by
  that set.

Both kinds are dense. At a marked time other retained points of the
same set occur arbitrarily near on both sides, since the discarded
endpoints are countable.

Use increasing homeomorphisms preserving $D$ and carrying each $K_i$
to a finite union of relatively clopen pieces of the $K_j$, in both
directions. A support fixes finitely many cuts pointwise and finitely
many $K_i$ setwise. Images of supports can be enforced by such supports
because finitely many cuts suffice to delimit a clopen piece.

**Extension.** Match finitely many disjoint clopen Cantor pieces by
order homeomorphisms, and finitely many cuts and ordinary times to
points of their own kind, preserving the joint order. This extends to
a symmetry. Indeed, any two nonempty clopen Cantor pieces are order
isomorphic. Match the countable dense orders of their bounded gaps and
complete, keeping the two ends of each gap distinct. A prescribed
two-sided accumulation point can be matched by working on its two
sides separately.

To add the unmatched part of a $K_i$, split it among the gaps of
the compact matched set. The remainder is compact and disjoint from
that set, so meets only finitely many gaps. Match each nonempty part
to a fresh whole Cantor set in the corresponding gap. Alternate the
two directions, including the enumerated cuts in turn. Completion of
the resulting map on the cuts gives the required homeomorphism. The
same construction works between two cuts with the identity outside,
since the cuts split the sets into clopen pieces.

Consequently, inside an interval missing a support, a symmetry fixing
that support can take any time to any other of its kind. For marked
times first match small clopen neighbourhoods. If just one pinned
$K_i$ meets the interval, its retained points there can still be
moved to one another by matching its piece between two cuts to itself.

We can take pin entries to be cuts and finite unions of clopen
pieces, fixed separately as points and sets respectively. Images and
inverse images are again pins. Any given pin can be fixed while moving
a slightly later time back to the given time. At a mark work in the
same set, away from the other sets and any pinned cuts delimiting pieces.

## Two types of moves

Use a fixed countably infinite set of individuals with trivial transport
and trivial symmetry action. Use one fixed individual and top for names.

**Labelled moves.** Take one ordinary time $W$ and one marked time $V$
as objects. An arrow $g:A\to B$ is a symmetry with $gA\le B$.
Compose by multiplication. Add a common terminal with the full hierarchy
and a unique arrow to it from each object. For two nonterminal moves
$g:A\to B$ and $h:A\to C$ with $g^{-1}B\le h^{-1}C$, the quotient
$hg^{-1}$ goes from $B$ to $C$. Thus moves are comparable by continuation.

At a relational type use a row of local argument tuples for each
outgoing arrow, a bit at arity zero. The terminal row is independent.
On nonterminal moves to the same object require identical rows whenever
the images of each entry of one finite pin agree. Transport precomposes
the table with continuation, taking a pin $P$ to $gP$. Matching on a
pin gives equality of whole transports by comparing all continuations.

Transport is onto. Given a desired table at $B$ pinned by $P$, prescribe
at $hg$ the row at $h$. This is consistent on the classes given by the
pin $g^{-1}P$. Fill all other classes by empty rows and copy the terminal
row separately. At terminal entrances the assertion is immediate.
A fixed well-order per destination gives Modal Well-Ordering, and
the terminal gives necessary McKinsey.

**Restriction.** Keep all times and one move to each weakly later time.
Recursively on types take global tables with a row of local argument
tuples at each time, equivariant under the stabilizer of some finite
pin. The domain at $s$ consists of their literal restrictions to times
from $s$ onward. Transport restricts further, hence is onto. Relabelling
acts on the domains because images of pins are pins. Any truth recurs
arbitrarily soon by moving a later time back while fixing its pin.
A cut between occurrences splits any possible proposition.

**Interpretation.** Application reads the current row and quantification
uses all local objects. In both cases evaluate abstraction at transported
parameters and all local tuples. In the labelled case agreement on the
union of parameter pins suffices since it gives identical transports.
In the restriction case choose global representatives. Symmetries biject
the corresponding futures and their domains, preserving equality of
restrictions, application and the quantifiers. Hence the resulting
table is equivariant for the combined support. Changing representatives
off the future does not affect the restriction. Thus sections and
abstracts are admitted, composition gives substitution and the conversions,
and equivalent matrices at all assignments give identical abstract rows.
Distinct tables differ at some accessible tuple. This gives C with
necessity testing every move. Comparability gives .3 and surjectivity
gives Barcan throughout. All ordinary relations on individuals have
constant tables. At each time the property of cardinalities of finite
extensions is also available. In the restriction case use this rule
for all current rows, invariant under relabelling. This inductive
property excludes the cardinality of the infinite domain.

## Inextensible copies by restriction

Given a global table $E$ and a time $t$, choose an interval $I$ about
$t$ bounded by cuts and missing the support of $E$ except possibly the
set $K_i$ containing $t$. In that case choose the left end $a$ above
$\min K_i$. Let $A$ consist of the ordinary times of $I$ if $t$ is
ordinary, and the retained points of this $K_i$ in $I$ otherwise.

Define $F$ to be empty outside $I$. At $z$ in $I$ take the restrictions
to $z$ of all global tuples $x$ satisfying
$$
  x|_w\in E(w)\qquad (w\in A,\ w\le z).
$$
The support of $E$, the ends of $I$ and the distinguished set if present
suffice. Whenever $t\le u\le z$ and a tuple belongs at $z$, its same
representative supplies a member at $u$ mapping to it. Thus at every
$u$ from $t$ onward any tester necessarily accepting each present member
dominates $F$ throughout the future, including for empty tuples.

At $t$ we have $F(t)\subseteq E(t)$. For the converse take a member of
$E(t)$ represented by $x$. Move its support **once** so that on $[a,t]$
it meets only the distinguished set if any, without changing its
restriction at $t$.

Choose cuts $a<d_0<d<t$ so close to $t$ that $[d_0,t]$ misses all
unwanted support items of $x$. Take a cut $c<a$. In the marked case
choose $c,d_0,d$ so that $K_i$ meets $(c,a)$ and $(d_0,d)$. Send
$d_0$ to $a$ inside $(c,d)$, fixing the exterior. Preserve $K_i$ by
matching the pieces on the two sides of $d_0$ to those on the two sides
of $a$, using the extension above. The transformation fixes the entire
future from $t$, so acts identically on the local domains there by type
induction.

For any earlier $w\in A$ take an interval inside $I$ bounded by cuts
around $[w,t]$ avoiding the other support items of $E$ and the images
of the unwanted support items of $x$. This is possible by compactness
and disjointness. Move $t$ to $w$ inside this interval preserving the
distinguished set if present. The move fixes $E$ and the transformed
global tuple. Thus this one tuple meets all the required tests.

## One comparison at ordinary times

Fix an ordinary time $W$. In the labelled case read a visit
$g:W\to B$ at the time $b=g^{-1}B$. In the restriction case use the
time itself. In both cases a true guard can confine its continued
possibility to times before any cut $R>W$. For restriction take “before
$R$”. For labels take endomorphisms fixing $R$. Indeed, if a continuation
$f$ restores the guard then $b\le(fg)^{-1}W<R$.

Let $Y$ accept a proposition if it has a pin missing the present time.
For restrictions use a global representative with such a pin, and at
the terminal accept everything. This is an admitted property, by
invariance for restrictions and by a constant row per target for
labels. At ordinary times all propositions pass. At a marked time
$V$ take the Cantor set $K$ containing it.

* For restriction the characteristic proposition of $K$ cannot have
  such a representative. Inside any pin-free neighbourhood move $V$
  to a later time of a different Cantor set.
* For labels use the scalar testing an endomorphism preserving $K$.
  Inside the neighbourhood move $V$ to a slightly earlier time of
  another Cantor set. This is an endomorphism agreeing with the
  identity on the proposed pin, yet failing the test.

For each $z$ at $W$ choose an interval about $W$ missing its pin.
At visits in that interval the pin misses the time, using the image
pin for labels. Thus a guard ending inside the interval witnesses
ND-necessity of $Yz$. As in [Initial segments and the marked point](initial-segment-arrows-with-endpoint.html),
5-Barcan now gives 5-necessity of $\forall z\,Yz$.

For any truth $q$ take an interval $I$ about $W$ missing its pin.
At every visit in $I$, $q$ is ND-possible. To see this, fix a local
truth $r$. For restrictions let $r$ recur a little later in $I$.
At an intervening ordinary time $q$ holds by symmetry and $r$ is still
possible. For labels take $b'>b$ nearby in $I$ and $l$ fixing the
pullback of the pin of $r$ with $lb'=b$. Choose an ordinary $x$
strictly between them and a symmetry $k$ supported in $I$ taking $x$
to $W$. Then
$$
 f=kg^{-1}:B\to W,\qquad a=glk^{-1}:W\to B
$$
are arrows since $kb<W$ and $lx<b$. Now $fg=k$ realizes $q$ and
$af=glg^{-1}$ realizes $r$.

Thus a guard ending in $I$ converts any two-hat witness $q$ into
an ND witness. But $I$ contains later marked times, available in the
labelled interpretation by sending such a time to $V$. So no $q$
witnesses two-hat necessity of $\forall z\,Yz$.

## At a mark

Let $T$ hold except at ordinary times, including the terminal among
its successes if present. At $V$ use $K$ as guard for restrictions
and endomorphisms preserving $K$ as guard for labels. At any ordinary
visit $x$ there is a cut $R>x$ with $[x,R]$ disjoint from $K$. The
local test confining possibility to before $R$ shows that the guard
is not ND-possible there. In labelled coordinates use the cut $gR$
at the target of $g$. A return $f$ restoring the guard has
$(fg)^{-1}V\in K$ at or above $x$, hence above $R$, so the test
cannot remain possible. This proves two-hat necessity of $T$.

Any proposed ND guard can recur at a later marked time with an
ordinary time intervening. For labels choose $b'>V$ and $l$ fixing
the pin with $lb'=V$, choose ordinary $x$ between them, and take
$g$ sending $x$ to $W$. The continuation $lg^{-1}$ restores the
guard. Thus $T$ is not ND-necessary.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. Labelled returns, 24 December 2026.
Common line, comparison and inextensible copies, 26 December 2026.
