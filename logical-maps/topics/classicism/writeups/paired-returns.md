# Two hats at paired sites with a common return

One construction puts a Functional Choice point $R$ before a pair of sites $W,V$. At $W$ a 5-necessity fails the two-hat test. Symmetric pairs with exact comparison give necessary Inextensible Comprehension. Cofinite comparison gives [strong atoms without Intensional Choice](colliding-pair-maps-with-cofinite-entrance.html). Paired cuts impose finiteness at all sites. For these cuts the columns themselves allow a varying omission after an ordinary move, so the Gallin and finite weak rigidity conclusions need no additional tree levels.

## Ordinary sites and entrance filters

All individuals are singletons. Interpret individual names accordingly and
relational names by top. The pairs below are auxiliary points.

* For **symmetric pairs** use the ordinary sites in
  [Complete symmetric paired sites](complete-symmetric-paired-sites.html),
  §1 without a boundary. At $W$ take countably many pairs and at $V$ add
  a singleton $*$. Ordinary moves are all maps sending blocks into blocks.
  Ordinary tables have a finite source pin and are equivariant under target
  block permutations. Use either the principal filter $U$ on a singleton $I$ or the cofinite filter on $I=\mathbb N$.
* For **paired cuts** use $W,V$ in
  [Paired cuts with hidden real coordinates](paired-cuts-with-hidden-real-coordinates.html)
  without $T$, with two truth values and trivial groups. Pairs are indexed
  by countable ordinals. Besides identities and inclusion, a cut fixes the
  pairs below its index and sends everything else to any allowed point
  at or above it, possibly $*$ at $V$. Each index has a plain rank followed
  by a tagged rank. Composition keeps the least rank and, if tagged, the
  first column at that rank. Keep the finite pin, bound and descriptor
  of that construction. Use the same free ultrafilter $U$ on $I=\mathbb N$
  for the columns at each tagged index and for the root rows.

For a relational type, let $A_C$ be the product of its argument domains
at $C$. Write $B_C$ for all subsets of $A_C$ invariant under the target
group at $C=W,V$. Let $L_C$ consist of ordinary tables from $C$, using
the actual enlarged argument domains. In the symmetric version these
tables are equivariant, though an individual row need not be invariant.
Inductively put

$$
D_R=\mathcal P(A_R)\times ((B_W\times B_V)^I/U),\qquad
D_C=L_C\times D_R\quad (C=W,V).
$$

Ordinary moves shift the table by precomposition and preserve the last
coordinate. Return $J$ reads that coordinate. Given a representative for
$a=(E,[b])$ at $R$, put $H_{C,n}a$ equal to the element at $C$ with
return $a$ and ordinary row $b_D(n)$ at **every** ordinary move ending
at $D$. Thus $JH_{C,n}a=a$, and an ordinary move to $D$ takes
$H_{C,n}a$ to $H_{D,n}a$. When there are several indices these equations hold
with the chosen representatives. Specialization of classes is used only
modulo $U$.

This extends the [returning family](growth-with-cyclic-and-priority-returns.html)
from one ordinary site per index to two. Compute application and
abstraction currently on the whole local argument domains. For their
root rows use the current computations on the specialized parameters
at each site. For the ordinary rows use the ordinary shifted parameters
and for the last coordinate the whole root result on returned parameters.
These are term inductions on the shorter expressions. The return coordinate
does not vary on ordinary moves, so the pin and whole-row transport checks
in the two cited constructions apply unchanged. At a tagged index the
large set of good columns works for all targets, outputs and bound
arguments. In the symmetric case all specializations are fixed by target
symmetries. Thus their current calculations have invariant extensions,
by equivariance, including for quantifiers over the whole domain.

Replacing representatives of finitely many root parameters preserves
both entire output rows on a common large set. Return commutes with the
calculation by definition. Specializing the computed representative gives
exactly the result on specialized parameters, by the two equations for
$H$ on the ordinary and return coordinates. This proves substitution and
both conversions, including partial applications. Current singleton tests
exist at each site. H-equivalent bodies give identical extension tables
at all the shifted assignments, hence identical abstracts. This verifies C.
Root necessity tests the current bit and both entrance bits modulo $U$.
Ordinary-site necessity tests the ordinary table and the whole returned
proposition for equality to top.

## What the root recovers

The following calculation also applies to the three
[ordinary loop systems](growth-with-cyclic-and-priority-returns.html),
the [nested retraction](nested-returns.html) and the
[extra ordinary step](new-rigid-parts.html). In the loop systems there
is just one entrance row per index. For the nested retraction and the
extra step use the two rows at $V,S$, the second obtained by the ordinary
step from the first. In each case the return ignores ordinary moves and
symmetries, and recovers the input from either entrance row.

Given a serial relation choose one whole output $Y_x$ per root input $x$
and representatives for their entrance data. Put their current sections
in the current row of an operation. At each index and each stage input
$b$, use the corresponding row of $Y_{Jb}$. These joint sections obey
any invariance restriction since $J$ ignores the group and the output rows
are invariant where required. On specializing $x$ this recovers the entire
chosen output, giving Functional Choice. Distinct root values remain
distinct by the same return identity. For Gallin Extensional Comprehension
use the current extension $E$ and the inverse images $J^{-1}E$ on all
entrance rows. For every local tuple, even a fresh one, ordinary moves,
returns and entrances preserve its membership or nonmembership. This proves
both persistence assertions. Every root possibility remains possible on
entrance by return, and the occupied root bit with all other bits zero
remains an atom after entrance since only the same root atom survives in
the return coordinate.

### Comparing rows modulo a free filter on the natural numbers

Here $U$ need only be a proper filter containing every cofinite set. Suppose $E$ is infinite, with distinct tuples $x_i$ in it. Write $B(n)$
for the first entrance row of the proposed relation. For each $i$,

$$
\{n:x_i\in J[B(n)]\}\in U
$$

if the relation is weakly persistent, since the specialized tuple works.
This also holds for an inextensible relation. Indeed almost every first
specialization is then weakly inextensible. There use a tester with all
ordinary rows full and return coordinate having current extension
$J[B(n)]$ and full entrance rows. Every tuple in $B(n)$ necessarily
passes. Inclusion at the return forces $E\subseteq J[B(n)]$.

At $n$ take the greatest successful $i\le n$ if one exists. The chosen
index tends to infinity modulo $U$. A tester full except on the first
entrance row omits there all tuples returning to this $x_i$, doing
nothing if no index succeeded. This prescription is invariant. Every
fixed root tuple necessarily passes, yet inclusion fails on a large set.
Thus weak inextensibility fails. This proves the root bounds for both
inextensible and weakly rigid relations. External finite extensions count
internally by finite adjunction, also for empty argument lists.

For **paired cuts** every weakly inextensible relation at either ordinary
site is finite, by the two-cut proof in
[Paired cuts with hidden real coordinates](paired-cuts-with-hidden-real-coordinates.html).
Use top on return for the omission tester. A lower plain cut erases the
higher column while fixing all the chosen tuples, with star output on
both cuts at $V$. Preserving the return coordinates changes neither step.
For the **priority** loop system the lower cut is itself tagged.
After two alleged hits use a common good column at the lower priority
for the two comparisons. Again the resulting shift forgets the higher
column and fixes the distinct tuples. Thus in these two settings the
closed bounds for inextensible and weakly rigid relations hold at
the root and at every ordinary site, giving their necessities.

## What fails at the paired sites

At $W$ let $Y$ accept every scalar on ordinary rows ending at $W$ and
just those admitting a pin omitting $*$ at $V$. Use top on return.
The test is invariant and independent of the presenting arrow to its
target. At $V$ the scalar testing fixation of $*$ on endomorphisms,
false elsewhere with bottom return, has no such pin. Compare the
identity with a map moving only $*$ in the symmetric case, or a
sufficiently high plain cut with ordinary output in the filtered case.
Thus $P=\forall z^t\,Yz$ fails at the inclusion.

For each $z$ at $W$ complete its pin to whole pairs. In the symmetric
case guard by ending at $W$ injectively on this pin. In the filtered
case include the bound pair and guard by ending at $W$ fixing the pin.
Give the guard bottom return. Wherever the guard is possible, the pin
has been carried injectively to ordinary pairs, since collapsing a pair
cannot be undone. In the filtered case any cut through the bound
collapses its pair, so any surviving descriptor is blank on this first
move. Thus the transported $z$ has a pin omitting the star. No recovery
of the guard occurs through return. This proves ND-necessity of $Yz$.
By [comparison and Barcan for 5-necessity](../index.html#background/varieties),
$P$ is 5-necessary.

At the inclusion every true $W$ guard $q$ is ND-possible. Given any true
$V$ proposition $r$, go back to $W$ restoring the ordinary pin of $q$,
then to $V$ restoring the pin of $r$ in the composite from $V$. For
symmetric pairs fix the ordinary pairs meeting either pin and send
$*$ to an unused pair, collapsing that pair back to $*$ on the next
move. With cuts use a common plain index beyond both bounds and ordinary
pins, first choosing ordinary output and then star output. This gives
$\Diamond(q\land\Diamond r)$ at the inclusion, as required. Therefore
no $q$ witnesses two-hat necessity of $P$. The failure of this closed
comparison at $W$ occurs in the first entrance row at every index.
Hence the **necessary** comparison fails at $R$.

## Symmetric pairs with a single entrance index

At $R$ intersections are coordinatewise, since intersections of invariant
sets are invariant and there is a single index. For Inextensible
Comprehension use a current extension $E$ and its exact images $H_C[E]$.
These are invariant, and along every further move the next extension
is the exact image of the preceding one. A tester necessarily accepting
each current member must therefore include every subsequent row.

At $W,V$ apply the ordinary profile arguments of
[Complete symmetric paired sites](complete-symmetric-paired-sites.html),
§§4–5. For a meet use §4 on the ordinary coordinates and independently
meet the returns of the members in the root lattice. The §4 argument
uses only support of the current field under permutations fixing its
pin, and amalgamation on fresh pairs. Both still hold since ordinary
moves preserve each return. The order on the two coordinates is the
product order, so this gives the required meet.

For Inextensible Comprehension use §5 with bottom return. Its row at $h$
takes $ra$ for current tuples $a$ and maps $r$ agreeing with $h$ on the
field pin and injective on a saturated pin of $a$ containing it. At the
identity such injections extend on the pin to source symmetries. At
a composite $kh$, the fresh-pair factorization of §5 writes each
contribution as $j(ia)$ with $ia$ in the $h$ row and $j$ agreeing with
$k$ on the tester's pin. The same equation holds on the enlarged tuple
because the ordinary maps preserve returns. After a return the proposed
relation is permanently empty. Thus all the required tester inclusions
hold. Both comprehension and completeness have now been checked at
every site.

OpenAI Codex, prompted by Daniel Kodsi, 25 December 2026. The cofinite comparison and the observation-tree proof of the Gallin and finiteness combination are due to GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.
