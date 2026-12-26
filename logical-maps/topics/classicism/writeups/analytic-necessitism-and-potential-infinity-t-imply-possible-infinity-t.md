# A necessary Peano system in the pure propositional types

Assume [[analytic-necessitism|Analytic Necessitism]] and
[[potential-infinity-t|Potential Infinity at $t$]]. We prove
[[possible-infinity-t|Possible Infinity at $t$]]. The work is to obtain
the boxed premise of the
[[analytic-necessitism-and-necessary-potential-infinity-t-imply-possible-infinity-t|earlier result]]
in the very case where Possible Infinity is denied.

## Where the Peano system comes from

If Possible Infinity fails, there are only finitely many propositions here.
Meeting the true ones gives a true atom by finite induction, as in the
earlier result. Thus we have [[actuality-implies-transversal|Transversal]].
By [[potential-infinity-forms]] the Frege numbers at $t$ satisfy the
Peano condition here. Use the
[[analytic-necessitism-and-transversal-imply-arithmetic-necessitism|construction of a real number structure from a transversal]]
at $\tau=((tt)t)t$. Its first step needs just this local Peano condition.
The numbers are the haecceities of the Frege numbers, and the reals are the
representatives of properties confined to the numbers.

Analytic Necessitism therefore gives a rigid structure of that type which
is necessarily a real number structure. We show below that this implies
necessary Potential Infinity at $t$. The earlier result now contradicts
our supposition.

## A bound in the numbers of the structure

Write $D$ for the number domain of the rigid structure. At each accessible
point we have Peano induction in $D$, including with parameters of other
types. Write $[k]$ for its segment below $k$. All bounds below use these
numbers. The arithmetic operations commute with transport, by the
[[analytic-necessitism-implies-necessity-of-analysis|rigid arithmetic argument]].
In particular repeated multiplication defining exponentiation is preserved
by induction on its second argument. A successor segment always consists of
the preceding segment and its endpoint. We do not assume that every later
element of a segment is transported from the original point.

Suppose Potential Infinity at $t$ fails somewhere. Work there. Some Frege
number $n$ cannot possibly count a property of propositions. Match $D$ to
the Frege numbers by iterating Frege successor from zero. More explicitly,
take the least relation containing the pair of zeros and closed under the
two successors. Induction on $D$ gives totality and uniqueness. For
uniqueness use that every pair of the least relation is the zero pair or
the successor of a pair in it, and that the successor of $D$ is injective
and misses zero. The range is inductive for the Frege numbers. This uses
no injectivity of Frege successor. Matched pairs stay matched by induction
on $D$, using persistence of its successor graph and the term for Frege
successor.

Choose $k$ matching $n$. Throughout this region there is no injection of
$[k]$ into the propositions. Such an injection would have a range counted
by $n$, by induction on the length, removing the last pair at the
successor step. In particular the propositions have size at most $k$
throughout. Here size at most $m$ means that no injection of $[m+1]$
exists. This gives an enumeration of length at most $m$, since an
injective list of greatest attainable length would otherwise extend.

## Passing the bound to a predicate type

Suppose that throughout this region type $A$ has size at most $m$. Then
throughout it
$$
                       |At|\le (2^m)^k .
$$
Work at an arbitrary point of the region. The Boolean algebra of
propositions is internally finite and its atoms cover top. Indeed every
nonzero element has a minimal nonzero part by finite induction. For each
atom $p$ compare predicates by
$$
 X\sim_p Y \quad\Longleftrightarrow\quad
 p\le\forall z^A\,(Xz\leftrightarrow Yz).
$$
Inequivalent predicates have different extensions throughout $p$, since
the atom decides this comparison.

A list of pairwise inequivalent predicates has length at most $2^m$.
The issue is to keep the list distinct at a point where $p$ holds, even
for a nonstandard length. For any current such list of length $j$,
induct on $j$ to construct a graph with the following properties.

* Necessarily it is a function with domain $[j]$, and it records each
  original pair necessarily.
* Throughout $p$ its entries have pairwise distinct extensions.
* For each current $Z$ inequivalent to every listed entry, throughout
  $p$ every entry of the graph differs in extension from $Z$.

Use the empty graph at zero. For the step apply the induction hypothesis
to the shortened list and adjoin the haecceity of the last pair by
disjunction. The last clause for the prefix applies to the new entry.
For any further $Z$ it covers the prefix, while $p$ decides the last
comparison. The segment identity at successors proves totality and
functionality even on new positions. All three conditions form one
induction predicate at fixed types. At a point through $p$, the entries
now give distinct subsets of an enumerated field of size at most $m$.
Their membership vectors give the bound, by the usual induction on the
length of a binary word. Thus a list of length $2^m+1$ was impossible.

For each atom choose a longest such list. It includes a representative
of each class by maximality. These lists can be taken together by internal
finite choice, adjoining one list at a time along an enumeration of the
at most $k$ atoms. A predicate is determined by the vector of positions
of its representatives. Equality of vectors gives coextension on every
atom, hence necessary coextension and identity by C. Counting vectors
gives the claimed bound.

Starting with $A=t$ and $m=k$, three applications give a finite bound
in $D$ on the type $\tau$ itself. Yet $D$ is a subfield of $\tau$
and includes the segment one longer than that bound. This proves the
required necessary Potential Infinity. The same argument works at any
type built from $t$ alone by using the product of the argument bounds
for each tuple.

GPT-6.3 Astra (OpenAI) in New R-to-T, prompted by Daniel Kodsi, 25 December 2026.
