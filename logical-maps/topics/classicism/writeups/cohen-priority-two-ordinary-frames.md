# Two exits with no possible real structure

Use the ground, profiles and common support calculation of
[Cohen classes on profiles with returns](cohen-classes-on-priority-profiles.html).
Attach two whole coordinates to the priority source. Both counterexamples
use crisp witnesses, but the tests must handle arbitrary admitted Boolean values.

## Three systems in one ground

Fix the transitive ground, labelled partition forcing, supported Boolean values and generic H as in the cited proofs. All systems and their domains are built in that same ground. The group of label permutations acts trivially on the individuals, arrow parameters and priority indices. At every relation sort take ground tables of Boolean-valued functions on the already specified argument carriers, with common countable label support. Equality is crisp equality of whole entities. There are two exit systems.

* L uses the discrete grades of [hidden limit](hidden-limit.html). Take the natural numbers as individuals, fixed at every grade. A relation has entries at the finite grades, at the grades ω+j and at Ω=ω+ω. It is eventually constant on each of the two sequences of grades, stabilizing to its Ω entry on the second sequence. Require equality of whole Boolean-valued functions in these conditions. Transport prefixes a grade by chronological ordinal addition capped at Ω.
* D uses the arrows in [[finite-support-pair-injections-or-collapses|the pair injection and collapse model]] and the natural numbers as individuals. Arrows are injections preserving the pair {0,1} setwise and arbitrary functions identifying 0 and 1. They act on individuals by evaluation and compose by ordinary composition. Relation rows at arrows agreeing on a fixed finite pin of individuals must be identical. Pins may differ by object. Transport prefixes the arrow, so the row of hZ at j is that of Z at jh.

In each model the allowed tables include all supported constant tables. Both allow evaluation by shifted assignments. In L a parameter's whole residual stabilizes along each sequence of grades, by inspecting finite and infinite suffixes. In D arrows agreeing on the union of the parameters' pins, including individual parameters, transport all inputs identically since further composition preserves that agreement. These bounds suffice under abstraction over entire domains. Use ground Boolean operations and joins on all literal arguments, then evaluate through H. Unions of the finite list of label supports suffice, since the rules are equivariant and the joins are taken in the ground completion. The shift law gives substitution and both conversions. Genericity evaluates the joins correctly, and singleton tests separate objects. Evaluate at all ground generics to pass from an H-theorem of equivalence to identical profiles, since a nonzero Boolean difference holds at some generic. This proves C exactly as in the cited ground calculation. A box requires Boolean one in every row.

Use the priority-word version of [the common source](cohen-classes-on-priority-profiles.html)
on fixed natural-number individuals. Send them all to zero at each exit. Interpret names by transporting their source values. Each relation carries independent whole $L,D$ values fixed
under priority shifts. Label permutations act on these coordinates by their own
actions. Compute terms on projected assignments at the exits, with all their
local arguments for binders. The extra computations are equivariant and
substitution and conversion hold separately in each. For the ordinary
priority tester take top at both exits. Its return remembers the entire
tuple, so the common diagonal proof gives Finite Weak Inextensibility
at the source.

All three sites have countable supports, equivariance of current evaluation
and all supported constant Boolean tables, with unused coordinates set to
bottom. Hence the fresh-class argument excludes real structures at all three
sites for every generic. The pure absence sentence is top on the priority
words and in both exits.

## L fails Tame Rigidity

Write o for the bottom scalar, x(i) for the crisp indicator of grade ω+i and y(i) for that of grade i. Use the crisp predicate F with extension A={o}∪{x(i)} at every finite grade and B={o}∪{y(i)} at all remaining grades. The direct image of A is A at finite grades, B at ω+j, and {o} at Ω. This proves weak persistence. For a tester on A its Boolean row must have value one on these images, since each original member must pass necessarily. Whole-row stabilization therefore forces value one on all of B even at Ω. Thus F is weakly rigid. Shift by ω. Now the current field is B. A test full except for accepting only o at grade ω necessarily accepts every member of B, yet the shifted F has B at that grade. Thus F is not rigid. This is the hidden-limit argument with arbitrary Boolean-valued testers.

## D fails Rigid Power

The full predicate on individuals is rigid. In fact a tester necessarily accepting all individuals has row identically one at each arrow h. For each y one can vary h off the tester's finite pin enlarged by {0,1} to get y in its image. This uses a fresh input for a collapse and an extension of the finite injection for an injection. The same proof applies at every shift.

The crisp property Y takes all individuals on collapses and omits just h(2) at each injection h. It is persistent by composition. To test weak inextensibility at any shift w, enlarge a tester's pin N by {0,1}. For each continuation j and y in the row Y at jw, arrange j′ agreeing with j on N and x in the row Y at w with j′x=y. If j is a collapse, take a fresh x outside N and different from w(2), and change its image. For an injection j, if y already lies in j[N], its preimage lies in the required row because either w is a collapse or y differs from jw(2). Otherwise extend the finite injection with a fresh eligible preimage for y. Necessary acceptance forces Boolean one at (j′,y), hence also at (j,y). This proves rigidity.

Now if Z is any rigid property with actual extension S at the selected generic, a collapse m takes Z to a property with full or finite extension. For infinite S vary m on a member of S off the pin, forcing any requested image by persistence, with Boolean one. For finite S test by the crisp images h[S] at each h. This test is admissible since any finite S of natural numbers is a ground set. Thus no collapse of Z equals Y. The tester full except for omitting Y on all collapses is therefore necessarily true of every current member of the rigid power of top. It is pinned by {0,1} and has empty label support. But the rigid power contains Y with Boolean one at every row, by the proof for all generics and the closed pure term interpretation. This contradicts weak inextensibility of that power. Top on individuals is also infinite, refuting Finite Rigidity.

Each failure at an exit refutes its corresponding necessitation at the source.
In particular, the unary individual instance of Finite Weak Inextensibility is
true at the source and permanently false at D, since the infinite universal
field stays rigid there. This gives the pure truth lost for good even with
the same population size at all three sites.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026. The version with infinitely many individuals at L is by the same author, 31 December 2026.
