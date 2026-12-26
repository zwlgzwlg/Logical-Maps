# A fixed entrance to the old and new individuals, with a common terminal

This ZFC construction modifies [one new individual at the upper point](one-new-individual-upper-point.html)
using the invariant-entrance method of [the minimum clock](return-series-clock.html).
The obstruction to Inextensible Comprehension is the one in the linked construction, using its corrected argument. We take E and R as separate evaluation points.

## Four sites

At E use ordinary individuals the natural numbers plus a distinguished
dummy. At O use those same individuals plus a marked individual $\ast$.
Both T and R have only the dummy. Use the following arrows.

* Between E and O always fix the dummy. On the other individuals take
  all injections into E and all injections into the old part of O.
  Include also all permutations of O fixing the marker.
* T is a terminal accessible from every site by one arrow. Each
  individual goes to the dummy there.
* From R there is one arrow to each other site. All composites from R
  are identified by their destination and send the dummy to the dummy.
  Include identities.

At T use the full extensional interpretation. At E and O use the
original finitely pinned interpretation with the extra T row. The
symmetry groups are all permutations of ordinary individuals fixing
the dummy and marker where present. A relation has a row on the whole
local tuple domain for each arrow. Rows depend only on the destination
and restriction of the arrow to one finite source pin. Require that
postcomposing by a symmetry carries a row to its direct image. The
single terminal row can be arbitrary. Transport precomposes tables.
Enlarge pins by all distinguished source points.

At R take an arbitrary current row, any invariant current row at E,
any invariant current row at O and any T row. The E or O projection
assigns those rows by destination alone. Thus it is admitted there and
every continuation has the required composite value.

The usual term check at E and O applies since agreement on a parameter
pin gives equality of the whole transport by postcomposition. Target
symmetries preserve every evaluation by relabelling the full domain
of arguments at each quantifier and abstraction. At R all parameters
have identical images on paths with the same destination, fixed by
the local symmetries. Hence the calculated rows, including those
computed over all local tuples, satisfy precisely the R restrictions.
The dummy and top relations serve as constants in any signature.
Composition, the classical clauses and substitution give H and both
conversions. Local singleton tests are available. At E and O a finite
tuple support suffices, with the row propagated by target symmetries
and agreement on the pin. Theoremhood equivalence gives identical
abstracted tables at all observations, proving C.

## Positive properties

For each R extension E₀ its direct image at every site is allowed:
every projected tuple is individually fixed under target symmetries.
These rows are exact under composition, giving persistence and weak
inextensibility at all observations. Thus Rigid Comprehension holds at
R. Its unrestricted actual extensions give Transversal Choice.

For completeness at E and O use the representative argument of the
linked source. Choose the identity at E and the old inclusion to O,
and at O the identity and bijections onto E and onto the old part of O.
Keep the dummy fixed. Every arrow agrees on any prescribed finite pin
with a target symmetry after the corresponding representative. Suppose
a current family of relations has pin S. At a representative b take
the union of its members' rows there. Every target symmetry fixing b[S]
conjugates on its range to a source symmetry fixing S. Hence it fixes
the union. Transport this union at b by the interpolating target
symmetry at any other arrow of its kind. This gives a well-defined
S-pinned relation, taking the ordinary union at T too. It is the join
because inclusion at representatives gives inclusion throughout by
interpolation on the combined pins. The R order is just the product
of the current and terminal powersets and the powersets of tuple
orbits at E and O. Thus Boolean Completeness holds necessarily.

These same algebras are atomic. At E and O, given a tuple at a
representative, refine to that tuple alone at the chosen representative
and empty at all others. Enlarge the source pin to cover the tuple's
support under the representative, omitting $\ast$ from the needed image
when it is fixed by the target group. Interpolate as above. This is an
atom by the representative criterion. At T take a singleton.
Thus Atomicity holds necessarily at every type.

At R and T the current-only truth is a true strong atom. At E the
event of ending at E is a true strong atom. At E or O the event of
ending at E is an atom, since all finite restrictions of maps into E
align by target permutation. At T it becomes bottom. At O take instead
the event of remaining in the marker-preserving permutations, which
vanishes on leaving that group. Hence Strong Actuality holds necessarily.
With necessary Boolean Completeness this also gives necessary Weak
Rigid Comprehension by Dorr's join-of-haecceities argument. Every
observation has the common terminal continuation T, giving necessary
McKinsey and necessary .2.

## Failures at E and therefore failures of necessitation at R

Apply the [missing-marker lemma](one-new-individual-upper-point.html#missing-marker-lemma) at E to the full individual field, the inclusion into O and any injection back. Give **both tests full rows at T**, where the individuals coalesce. Elsewhere use the ordinary tests of being old on entry and differing from the marker afterwards. The second excludes $f(\ast)$ on each injection $f$ and is pinned by $\ast$. As before the composite agrees with a permutation on each finite pin. Thus Inextensible Comprehension fails at E. Tame Rigidity would turn a weakly rigid coextension of the full individual predicate at E into a rigid one, contradicting this failure. Both necessitations therefore fail at R.

At E take p true precisely on arrivals at E. Any current truth remains
possible on an excursion to O by returning to E, so p is not ND-necessary.
Yet p witnesses its own two-hat necessity. At O take the event of
remaining in the permutation group. It is true, and wherever it is
possible the local p is false. This makes p ND-impossible at O.
At T the claim is immediate since p is permanently false. Thus the
two-hat condition holds at E, and the map comparison gives 5-necessity
there as well. This refutes both implications to ND-necessity at E and
their necessitations at R.

The event at E of arriving at O is an atom, since every such finite
restriction aligns under marker-preserving target permutations. It
becomes a true nonatom at O where the permutation and old-range kinds
are distinguishable. Finally Relational Choice fails at E by taking
a fresh pair of ordinary individuals outside the alleged selector's pin.
The property of that pair, with row its image at each injection and
empty at T, is fixed by their transposition, whereas neither individual
is. The usual total request asks to choose a member for nonempty
individual properties. This also refutes necessary Transversal Choice
at R.

OpenAI Codex, prompted by Daniel Kodsi, 24 December 2026.
