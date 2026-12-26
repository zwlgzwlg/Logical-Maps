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

Use the [finite-pin interpretation](one-new-individual-upper-point.html)
with the additional sites. At E and O enlarge pins by all distinguished
points. The groups fix those points and permute all ordinary individuals.
At R and T the symmetry groups are trivial. Take the dummy and top
relations as signature values.

The exact domains at the new sites follow directly. T has only the
identity, so has the full extensional interpretation. At R no two
arrows have the same target. Pinning imposes no further restriction,
and postcomposition by a target symmetry fixes the arrow. Thus each
target row can be any invariant set of local tuples, independently.
In particular the current row is unrestricted. A projection to E or O
has rows depending only on destination, as all composites to the same
site agree.

## Positive properties

For each R extension E₀ its direct image at every site is allowed:
every projected tuple is individually fixed under target symmetries.
These rows are exact under composition, giving persistence and weak
inextensibility at all observations. Thus Rigid Comprehension holds at
R. Its unrestricted actual extensions give Transversal Choice.

At E and O apply [Boolean Completeness at both objects](one-new-individual-upper-point.html)
with the same representatives. Fixing the dummy preserves both steps
of that proof, extension of a finite partial bijection and conjugation
of a target stabilizer on the representative's range. The single T row
adds an independent powerset factor. At R take unions in each invariant
row, and at T ordinary unions. Thus Boolean Completeness holds necessarily.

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

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.
