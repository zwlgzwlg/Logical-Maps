# Intensional Choice can fail further along a line

The two models use a predecessor and a family of [independently switched pairs](independent-pair-terminals.html). We work in ZFC.

There is a point U satisfying Intensional Choice, Transversal Choice,
necessary .3, necessary Grz, necessary Strong Atomicity and necessary
Barcan at t. At its successor R, Intensional Choice fails. A second
version replaces Grz by a final cluster giving Second-Order Analytic
Necessitism and necessary propositional infinity while retaining .3.

## Reverse order

Use the linear frame U, R, then a segment ordered as the reverse of the
natural numbers. U sees R, both see all Tₙ, and Tₙ sees Tₘ precisely
when m ≤ n. There is one arrow per accessible pair, including identities.
Thus every Tₙ has only finitely many observations. Work externally in ZFC.

Let A be a fixed set of size continuum and $a$ a designated point in A.
At U and R take individuals A. At Tₙ take A with a separate countably
infinite set Dₙ of additional individuals. All arrows fix A and proper
arrows from Tₙ send Dₙ to a. At each index mark a pair in Dₙ.

At Tₙ use the full permutation groups on Dₘ for m ≤ n, acting
independently and fixing A. At each relational type use tables with
one row for each m ≤ n. The row at m is an arbitrary subset of the
local tuple domain at Tₘ invariant under the symmetries fixing some
finite pins in D₀ through Dₘ. The groups act recursively by relabelling
the tuples at each observation, and transport drops rows beyond the
new index. In particular every Tₙ tuple has finite support in the
finitely many coordinates through n.

At R allow the product of the independent switches of the marked pairs
to act. Take the tables consisting of an arbitrary row on R tuples and
one row as above at each Tₙ. Require the whole table to be invariant
under all products of switches outside some finite set of indices.
The action is again by relabelling tuples using precisely the coordinates
through n at the n-th row. Transport to Tₙ keeps all rows through n.

At U a relation consists of an arbitrary current row and one R object
with the following qualification. There must be N such that for
each n the Tₙ row has a finite support in D₀ through Dₙ which avoids
the marked pair in every coordinate m ≥ N. The supports themselves
may vary with n. No such condition is imposed on the R current row,
except its ordinary R support. Call this condition the entrance test.

These rules give C. At each Tₙ the finite-support domains are preserved
bijectively by the full coordinate groups, and at R by the switches.
The actions commute with observation using restriction to the relevant
indices, including on individuals. At these sites evaluations therefore
commute with the stated symmetries. Take the union of parameter supports
for each abstraction, with all local arguments and with quantifiers
over all local objects. At U use the largest of finitely many entrance
bounds. At Tₙ combine the chosen supports of all rows through n for
the finitely many parameters. Their union is finite and avoids the
marked pairs at all required coordinates, so supports the resulting
Tₙ row too. Full R and Tₙ quantification is essential here.
This gives admission and commutation with projection. Substitution,
conversion, the classical clauses and rowwise identity give H and
Logical Equivalence. Use a and top relations as names.

## Choice

At R take the individual predicate F with current row full and each
Tₙ row just the n-th marked pair. This is supported by no switch
indices at all. A necessarily singleton subproperty fails the support
test at R since any fresh switch would move its selected member.

Now consider any necessarily inhabited predicate at U, qualifying with
bound N. Take one witness at U and one at R. A singleton current row
at R is allowed since its member has a finite switch support. At Tₙ take any witness
with support Q, and a support P for the predicate's n-th row as given
by the entrance test. At each coordinate N ≤ m ≤ n a permutation fixing
the local part of P moves the local part of Q away from the marked
pair. Use the identity on smaller coordinates. The resulting witness
is still in the row and its singleton row has the required support.
Make this choice separately at each n. Since every one of the selected
rows is invariant under all switches of indices ≥ N, the selected
table satisfies the R support rule too, after adding the finite support
of the R current witness. These singleton rows give the required U
property. There is no demand that the selected witnesses themselves
transport to one another.

## Other signs

All current U extensions are admitted, giving Transversal Choice.
There is no restriction on scalar bits anywhere, so all scalar
projections are onto and Barcan holds necessarily at t. Every
one-observation tuple singleton is admitted. At a Tₙ address it uses
only the first n+1 coordinates and qualifies with bound n+1, at R
its finitely supported current tuple places no restrictions at T
addresses. Under any move such a singleton remains a singleton at
one address or becomes bottom. Thus Strong Atomicity holds necessarily.
Every nonempty set of accessible observations has a last member, giving
necessary Grz. The frame is linear, giving necessary .3 and .2.
Individuals are infinite everywhere, and scalars are infinite at U and R.
The numeral iterates at each such site form an admitted inductive field
since the local symmetries fix each and every invariant current extension
is admitted. Thus these infinite domains satisfy the corresponding Frege
axioms of infinity.

## A final cluster

For the second version add a mutually accessible countably infinite
final cluster, seen from every earlier point. Give it individuals A and
the full table hierarchy, with the same domains at every cluster point
and identity transport between them. All symmetries are trivial there.
Use the same individual maps as to earlier points, collapsing each added
Dₙ to a. At each previous site include a whole cluster table with no
new support constraint, the same throughout all projections, as there
is just one arrow per accessible pair. The previous checks apply, and
at U one chooses singleton rows also at every cluster point independently.
The marked-pair predicate at R is full throughout the cluster. This
version retains the preceding signs except for Grz. All scalar domains
are now infinite.

To obtain Second-Order Analytic Necessitism at all types, use A itself
as the stable supply of labels at e. At each relational type choose
one label per subset of the cluster. Give that label a full row
at precisely the corresponding cluster points, empty elsewhere.
The labels are fixed by all symmetries, qualify at U, and are distinct
throughout every transport since every future sees the cluster.
Choose disjoint labels for the naturals and their power set.
For every external relation on these labels the table of exactly
its corresponding tuples at every observation is admitted and rigid
by exact transport. This gives the standard number and real structure
everywhere. At each arity k take the property of the tables for all
external k-ary relations on these labels. It too is admitted and rigid
by exact transport, and represents every restriction at every point.
This uses the full-continuum argument of [symmetric paired stages](symmetric-integer-paired-stages.html),
with the cluster replacing the stage labels.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.
