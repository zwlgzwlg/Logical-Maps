# Full retraction with independently movable constants

For every admitted set-sized signature, Independence and Functional Choice
hold at a point where the Barcan Formula fails at individual type. At the
same point distinctness at every type is necessary.

Start with [the full two-object retraction](full-two-object-retract.html).
Its arrows are the identities, $h:r\to s$, $j:s\to r$ and the idempotent
$hj$, with $jh=1_r$. Take its product with the one-object group
$G=\bigoplus_{c\in\Sigma}C_2$. Arrows carry a group element and
composition adds the labels. The individuals at $r$ are a fixed base
element and two partners for each individual name. At $s$ add one new
individual $*$, let $h$ include the old ones and let $j$ send $*$ to the
base element. A generator for an individual name exchanges the two partners
of that name and fixes everything else. All generators fix the base and
$*$. These permutations commute with the entrance and retraction.

Use full typed action domains. At a relational type an entity has an
arbitrary extension at each outgoing arrow, on the tuples at that
arrow's target. Transport takes sections by composition. Interpret an
individual name by its first partner at $r$. For a relational name $c$,
take the profile with full extension exactly at arrows whose label has $c$-bit
one, and empty extension elsewhere. For a proposition the tuple is empty.
Evaluate named formulas from this root assignment, transporting names
along the evaluation arrow. Equivalently, unfold at the root, taking an
object for each arrow from $r$ and morphisms given by its continuations.

The $c$-generator fixes the values of all other names. It moves the value
of $c$ by exchanging partners or complementing its extensions. Closed pure
operations commute with transport. Thus every pure term applied to other
names is fixed by this loop, and cannot equal $c$. This proves Independence
for the signature.

## Any number of sections

The same construction works with any nonempty family of sections $h_i$
of $j$, all with the indicated action on individuals. The normal forms
in the first factor are the identities, $h_i$, $j$ and $h_i j$, since
the reductions $j h_i=1_r$ have no overlaps. The second factor may
be any group acting compatibly on the individuals. Every arrow out
of $r$ has a left inverse, using $j$ for a section and inverting the
group label. Thus it preserves distinctions and the common full-model
argument for Functional Choice applies. The identity and $h_i j$
agree after $h_i$, so BF fails at every relational input type by the
common image test. This accounts also for
[countably many sections](countably-many-sections.html), which uses
the trivial group and a different way of interpreting the names.

Finally take the property with extension $u[D_e(r)]$ at every arrow $u$ from
$r$. It necessarily contains each individual at $r$. Its extension at the
entrance $(h,0)$ omits the new individual $*$. This refutes the ordinary
Barcan Formula and gives the stated separation.
