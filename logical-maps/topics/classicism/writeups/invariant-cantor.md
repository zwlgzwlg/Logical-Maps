# A translation-invariant entrance to paired Cantor observations

This ZFC construction combines the invariant
entrance of [the minimum clock](return-series-clock.html) with the
Cantor-indexed terminal observations in the [finitely pinned Cantor fan](../index.html#model/finite-support-cantor-fan).

At the root **Rigid Comprehension** holds. Grz, Vanishing Actuality,
Self-Atomicity at t and Transversal Choice hold necessarily.
Countable Boolean Completeness at t and Tame Rigidity both fail at
the same successor.

## Sites and admission

Let C be Cantor space with bitwise addition modulo two. Use four sites
R, S, H and T with singleton individuals. T is terminal. H has one
exit to T. S has an arrow $h_z$ to H for each $z\in C$, with its
continuation to T. R has one arrow j to S and all its continuations.
There are no other arrows besides identities. Use top for all relation
names, and the sole individual at e, for any set-sized signature.

Recursively a row at a relational type is any subset of the full
local domain of argument tuples. At t this is a bit. At T use the full
extensional hierarchy, finite at each type. At H take an arbitrary
current row and an arbitrary T row. At S take a current row, an
arbitrary family of H rows indexed by z, and a **continuous** family
of T rows indexed by z, with the finite range given the discrete
topology. The two rows indexed by z are the H object projected at
$h_z$. In particular no continuity is imposed on the current rows
at H.

Translations act on S objects by translating both families and taking
direct image on the S current row under the already defined action on
tuples. The translations do not act on H or T domains. At R take an
arbitrary current row and a whole S value fixed by every translation.
The latter is exactly an invariant S current row and a constant family
of H objects. Projection by j reads this S value.

Compute term rows using transported assignments on the whole local
domains. Applications take sections with the transported arguments.
At each terminal observation from S the finitely many parameter images
are constant on a common clopen neighbourhood. This makes every T row
locally constant as a whole, even for abstracts and quantification with
all fresh arguments. Term operations at S commute with translations by
induction. Current tuple domains are permuted bijectively, and the H
and T computations are simply reindexed together. Thus at R the S
value obtained from fixed parameters is fixed, even for an abstraction
over all S arguments. These rules give admission and commutation with
projection. Composition gives substitution, beta and eta. All current
extensions are available, in particular singleton tests. The local
classical clauses give H. Agreement on all tuples at every observation
is identity of tables, giving Logical Equivalence for H-equivalent
matrices. This proves Classicism. Entailment is inclusion at all rows.

## Rigidity at R

Given any current field E of tuples, put the direct image of E at
every observation. The S row $j[E]$ is invariant since each element
is individually fixed. Both families of further images are constant
in z. Thus this prescription is admitted, including at the empty tuple
type. The equality of rows with the direct images persists by
composition. It gives persistence and weak inextensibility at every
point, since a tester necessarily accepting all present members must
contain all their images. This proves Rigid Comprehension at R.

Both power principles hold locally at R as well. Every weakly rigid
relation there equals its direct-image copy by mutual testing. At S a
weakly rigid subrelation of its transport has current field contained
in $j[E]$. All members of that field are fixed, so its direct-image
copy with constant families is admissible and equals the given
subrelation. H and T have unrestricted rows, hence have the same
exact-image characterization. To lift any such subrelation at any
observation, take the inverse image of its current field inside E
and use the root direct-image prescription. This yields the required
extension there and hence the entire subrelation, by uniqueness.
Thus the power properties of our bound have exact images and are rigid.

## Two failures at S

Let $C_n$ consist of sequences whose first 1 is at n, starting at zero.
Let $x_n$ be the scalar with only the T bits on $C_n$ true. These
clopen cylinders are nonempty and disjoint. The family of the even
$x_n$ is admitted at S and countable relative to t. There are infinitely
many distinct scalars, finite sets of each size and all current
functions, so one can assign each even entry the corresponding distinct
finite cardinality. A least upper bound would include every even
cylinder, but no odd one since the complement of each odd $x_n$ bounds
the family. Its T event would be clopen, contain the all-zero sequence
in the closure of the even cylinders, and hence contain some odd
cylinder. This is impossible.

For Tame Rigidity put $E=\{x_n:n\in\mathbb N\}$. Take F at S with
current field E, exact H rows $h_z[E]$ and every T row the two-element
set of both bits. It is admitted and weakly persistent. A tester
necessarily accepting all of E contains the current and H rows and
contains the false bit everywhere at T. The true bit is forced on the
dense union of all $C_n$, so clopen membership forces it everywhere
there too. Hence F is weakly rigid. At the all-zero sequence its H row
contains only bottom, whose sole exit is false. Its T row still contains
both bits. The H tester with full current row and only the false bit at
T necessarily accepts bottom, so the transported F fails weak
inextensibility.

## Atomicity, actuality and choice

The finite strict height gives necessary Grz by taking a last true
observation. The current-only bit witnesses Strong and Vanishing
Actuality at every site. Current-only copies give Inextensible
Comprehension everywhere, and unrestricted current extensions give
necessary Well-Ordering and Transversal Choice by external Choice.

At R the scalar rows are just four independent bits, one per site.
The four singletons are self-atoms, since wherever a singleton is true
it is the current-only atom there. At S any occupied H observation
can be isolated. A nonempty clopen T event attached to no other row
is a self-atom, since its only true occurrences are terminal. H and
T have ordinary singleton atoms. Thus Self-Atomicity and Atoms are
self-atoms at t hold necessarily. In contrast the T bit at R is an
atom whose S image splits into nonempty complementary clopen events.
Strong Atomicity at t fails at R. Already the S row consisting of
all scalars with a nonconstant T event, with every other row full,
is an admitted necessarily inhabited R property with no necessarily
singleton subproperty. No such scalar is fixed by all translations.
This also gives a Barcan failure at t by omitting all these scalars
in the S row alone.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.
