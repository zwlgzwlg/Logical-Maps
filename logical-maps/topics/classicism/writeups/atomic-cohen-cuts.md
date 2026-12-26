# Atomic ordered Cohen cuts

Work in ZFC. Use the ground, Boolean-valued equality and exit constructed by Gödel's second incompleteness theorem in [coloured cuts](cohen-cuts.html).
This version gives necessary Atomicity at t, necessary .3, necessary
Grz, necessary infinity at e and t, and necessary ND-necessity of truths.
Second-Order Analytic Necessitism holds vacuously. Necessity of Arithmetic
and Arithmetic Necessitism both fail. The argument requires neither Barcan nor higher atomicity.

## Sites and maps

Use the ordered auxiliary set
$$
 A=\mathbb Z\times\mathbb Q\times\mathbb Z
$$
lexicographically, with the first coordinate called the level and the
set of sites with fixed first two coordinates called a run. At each level
independently use the finite labelled-partition forcing on the runs of
that level, the rational labels. Use the finite support product over
levels. Every site on a run has its run's generic colour. Within each
level each generic class is dense in the rationals, by extending any
condition at a fresh rational in the prescribed interval. All distinct
classes have distinct reals.

Ground symmetries act independently at the levels, at each by any
increasing automorphism of the rational order and independent translations
of the integer coordinates within runs. They act on the forcing by the
induced permutations of runs. For a finite set F of sites, Boolean values
fixed by all pointwise stabilizers of F belong to the subalgebra for the
runs meeting F. Indeed two finite conditions agreeing compatibly on these
runs can be amalgamated after moving the other runs of one off the other
by increasing permutations fixing the common runs. This is possible by
density in each open interval, using the identity translations on the
fixed runs. The restriction projection lifts arbitrary extensions as in
the original argument, so the locality proof applies. In particular a
ground sequence supported by F reads a real in the restriction to these
finitely many runs.

The ground monoid consists of the symmetries and their restrictions to
any final segment $[b,\infty)$ of A. The actual monoid is the analogous
external system using only symmetries preserving the generic colours.
These are partial maps with later maps on the left. Preimages and
intersections of such segments ensure composition. Any restriction on
a finite pin that occurs for a ground map occurs for an actual map if
the surviving images have the respective original colours. On the live
part take the prescribed levelwise finite order isomorphisms of rationals
and translations of the runs. Extend the former by back-and-forth using
density of each class. The cut can be chosen at the first surviving pin
site, or above the pin if all die. Conversely, each actual finite
restriction occurs for a ground map after forgetting colours.

If h,k are two actual maps with the domain of k contained in that of h,
write them as restrictions of total symmetries H,K. Then k factors
through h by the restriction of $KH^{-1}$ to $H[\operatorname{dom} k]$.
Thus the monoid is linearly ordered by factorization up to ties, giving
.3.

## Admission

Apply the ground-names construction verbatim with this forcing,
symmetry group and monoid, first without an exit and later with K.
The finite restrictions and the colour test just proved give exactly
the conditional Boolean meet defining E. Conjugation of prescriptions
still proves ground equivariance. Composition sends any pin F to its
surviving image. Names have the same ground condition of respecting
lower E on every row. Equality persists on the actual maps, with
the exit coordinate checked separately. For an actual permutation
its restriction on any given finite pins is matched by a ground order
automorphism. It preserves all relevant truth evaluations by locality,
since the classes and bits on those pins are preserved. A supported
current row respecting E is realized on moves live on its pin via a
matching symmetry, empty otherwise. All these assertions include the
case of the empty tuple. These are exactly the inputs to the source's
term induction for C. For example the abstraction on a ground map
evaluates at the shifted parameters on arbitrary fresh names, using
their whole ground domains. Testing equality of the resulting names
requires equality of parameters to persist only on actual moves.
No onto assumption is needed.

## No real structures

For a proposed structure fix a joint finite pin F. The usual ground
join of the standard finite path tests gives the number orbit.
Induction exhausts the numbers and extensionality fixes each real
representative under every actual symmetry fixing F.

Choose a level i strictly below every level of F, or any i if F is
empty. Every representative has a ground name using only sites
*above* level i. Indeed take a name with finite pin S including F.
If some pin lies at or below i, take the least occupied level j.
By an actual symmetry at j alone move all the finitely many runs of
S at j strictly below the original ones, preserving their order and
respective colours. This follows by density and back-and-forth.
The new name represents the same object. Now use the identity
restricted to the segment beginning at the least original site of
S. The original name is unchanged, and the new name loses all its
pin sites at level j. Equality persists. Repeat finitely often.
Each resulting name is ground since each shift was determined by
a finite prescription. The argument also covers individuals with
empty pin.

Consequently for each proposed representative its membership real
is read by a ground sequence with one finite pin wholly above i, via
the same joins of successor path and membership tests as in
[coloured cuts](cohen-cuts.html). It lies in the subextension omitting the entire forcing
factor at i. But the real of a selected run at i lies outside that
subextension by product genericity and the Cohen projection at one
run. Its bits jointly define an admitted property of the numbers by
the source's path construction. Fullness fails. The proof uses one i
for the entire structure and no simultaneous choice of names.

## Atomicity and the modal laws

For a scalar with finite pin, its truth at a move depends only on
which pin sites survive. Two such actual moves with the same survivors
differ there by a colour-preserving total symmetry. For any nonzero
ordinary part of the scalar, choose a true occurrence and realize that
same survivor pattern by a proper cut $[b,\infty)$ as above. The test
"b survives, its immediate predecessor in the run dies" is an admitted
two-site scalar with zero exit. Every move satisfying it has exactly this
domain. Any two moves with this domain give the same verdict on every
scalar. Thus this nonzero test is an atom below the scalar. If only
the exit part is nonzero use an atom there, with empty ordinary rows.

Maximal deletion on a pin proves Grz as in [coloured cuts](cohen-cuts.html). A true
scalar has the true guard that all sites of its pin survive, with
blank exit. Wherever that guard is still possible the same sites
are live, so the scalar remains true. This gives ND-necessity of every
truth. Infinitely many scalar liveness tests are distinct by proper
cuts. Standard Frege arithmetic and infinity at e and t follow by
exactly the ground numeral-orbit argument of the source.

## Arithmetic disagreement

Use the recursive theory of one-object actions in [coloured cuts](cohen-cuts.html) with the following changes. Omit the rigid lifting, Atomlessness and Inextensible Comprehension requirements. Replace onto transport and directedness by comparability of arrows by factorization. Require also Atomicity at t and ND-necessity of truths. Keep the Grz, Peano, infinity and no-real
requirements. The model above without exit establishes consistency
and standard arithmetic. Obtain K disagreeing on the arithmetic
consistency sentence, and run the construction again with its one
absorbing basic exit. The preceding proofs apply at the new source.
For Grz use a continuation in K if any exit occurrence is true.
Each exit factors through every source move, and comparisons among
exits follow by the comparison property at K. Hence .3 holds
necessarily. The two sites disagree under the arithmetic guard,
and real structures remain impossible at every type.

Finally take the arithmetic proof predicate with all finite
enumeration certificates in the proof code, so each ordinary numeral
is provably not a contradiction-proof code in the interpreted PA.
Use a tester with all source rows full and K coordinate given by
the pure property of not being such a proof code. Each standard
source numeral passes necessarily, including after any K move.
But some K number fails there. This refutes weak inextensibility of
the Frege numbers at t and so refutes Arithmetic Necessitism. The
same argument applies to the cofinite construction.

OpenAI Codex, prompted by Daniel Kodsi, 24 December 2026.
