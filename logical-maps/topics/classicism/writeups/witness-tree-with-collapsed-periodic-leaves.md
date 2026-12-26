# Weakly inextensible comprehension at periodic sites

Use the periodic translation idea of [Recurrent arithmetic with invertible translations](recurrent-translations.html), but without arithmetic excursions or folds. The following gives the entire table construction and its term verification.

## Sites and arrows

Use a rooted tree, allowing chains and terminal sites. Each site v is either ordinary, with loop group trivial, or periodic, with loop group Z. There are two conventions for strict entrances into a periodic site: free or collapsed, specified for that site. From any strict ancestor to a site w there is one arrow for each element of its loop group in the free convention, and just one arrow in the collapsed convention. Ordinary sites have just one entrance from each strict ancestor.

Loops compose by addition. Postcomposing a strict entrance with a loop adds its label in the free convention and does nothing in the collapsed convention. Composing any arrow with a subsequent strict entrance gives that subsequent entrance, retaining its label and changing its source. These rules are associative: the last strict entrance and the loops following it determine the composite whenever there is a strict entrance.

## Domains and C

Individuals form a singleton on the tree and are natural numbers on the chain, with identity transports. Recursively on relational types, an object at v assigns to every outgoing arrow a:v→w an arbitrary extension on the whole product of the argument domains at w. For propositions these are bits. For each fixed target w separately, require the rows indexed by Z, when present, to have a common positive period for that object at that target. A row here is the *whole extension*, not a reading on one tuple. There are no other restrictions. This simultaneous definition across sites is by argument-type complexity, not by tree height.

Transport is precomposition, so it preserves the restriction: on a family of integer rows it gives a translate, a constant family, or the unchanged family. Equality compares whole objects. Current application uses the identity row; the scalar for an application has at a the reading of the relation's a-row on the transported arguments.

For clarity, evaluate a formula at each arrow on the transported assignment, with classical truth operations, whole-object equality and quantification over the full domain at the target. The row of an abstract at a is obtained by evaluating its body there with the displayed arguments ranging over that full domain. These prescriptions are admissible. At a fixed target the transported free parameters, as whole objects, have a common period: take a common multiple of their row periods there, since further strict coordinates are independent of the entrance label. Consequently evaluation with any fixed fresh bound arguments repeats after that period, uniformly in those arguments. This proves the required whole-row periodicity, including for abstracts and quantifiers. In the collapsed case the parameters are unchanged by every target loop. The same calculation applies to constants transported from their initial interpretations.

Associativity gives the term transport and substitution inductions; the abstract calculation gives beta and eta, and equivalent body readings on all arrows and local tuples give identical abstracts. Arbitrary current singleton tests are available by constant local rows and empty strict rows, so Leibniz equality is literal equality. The Boolean operations are rowwise; necessity, equality to scalar top, tests every outgoing arrow. Relational inclusion is inclusion of the rows on all target tuples, as is also obtained by necessary universal inclusion. Thus these are C tables, with the full-table verification applying also to fresh arguments; the only restriction on tables has been checked in the term induction. In particular current coextension is not being used as identity.

## The obstruction

At any periodic site let S_n denote transport by loop n. Consider the unary relation on propositions whose current extension is A={p:p is currently true}. It exists with constant local rows A and empty strict rows. Suppose Y is weakly inextensible with this current extension.

For each integer n its row Y_n must be contained in S_n[A]. Indeed, given y outside S_n[A], choose a positive period d of y's local bits. Then S_d y=y as a whole object, since strict coordinates are unchanged. Make a tester X full everywhere except that it omits y in precisely the local rows congruent to n modulo d. This is admitted. Every x in A satisfies □Xx: a local failure would give S_m x=y for m congruent to n, hence x=S_{-n}y, contrary to the choice of y. All strict rows pass. Weak inextensibility gives Y≤X, excluding y from Y_n.

Now take a positive whole-row period k of Y at its own site. We obtain A=Y_k⊆S_k[A]. But the proposition whose local bits indicate multiples of k+1, with empty strict rows, belongs to A and not to S_k[A]. This contradiction proves local failure at every periodic site. In particular the testers need only individual periods; no external infinite conjunction of tests was assumed admitted.

## Vicinity at every site

At every site the scalar true on all loops and false on strict entrances witnesses vicinity. Any current truth is possible after every loop by the inverse loop. Thus necessary vicinity holds in both models. At an ordinary initial site the identity-only scalar also witnesses vanishing actuality: strict descendants cannot regain it.

## A. Witness tree with collapsed periodic leaves

Use the [binary trees with group exits](witness-trees-with-group-exits.html),
with one periodic exit at each leaf and $H=\mathbb Z$. The root has
just one arrow per descendant, so its scalar order is a powerset.
In each finite tree any root proposition holding somewhere has a
maximal occurrence. There it cannot be lost and regained, since
even terminal loops do not change the incoming arrow. This gives
Grz at the root. At a periodic terminal a nonconstant periodic bit
true now fails 5-necessity, since ordinary necessity on that cone
is an S5 operator.

Apply the [first-height argument](barcan-r-and-witnessed-possibility-r-imply-possibly-witnessed-possibility-r.html).
Witnesses at an ordinary vertex already respect every collapse of
the arrows to its terminals. They therefore extend independently
on disjoint subtrees, and individuals at those vertices are unique.
No prescribed terminal tuple has to lift. The ultraproduct over
finite lists preserves the stated verdicts.

### Analysis in the finite trees

The same factors give Second-Order Analytic Necessitism. For individuals,
and for relations taking only individual arguments (including type $t$),
the domains are finite at ordinary vertices and at most countable at
a periodic leaf. A real structure there is impossible. All current
extensions are available, so the naturals would be standard and the
structure would require at least continuum many reals.

For any other relation type, one argument is itself relational. Its
domain at a periodic leaf is infinite, as witnessed by periodic
sequences of full and empty rows. Thus at least continuum many different
extensions are available for the given type. Use their constant tables
at every leaf, with empty ordinary rows. This gives continuum many labels.
Their images remain distinct at every vertex, since each vertex sees a
leaf and translations fix these tables.

Use disjoint collections of labels for the standard numbers and reals,
with the usual zero, successor and membership. Prescribe the direct
images of the structure at every observation. For each subset of each
required finite power of the carrier, prescribe its direct images too,
and do likewise for the properties listing these relations. These
prescriptions respect collapsed entrances and periodicity. Exact
images at all observations give rigidity by composition and the two
inclusions of the rigidity test. Every local relation on the image
carrier is represented, by pulling its extension back along the bijection
on labels. This works for each arity bound in every finite tree, hence
for each fixed instance in the ultraproduct.

## Alternating chain

Use the natural-number chain, ordinary at even sites and periodic at odd sites, with collapsed strict entrances. Interpret all relational constants by top and individual constants by zero. Every even site has the same pointed signature structure as the root. Any closed sentence true initially is therefore possible after every arrow, by proceeding to a later even site. This proves the entire signature B schema, not B for arbitrary assigned propositions. At the ordinary root the scalar algebra is again a powerset. The first odd site supplies the necessary-comprehension failure.
