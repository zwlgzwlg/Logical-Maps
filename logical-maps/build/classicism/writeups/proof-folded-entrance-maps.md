# One entrance observing just the heights

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

A root sees only the height above it, yet upstairs it matters which moves were taken. We use two ordinary monoids at positive heights in the construction of [Holding an ordinary move](proof-held-pairs.html). In both versions there is scalar Atomicity at the root, Finite Inextensibility throughout and no Actuality at positive heights. One version has necessary Vicinity, the other necessary Weakly Inextensible Comprehension.

## Paths and tables

Use one site per natural height, a single individual throughout and top for relation constants. Write paths in travel order. At height zero use an entrance A to height one. At each positive height use ordinary moves f in a monoid M at the same height, numerical entrances H_n to the next height, and a return J to the preceding height. All are mandatory except that at any path ending at positive height we need only keep cofinitely many numerical children. As usual this defines broad trees of unreduced paths beginning at the empty path.

Use ordinary composition, with
~~~
f J = J,     H_n J = 1,     A J = 1.
~~~
In addition identify **all paths from zero to the same height**, also when they occur as suffixes. This is coherent: a path from height i that has reached zero just records this fact and its final height. Otherwise it records r initial returns, r<i, followed by
~~~
f_0 H_{n_1} f_1 ... H_{n_k} f_k
~~~
with ordinary slots possibly identity. An ordinary move updates the last slot, an entrance adds an identity slot, and a return pops one slot together with its entrance or, if k=0, increments r and erases the ordinary move. At r=i it enters the zero-reached case. This scan respects all the equations in any starting state, and the reductions give the indicated representatives.

Tables give extension sets of local argument tuples on these records. Identify tables agreeing in whole extensions on some broad tree. A residual is given by prefixing. At every raw residual of positive height impose one of these rules.

* For the group case use the binary Cantor group. The entire raw residual after an ordinary move depends only on finitely many initial bits of the move.
* For the mapping case use all maps of ℵ₁ labels to themselves, with all permutations as symmetries. Require dependence on a countable pin of input labels for the entire raw residual after an ordinary move. Also require a final symmetry to translate the current extension by its action on tuples. This applies also to rows reached through zero, so those rows must be invariant.

These are the same C checks as in the cited construction. Transport by mandatory paths acts on classes by the subtree test. Permutations in the second version act bijectively with their inverses. For a term evaluate at each row on the residual parameter classes with ordinary current clauses, using all target arguments at a binder. A common broad tree of parameter agreement gives literal agreement of residual classes at each retained node and hence equality of the computed rows. At any residual a common bound or union of pins of the finitely many parameters works even on the whole resulting table. Symmetry equivariance follows by bijectivity on the local domains. Composition gives the shift identity and thus substitution and both conversions. Singletons are available as below. Classical current evaluation and equality of abstracts of equivalent bodies on all residual assignments give C. Necessity and inclusion use the broad-tree test. Finite fields are Frege finite by finite adjunction and the available finite tuple tests.

At zero any current extension can be prescribed, with other heights empty. For a positive height use only records f with no returns or open entrances, excluding records through zero. In the group version repeat the desired extension there. In the map version let E be any field invariant under permutations fixing a countable pin P. When f agrees on P with a permutation π prescribe π[E] there, otherwise the empty set. Every actual extension has such a pin by the table conditions, including singletons since the tuple has a pin. This table is admitted. After an ordinary move the image pin suffices, above an open entrance the temporary slots must be erased for the test to apply, and after an initial return or reaching zero it is never active. At zero the current-only copy is weakly inextensible since the identity is mandatory and all rows back at zero agree.

For maps the positive copy is weakly inextensible as well. Let a tester necessarily accept each member of E, with ordinary pin N enlarged to include P. At f agreeing with π on P take x in E and move the countably many points of its pin outside P off N by a permutation h fixing P. A map agreeing with f on N can agree with π after h on the pin of x. At this mandatory move the tester accepts the image of hx, which is πx. The row is unchanged from f, proving inclusion. Actuality fails at any positive site: away from the pin of a truth identify two labels while preserving that truth. The true test of their distinct images at ordinary rows (empty elsewhere) fails there.

For the group the bit supported just on the ordinary records f is a vicinity. From each such record invert f to recover every current truth. Yet every truth is preserved by some nonidentity ordinary move, distinguishable from the identity by its own bit, so Actuality fails.

## Atoms and finiteness

At zero the scalar algebra is the powerset of heights. Every subset is permitted, and every broad tree from zero reaches every height. Hence scalar Atomicity holds there.

At positive height take an inextensible F with infinite current extension. On cofinitely many immediate numerical children its representative gives a weakly inextensible field. At each such child the returns of current members must form an infinite set. Otherwise let D be that finite set. Use there the tester full except at records J f where it requires membership in f[D]. This prescription is admissible by a common pin or finite bit bound for D, erasure before J and the same slot check as above. Every member necessarily passes. The return of the child field is exactly F by cancellation, so weak inextensibility would bound the original extension by D.

Choose distinct return tuples x_n on these children. In the group case take the tester full except at records f H_n g with n selected, omitting there every tuple returning to x_n. In the map case take a common countable pin S of the x_n. Activate this omission only for f agreeing on S with a permutation π, and then omit tuples returning to πx_n. It is well defined and independent of g by erasure. The initial slot uses only S in the map case and no bits in the group case. Later slots cannot change this test until erased, and the map version respects final permutations by erasure. The test cannot recur after an initial return or reaching zero.

Each fixed original tuple a passes necessarily. At any prefix reducing to f, prune just the exceptional child for which the omission is active and fa equals x_n or πx_n respectively, at most one since π may be fixed for this f. Any active record must retain its open entrance from such a prefix and the transported tuple returns to fa. But inclusion fails already on cofinitely many immediate children using the chosen return tuples, a contradiction. Thus all inextensible fields at positive heights are finite. For an inextensible field at zero its image along A is inextensible and therefore has a finite present extension. Weak inextensibility bounds it by the finite union of the corresponding tuple haecceities. Returning by J bounds the original field, completing both cases.

## Deletions

Use the same paths with ordinary monoid the subsets of a countably infinite set of labels, composing by intersection, the full set as identity. An ordinary move retains the labels in its subset. Depend on just finitely many retention bits at every raw residual, with no symmetry condition. This is the first version's table argument with precomposition by intersection. A pin remains sufficient after any intersection. Current copies, both tests proving Finite Inextensibility and the root calculation are unchanged. In particular the first omission tester J f needs only the finite union of the pins of the returned tuples. The second omits by return value independently of both ordinary moves.

At zero the current bit gives Actuality and therefore Vicinity. At any positive height a proposed vicinity is true after deleting one label outside its pin. But the present truth requiring retention of this label on ordinary records and false everywhere else is impossible after that deletion. Further ordinary moves cannot regain the label, numerical excursions must return to the same slot, and an initial return or passage through zero permanently precludes such a record.

Every truth p at a positive site is two-hat necessary. Choose a guard q true just on ordinary records retaining the current ordinary pin of p. At ordinary records with q we have p, and at other ordinary records q is impossible. A record starting with a return in reduced form, or through zero, permanently loses q. With a numerical entrance still open the local truth supported on ordinary records alone is necessarily impossible by the time q can be regained, since this requires an initial return relative to the new site. Thus q is not ND-possible there. At zero take the guard supported just at zero. A positive record again has a local truth lost for good before zero can be reached. These statements hold for every raw observation, hence give the claim on broad trees, necessarily. In particular 5-necessities are two-hat necessary throughout.
