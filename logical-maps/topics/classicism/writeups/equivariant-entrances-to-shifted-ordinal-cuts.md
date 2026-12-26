# Shifted ordinal cuts and two-hat necessity

The first three models have an accessible point where 5-necessity fails to imply two-hat necessity. In the final example the implication fails at the designated point itself.

Work in ZFC. First construct a monoid M, modifying [shifted pairs under a root](shifted-pairs-and-ordinal-entrances.html#shifted-paired-sites-beneath-a-root). Use its integer sites, with pairs now indexed by ordinals below ω₁ at each site, and an extra singleton precisely at positive sites.

Allow full nonnegative shifts, preserving pair coordinates and carrying singletons to singletons. Also allow cuts of any integer shift s and level α < ω₁. Below α preserve pair coordinates under the shift. At each source site send everything else, including its singleton if present, to one chosen point at the destination site, either a singleton or an ordinary point at level ≥α. Choices are independent across sites.

Composition adds shifts and takes the smaller cut level (full means infinite). In particular every cut of smaller or equal ordinal level factors through the other by a cut of the desired level, shift difference and desired outputs. Full shifts are comparable by subtraction. Hence all arrows are comparable by postcomposition.

## The common category

Let G be the additive group of all bit vectors on ω₁. Adjoin an absorbing zero to M. Use objects v and Wᵢ for i∈ℕ. Arrows v→v are (M∪{0})×G. Every other hom-set is {0}×G. Compose by monoid multiplication and group addition; the identities at Wᵢ are (0,0), and at v the identity uses the full zero shift. This is a category. Every arrow out of a Wᵢ has a left inverse.

Use one individual. At every relational type take tables of extensions on all target argument domains, inductively, with bits in arity zero. Require a countable group-coordinate pin: changing the label outside the pin does not change a row. On nonzero monoid arrows additionally require a countable site-point pin, so equal shifts agreeing on that pin and matching on the group pin give identical rows. Zero and nonzero arrows are distinguished freely, as are targets.

At W₀ the unrestricted entrance is B and the equivariant entrance is A. In A impose target equivariance at each Wᵢ under its group of automorphisms: the row at ga is the g-translate of the row at a. In B impose no equivariance. There is no target equivariance at v in either model.

Transport is precomposition. Pins transport by retaining group coordinates and taking images of site points where applicable; composition with zero makes the site condition immaterial. Agreement on pins, with the same target, shift and zero status, gives identical transports by considering all continuations. Equivariance persists under precomposition, and the group acts bijectively. At Wᵢ in A every entity is fixed by the subgroup vanishing on its group pin. Any current extension invariant under such a subgroup is admitted: use its translates on arrows to that same Wᵢ and empty rows elsewhere. Without equivariance arbitrary current extensions are admitted by using constant rows to the current target.

Evaluate abstracts at each arrow with transported parameters and all target arguments. Parameter pins suffice by the identical-transports observation. Equivariance follows by induction using the bijections on argument domains, including under quantification. Composition gives substitution and beta and eta rowwise. Use current classical truth and application, literal table identity, top relational names and the unique individual for individual names. Current singleton tests exist by the preceding extension observation. Thus H holds, and H-provable equivalences give identical abstract rows everywhere, validating Logical Equivalence and C. Box tests all arrows. These checks apply also to the one-object version below.

## Failure at v

Use P true except on nonzero positive shifts. Let Y accept everything except that on those shifts s it accepts just propositions admitting a pin omitting the singleton at site s. This empty-pinned test is proper there: the zero-shift test of fixation of that singleton distinguishes identity from a sufficiently late cut sending it to an ordinary point. Thus P=∀z Yz literally.

For each current z take a countable pin enlarged to whole blocks. Require a nonzero zero-shift arrow fixing these blocks as a true guard. Wherever the guard remains possible, the arrow is injective on these blocks. On a positive shift the site-zero pinned pairs therefore cannot hit the destination singleton; the transported z passes Y. This proves two-hat necessity of each Yz, hence 5-necessity of P by the two C facts cited in [paired prefix cuts](paired-prefix-cuts.html) (two hats imply 5, and 5-Barcan at t).

At the full shift h by one with zero group label, P fails. Given true q before h and true r after h, choose α above both countable ordinary pins. Return by a cut f of shift −1 and level α, sending source singletons to destination singletons when available and the one at site one to an ordinary point of level α otherwise. Follow by a shift-one cut g at α sending tails to singletons wherever available. Use zero labels. Then fh restores the q-pin and gf restores the r-pin, both with shift zero. This is exactly the ND-possibility return test for q at h. Thus no two-hat guard works. Every Wᵢ reaches v.

## The two entrance models at W₀

Left inverses give Distinctness Necessary at all types. In both models countable unions of pins are pins for pointwise unions. Internal countability implies external countability by the standard-numeral argument in [dense paired cuts](dense-paired-cuts.html): the actual numeral iterates form an admitted inductive predicate, since their countably many pins can be combined. This proves the necessary countable completeness schema.

In B every nonempty scalar can be split by a fresh group coordinate: changing that coordinate preserves the original bit. This works everywhere.

In A any entity nonempty on a v-target row likewise splits there, restricting the splitting test to v-target rows. On a Wᵢ-target row any single tuple generates an admitted orbit subtable: translate the tuple along all labels to Wᵢ, using empty rows elsewhere. Its countable pin comes from the tuple. These subtables are atoms and exhaust the remaining atoms. Transport preserves each such orbit subtable as an orbit subtable, since precomposition translates the labels bijectively on arrows to Wᵢ. Consequently, at every accessible point and every relational type, each atom is strong. In particular each propositional atom there is a self-atom.

For Plenitude in A let a current functional graph at W₀ determine the literal function F. Its group pin S makes F equivariant under labels vanishing on S. At each arrow a define the operation row on inputs ax to be the current extension of aF(x), and empty off the image. This is unambiguous by left inverses. Changing a outside S amounts to precomposing by a subgroup element, so the entire row is unchanged by equivariance of F. Target equivariance follows from that of the outputs. The resulting operation realizes F on every row, not merely up to current coextension.

For Forcing Possibilism apply the bounded-individual calculation in [dense paired cuts](dense-paired-cuts.html): one individual gives the finite threshold benchmark, and every countably infinite subcollection has all current subsets and graphs admitted by combining pins. In A these extensions are invariant under the common stabilizer; finite power coding including nonrigid subcollections uses their current traces, invariant under that same stabilizer. Thus every small complete Boolean algebra is finite. For d atoms take the scalar supported on exactly d distinct Wᵢ targets. Its interval is precisely the powerset of those targets by equivariance, and the finite isomorphism graph is admitted. This includes d=0.

## The invariant root

Use M alone at v, without zero or group labels, with the same countable site pins. The failure proof above is unchanged. Adjoin the root u exactly as in [shifted pairs under a root](shifted-pairs-and-ordinal-entrances.html#shifted-paired-sites-beneath-a-root): one arrow j to v absorbing every endomorphism, arbitrary current extensions paired with invariant v-entities. Its root closure proof applies because transported abstracts commute with every endomorphism, including on new arguments. Root scalars have constant second coordinate, giving Grz. Comparability proved above gives .3 at v, and the two root arrows are comparable too. Hence necessary .3 holds while j reaches failure.

## Scalar atoms in the paired prefix model

In the [paired prefix cuts](paired-prefix-cuts.html) model every individual cut row is isolated by finitely many points: detect the first collapsed pair and its output, checking the preceding pair when present; distinguish targets. The exit is isolated too. Any true identity or inclusion row has a true cut row by choosing a cut beyond its finite pin. Consequently every nonbottom scalar at W contains a singleton-row atom. At W, two-hat necessity implies ND-necessity while 5-necessity need not imply two-hat necessity, as proved there.
