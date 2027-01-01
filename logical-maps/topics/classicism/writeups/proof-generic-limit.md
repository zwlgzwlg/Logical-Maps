# One generic reading at every exit

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

**Theorem.** Over C, even necessary Barcan, necessary Weak Rigid Comprehension, necessary Self-Atomicity and local Rigid Comprehension together do not imply necessary Rigid Comprehension or necessary Tame Rigidity. Modal Well-Ordering can hold as well.

Use the map's ultralimit fork. A set chosen at the fork may have a larger image at the limit than its actual pointwise image. The construction below prevents this for *every set chosen at the entrance*, while still allowing each separate later object to be reached. This is why the extra Barcan premise does not settle the question.

## A sequence of generic readings

Use ordinary Cohen forcing on κ bits with finite conditions, where κ is the ground continuum. Write r for the generic sequence. In the extension we construct a free ultrafilter U on the natural numbers and points rₙ in the same cube with three properties.

1. Each rₙ is Cohen generic over the ground universe.
2. The U-limit of rₙ is r, coordinate by coordinate.
3. Every binary sequence in the extension is a column n ↦ rₙ(α) or its complement.

Enumerate names for reals as yα, each depending on coordinates strictly below α. This is possible with blank entries. There are at most κ nice names by the countable chain condition and κ to the power ℵ₀ equals κ. Each has countable support, bounded since the continuum has uncountable cofinality. Assign each a different later index by recursion, filling unused indices with zero.

Choose a bit bα so that the sets {n : yα(n) = bα} retain the finite intersection property together with all cofinite sets. At the step choose 0 if that works, 1 otherwise. This uses only earlier generic bits. Extend this family to U and put
$$r_n(α) = r(α) ⊕ bα ⊕ yα(n).$$
This gives 2 and 3 immediately.

For fixed n the transformation flips each bit according to a name using only earlier bits. To see 1, start with a finite condition. At its largest index decide the flip by strengthening strictly below that index. Continue at the largest not yet processed index, including newly specified bits. The indices processed strictly decrease, so the procedure stops. On this enlarged finite domain the resulting transformed bit pattern forces the original condition, since the prescribed original bits can be reconstructed in increasing order. Any finite extension of that transformed pattern is possible. In increasing order, first decide the flip below each index, then prescribe the original bit there. This never changes earlier decisions. Thus every ground dense open set of finite transformed patterns is met below every starting condition, proving genericity.

**Consequence.** A ground name f for a member of a fixed finite set is evaluated at every rₙ and at r. The latter value is the U-limit of the former, since a finite condition in r decides it. For a ground set of such names the name for the set of their values works simultaneously at every reading, including the limit. Indeed every reading is generic, so all the defining name equations hold there. This last point matters. Restricting the names to continuous functions alone would lose closure under arbitrary unions.

## The fork and its entrance

Use one individual throughout, with top relation constants. In the extension take sites S, V, T. The terminal T is full, so every type is finite there. There is a single arrow S to V, a single arrow V to T, and also numbered arrows S to T. The composite through V is called the limit. At V all rows are unrestricted. At S its current extension, the current V row and the numbered terminal extensions are arbitrary. The terminal extension through V is their U-limit. In particular the V domains are finite at every type too.

This is the usual ultralimit-fork calculation of C. At T any finite tuple of approached parameters equals its limit tuple on a U-large set of indices. The entire extension of an abstract there is therefore the same on that set, with all fresh arguments allowed. At S and V use full current quantification.

Prepend one ground site R with an entrance to S. At a relational type freely prescribe

* an arbitrary ground current extension,
* a name for the S current extension and a name for the V current extension, evaluated in the actual extension by r,
* **one** ground name f for a terminal extension, evaluated at rₙ on numbered arrow n and at r on the limit.

Identify names up to forced equality. These domains are sets by type induction using bounded names. The consequence above gives precisely the required limit law. At R use the unrestricted current calculation. At S and V the entered objects have names, so take names for the two current calculations in the extension. At T use the ordinary terminal operation on the terminal names, with all bound arguments in the fixed finite domains. This is one name, independent of n, which gives the correct whole row at every reading by genericity. The calculation respects identity and substitution, including for sections and binders. Current singletons separate values. Equality of abstract bodies on all assignments entails equality on all rows, using the limit reading r itself to detect differing terminal names. This verifies Logical Equivalence and C. Boxes at R require current truth and forced necessity at S.

## Barcan and choice of orders

Suppose a condition forces a possible witness in the fork. Strengthen and choose its location and a name for it. A witness at V or T can be lifted in the extension to S, since all projections from S are onto. For an S object the list of numbered terminal readings takes values in a finite set. By 3 each bit of a fixed binary encoding of this list can be read at rₙ from a single coordinate or its complement. Strengthen again to fix the finitely many indices and signs. Decode these bits, with defaults on malformed codes, to obtain one ground terminal name. It gives the required limit as well by 2. Use the given names for the S and V rows with defaults outside the condition. This is one R object witnessing the required possibility. This proves Barcan at R, and surjectivity gives it throughout the fork. The argument only chooses an old object on a strengthening. No simultaneous lifting of an entire new family is asserted.

For Modal Well-Ordering choose a ground well-order currently, a name for one at S, any fixed one at V, and the same terminal well-order at every terminal reading.

## Where exact images stop

At R take any ground field D of tuples. Give it the table of its exact images. At S and V use names for the sets of the images of ground members. At T use the ground name collecting the terminal tuple names of all members of D. The consequence of 1 gives the required set at **each** reading. This table is rigid since images compose, and any tester necessarily covering every ground member covers the entire set of images in the extension. This also identifies every weakly rigid table at R by comparison with the exact one.

At S use the direct images of any current field on all immediate arrows, imposing the U-limit at the composite. This is persistent since each fixed transported tuple takes its limit value on a large set. It is weakly inextensible since a covering tester contains all the immediate images, hence also their limit by monotonicity. Thus S has Weak Rigid Comprehension. V and T have full direct images.

For n a natural number take the proposition pₙ true on numbered arrow n alone. At S every weakly rigid copy of the field of all these propositions has exactly their images at the numbered arrows and at the V current row. A tester may omit one unwanted tuple at any such row alone. Hence its terminal limit contains truth, while every member at V projects to falsity. The test at V omitting truth just at T defeats weak inextensibility there. This proves that S fails Tame Rigidity and Rigid Comprehension.

## Additional signs

At R a nonempty later component can be split over two incompatible conditions, using r for detection of the terminal component. Thus all atoms are current singletons and strong. In the fork singletons on any immediate row are strong atoms. Occupancy at the composite already gives occupancy on numbered rows, so these suffice. At R a nonempty S or V component can be thinned to a singleton on a condition with empty other rows. In the terminal component choose one member whenever inhabited, using the fixed finite domain order, and empty elsewhere. These thinnings are atoms wherever instantiated, proving necessary Self-Atomicity. The R scalar component supported on S alone has no atom below it. Current-only bits give Actuality everywhere.

For Rigid Power use a field of properties of propositions. At S there are countably many distinct propositions pₙ as above. Use R objects whose S current row is the singleton {pₙ} and all other rows empty. Each is a legal name. Their exact field at R is rigid. A new real selects a nonempty subfield of the S images with a rigid copy there, since all its members have the same empty later transports. Every transported rigid subpart of the R field uses a ground subset of indices, by exactness. The tester full except for omitting the newly chosen subpart at S is admitted by using its name. It refutes Rigid Power at R.
