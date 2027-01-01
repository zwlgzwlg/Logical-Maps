# A homogeneous chain of growing finite populations

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

**Theorem.** Even No Contingency for the signature and Converse Witnessed Possibility together with necessary Boolean Completeness at every relational type, necessary Rigid Comprehension, necessary Rigid Power and Arithmetic Necessitism allow necessary Potential Infinity of individuals without Possible Infinity of individuals.

The only change to the [full ω-chain](full-omega-chain-new-individuals.html) is the choice of the increasing sequence of population sizes. We need every tail to give the same answers to finitely many arbitrary closed tests of the full typed model, with no definability or absoluteness restriction on their truth sets.

## A tail lemma

Let Φ be a finite list of set-theoretic tests of an infinite strictly increasing sequence of positive integers, with ground parameters. In a forcing extension there is a sequence whose first entry exceeds any prescribed finite bound and such that each test gives a constant answer across **all tails**, interpreted in that one extension.

Fix a nonprincipal ultrafilter U on the positive integers. Force with trees of strictly increasing finite sequences having a stem, all nodes comparable with the stem, and a U-large set of immediate successors at every node extending the stem. Order by inclusion. The generic sequence is the union of the stems.

Every statement has a deciding refinement with the same stem. Mark a node at or beyond the stem if the subtree there can be refined with that node as stem to decide the statement. If U-many children are marked, U-many admit the same decision. Amalgamate these refinements to mark the node. This works because the child refinements are predense below their amalgamation. If the stem were unmarked one could therefore thin to a condition with no marked nodes beyond or at the stem, contradicting density of deciding conditions.

Apply this successively to all tests of the generic sequence, starting with empty stem. Let T be the resulting tree. Thin it so every suffix of every retained node belongs to T. Indeed, to extend a retained node, intersect the successor sets in T of its finitely many suffixes, including the empty one. Also insist on the prescribed lower bound.

Every tail of the generic through this thinning is itself generic for the original forcing. For a fixed deletion of d entries, extend a stem to length at least d, remove its first d entries in that condition and refine the resulting tree into any given dense open set. Restoring the d entries yields a valid refinement of the original condition, since the new tree extends the shortened stem. Thus the tail lies through a member of each dense open set. Conditions containing the same infinite branch are compatible by intersection above the longer stem, so the branch determines the generic filter and T belongs to the tail filter. Finally the finite deleted prefix is a ground object. The whole sequence and the tail generate the same extension. Thus the decisions of T have exactly the stated meaning.

## Application to C

For an increasing sequence r take the full ω-chain with individuals [0,r(i)) at stage i and inclusions as transports. Individuals named by the signature are 0, relations top. The interpretation at any later stage is exactly that of the chain built on the corresponding tail. This follows by induction on type, using all subsets on all future arguments, and then on terms. Apply the lemma to the first-stage truth of any finite list of signature sentences, including the closed instances P[c] for the requested CWP tests. At any later stage the names still denote the prescribed objects, so a possible such instance holds already at the initial one, giving its existential conclusion.

For clarity, the remaining verdicts follow for every strictly increasing r.

* Each current extension is arbitrary. All ordinary choices and transversals exist. Choose one witness per inhabited row for Intensional Choice. Joins are rowwise unions. An atom consisting of one tuple at one row transports to another such atom or bottom.
* Every tuple field has a rigid exact-image table. Conversely a rigid field has precisely these images by testing against that table. Any part of an image lifts by inverse image in the original field, so the rigid power also has exact images.
* Every later scalar is the restriction of an earlier truth set. Thus BF holds at t, whereas a test requiring membership in the old individual range fails BF at e.
* Ordinary successor iterates exhaust the Frege numbers at every type by the availability of their actual set as an induction test. Each iterate counts the corresponding finite size by deletion. Their transports are precisely the same iterates at each target, so the number field is rigid. Propositions are infinite everywhere. Each individual domain is finite, yet arbitrarily large finite sizes occur from every stage, giving the two individual signs.

This supplies every finite fragment, including arbitrarily many demands of the individual Infinity Schema. A finite contradiction in the many-sorted presentation of C would persist in the forcing extension. Hence compactness yields the entire theory in the ground. No absoluteness of full typed truth between ground and extension is used. Only finitely many symbols need be treated at once, with identical interpretations by type.
