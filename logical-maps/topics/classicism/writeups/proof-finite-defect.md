# Choosing on a countable pin

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

**Theorem.** In C, necessary Intensional Choice and necessary Rigid Comprehension can hold together with No Pure Contingency, necessary infinity at both individual and propositional types, and failure of both Atomicity and Self-Atomicity even on propositions. Necessarily, atoms, strong atoms and self-atoms coincide at all relational types. Relational Choice fails. No large cardinal is required.

In Dorr's symmetric range-gap construction, allow countable pins and let a map identify only finitely many pairs of labels. This leaves enough unused labels in the image of one enlarged pin to supply every choice. The point requiring care is that two injections on disjoint domains may together identify infinitely many pairs.

## The setting

Take an uncountable set A of labels and one site. Individuals are the natural numbers, fixed by all moves. Tag-zero moves are all permutations G of A. Tag-one moves are all maps A to A whose nonsingleton fibres together contain only finitely many points. Under composition keep the larger tag. The maps are closed under composition since the preimage of a finite set is finite. Write e for the identity map with tag one. Take 0 and top for constants.

At each relation type use all tables X of extensions on the already defined argument tuples satisfying both of the following conditions.

* X(gh) = g[X(h)] for every g in G.
* For some countable S, called a pin, X(h) depends only on the tag of h and its restriction to S.

The current extension is the identity row. Transport by a gives (aX)(h) = X(ha) with pin a[S]. Agreement of two arrows on the pin and tag therefore gives literal equality of their transports. Permutations fixing a pin fix its object. Evaluate terms at each arrow on transported parameters and all local arguments. Equivariance follows by change of bound variables, the union of the parameter pins suffices, and the equations commute with transport by associativity. A current singleton is available by using its translates at permutations and empty rows at tag one. This gives literal identity. Agreement of bodies at every assignment gives equality of whole abstract tables, so the action interpretation validates C. The one site gives No Pure Contingency.

## Choice

Take a necessarily inhabited request X pinned by S. Enlarge S to T by adding countably infinitely many labels. For each orbit of restrictions to T with tag under postcomposition by G, fix an arrow u representing it. Choose a witness in X(u) with countable pin P. Since u identifies only finitely many pairs, u[T] outside u[S] is infinite. Some permutation fixing u[S] moves P inside u[T]. It preserves X(u), by the two conditions. Use the resulting witness at u and its translate for each translate of the data at T. The translate is unambiguous since permutations agreeing on u[T] agree on the new pin of the witness. This is a single T-pinned equivariant choice table. The size of the orbit set is immaterial.

For Relational Choice ask for a member of any inhabited current property of propositions, with a default otherwise. This actual request is invariant and can have empty rows at tag one. For distinct labels a,b let q(a,b) test equality of their images under the move. The test determines the unordered pair, by the available single identifications. Choose three labels a,b,c outside the selector pin. The current property with members q(a,b),q(a,c), their translates on permutations and no other rows is fixed by interchanging b and c, but neither answer is fixed.

## Rigid Comprehension

Given a current extension D with pin S, write a ~ h for equal tags and agreement on S. Put Y(h) equal to the union of a[D] over a ~ h. This is equivariant, pinned by S, and currently D since permutations fixing S preserve D. It is persistent by composition.

At h let Z with pin N necessarily accept each member of Y(h). Fix k and a proposed member b x of Y(kh), with b ~ kh and x in D pinned by M. For k a tag-zero permutation use its inverse to see that b x belongs to k[Y(h)]. Otherwise we construct a ~ h and j agreeing with k on N and tag such that ja agrees with b on M and tag. This suffices since b x = j(a x) belongs to Z(j) = Z(k).

Set a equal to h on S. On M outside S we must assign distinct intermediate labels outside h[S]. Write B = N ∪ h[S]. For each distinct requested output b(m) in k[B] outside k[h[S]], give one such m a preimage in B under k as intermediate label. Assign all unassigned m distinct fresh intermediate labels outside B. The partial assignment extends to an arrow a with the tag of h, since its prescribed domain and range are countable, and it is injective if h is a permutation.

Set j equal to k on B and prescribe j(a(m)) = b(m) on the new intermediate labels. Only finitely many new collisions can occur. Repeated outputs of b concern finitely many points. Outputs in k[h[S]] already occur in b[S], so these too concern only finitely many points outside S. Every other overlap with k[B] was handled by reusing its preimage. Extend j with tag one by injecting the remaining labels away from the prescribed range. This proves weak inextensibility at each h, as required.

## Atoms

Every occupation at tag one splits. Preserve the pin data and tag, then identify two fresh labels or keep them apart. The corresponding equality proposition cuts the table. An occupation at h of tag one also prevents self-atomhood, since the transported object remains occupied at e by eh=h, hence still splits. On permutations alone an atom consists of a current singleton and its translates. It becomes another such atom or zero under every move. A self-atom confined to permutations is currently occupied and therefore is an atom. The proposition consisting of the tag-one moves witnesses both failures.

There are infinitely many distinct equality propositions. At each counting type the ordinary finite successor iterates form an invariant current field, admitted by using empty tag-one rows. Induction therefore yields just the ordinary iterates, giving the asserted infinity signs.

## Evaluation

Use a single fixed individual and take the direct product of the move monoid with the additive group of integers. A table may depend on the integer as well as on the previous data, with one common countable pin. Require equivariance under permutations at integer zero. All preceding verifications remain valid, with the following details.

* For choice, keep the integer in the data at T. For rigidity include equality of integers in ~. The invertible case uses the inverse move including its integer. In the other case assign a the integer of h and j that of k.
* Tag-zero singleton atoms now occupy one integer each. They are translated to atoms or zero. Occupation anywhere on tag zero gives current occupation after an invertible move, so self-atoms there are atoms as well. The previous pair test uses only integer zero for the input property. The scalar Barcan test accepts everything on tag zero and on tag one accepts precisely the propositions fixed by e at integer zero. All transported propositions pass because e acts identically after a tag-one move. The proposition of having tag zero at the reading arrow fails the test on tag one as a fresh argument.
* The [one-individual bound](proof-finite-exceptions.html) applies. The three ordinal thresholds are closed under limits of rigid subfamilies by testing against the finite disjunction of identities to the present members. Every infinite current field has a countably infinite subfield on which all graphs are admitted by taking the union of its members' pins. In the power-closure test each strictly smaller part is finite and all its subsets can be coded on a finite part. Thus the small complete Boolean algebras are finite. The distinct tag-zero atoms at finitely many integers give the requisite finite intervals. This proves Mathematical Possibilism.

Only this last evaluation is counted. The individual infinity assertion of the first version is dropped.
