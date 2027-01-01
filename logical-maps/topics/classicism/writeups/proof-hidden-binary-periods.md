# Weakly rigid copies before a hidden block

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

Vary [One hidden block](proof-blocks.html) by requiring support on the nonterminal rows as well. This gives necessary Weak Rigid Comprehension without losing Intensional Choice at the first site. At the second site an atom splits when instantiated, and Atomicity fails as well.

## Domains

Use the line S → H → T with one arrow for each comparable pair. At T individuals form infinitely many disjoint countably infinite blocks, one distinguished block L a copy of the integers. The other blocks are ordinary. At S and H take just the ordinary individuals. Transport individuals by inclusion, and use top relation constants and any fixed ordinary individual. Relations are given by sets of local argument tuples at all remaining rows, with restriction for transport.

A pin consists of finitely many ordinary blocks, fixed pointwise. The other ordinary blocks can be permuted both among themselves and internally. In the first two rows allow translations of L by multiples of some d = 2ⁿ, with n any nonnegative integer. Impose these conditions on each extension.

* At T use all block-preserving permutations, allowing any finite set of blocks, even L, to be fixed pointwise.
* At H both rows must be invariant under the ordinary permutations off a pin and the permitted translations for some d.
* At S both the current and the H rows must be invariant under ordinary permutations off a pin and translations by multiples of some d. The T row must be invariant under **all** block-preserving permutations fixing some ordinary pin, including interchanges with L.

Actions on relations are induced by transport of their rows. On S and H use the ordinary group together with translations on L. These preserve all the indicated supports, and admitted continuations remain admitted. Finite lists of parameters have a common pin and a common permitted period by taking unions and least common multiples. Thus each current computation is equivariant with respect to its required group. At T in computing a term from S only the T restrictions of its parameters occur, and so the full interchange symmetry at T applies. This verifies closure under abstraction with all local arguments, including quantifiers and boxes, and gives the substitution equations by restriction. Singleton tests on a current row are admitted and all rows are tested for equality. This gives C. All scalar rows are free, hence necessary Strong Atomicity at t.

## Weakly rigid copies

The H field and its direct image on T give a rigid table for every admissible H field, by equivariance. Terminal fields are already rigid. At S start with a current extension E, and use its exact image at H. That image inherits the ordinary pin and translation period of E by equivariance of restriction. For the T row let A be the terminal image of E. It has ordinary support M. Use the union B of all translates of A under block permutations fixing M, now allowing L to move.

B is the **least** terminal extension permitted from S containing A. For let C contain A and have ordinary pin N. For x in A, choose an ordinary pin P of x as a tuple at T, possible because the tuple came from S. If g fixes M pointwise but may move L, first use an ordinary permutation fixing M to match g on P except that an image L is replaced by a fresh ordinary block outside N and g[P]. Then use a permutation fixing N to send that fresh block to L with the prescribed internal bijection and leave the other images unchanged. The first step keeps x in A, the second keeps it in C, and the result is gx. This proves minimality.

Thus the proposed S table contains all images of its current members and lies below every test necessarily covering them. It is weakly rigid. This proves necessary Weak Rigid Comprehension at all three sites.

## Choice and atoms

At S every nonempty allowed extension at a single row contains a tuple whose singleton at that row is allowed from S. For the first two rows use the tuple's own support and period. At T, if necessary, swap L with a fresh block off the given extension's pin and the tuple's other support blocks. The translated tuple is still in the extension and now admits an ordinary pin. Consequently Strong Atomicity holds at S and choosing one such tuple at each row gives Intensional Choice there. At any site every self-atom is an atom. It must have just one occupied row, with just one tuple there, since otherwise its first occupied row sees a nontrivial split. The resulting single-row singleton is strong.

Barcan at relational types fails at S. At the H row reject the unary individual predicate empty at H and holding just of the block L at T. Accept everything elsewhere. The rejected object is fixed by the H group and cannot be the image of any S object, since its T extension has no ordinary pin allowing interchange of L.

At H the predicate empty at H and holding of L at T has no atom below it. Any nonempty permitted subset contains a progression of step 2ⁿ, which can be split by doubling its period. But now consider the **property of unary individual predicates** with empty H row and with the three residue classes modulo 3 on L as its only T members. These three predicates exist at T by pinning L. Their set is invariant, and every permitted translation group acts transitively on it because 2ⁿ is coprime to 3. This is an atom at H which splits at T when instantiated. Thus both Atomicity and Atoms are Self-Atoms fail at H.

## Releasing the block at H
