# Injective entrances with root permutations

Work in ZFC. Change the root symmetry group in [injective entrances to old and new individuals](injective-entrances-to-old-and-new-individuals.html), keeping the upper objects of [one new individual at the upper point](one-new-individual-upper-point.html). The resulting root has Strong Atomicity and Barcan at all relational types and necessary Boolean Completeness. At an upper point Inextensible Comprehension and the implication from 5-necessity to ND-necessity both fail.

## The arrows and the domains

Let R and E each have countably many individuals, O those of E and one extra point $\ast$. From E and O use all injections to E or to the old part of O, together with permutations at O fixing $\ast$. From R take all injections to E and O without restriction. Take all permutations of R as its endomorphisms and as its symmetry group. Use no entrances back to R. At E use the full symmetric group and at O the permutations fixing $\ast$. These arrows compose.

At a relation type use rows on all arrows, with full local argument domains. Require finite pinning at the source (arrows with the same target agreeing on the pin have identical rows) and target equivariance (postcomposing by a symmetry acts on the row by direct image). Transport is by precomposition. The image of a pin pins the residual. Arrows agreeing on a pin transport the object identically by postcomposition. At the identity this implies invariance of the row under the pointwise stabilizer of the pin. Conversely, for an invariant current row on a given pin, propagate the row to each endomorphism agreeing on the pin with a symmetry by using that symmetry. This gives the same answer for all such symmetries by invariance. Use empty rows elsewhere. In particular at E every endomorphism agrees on the finite pin with a permutation, even when the map is not surjective. At O include the marked point in the pin. In particular singletons are available. Calculating terms on the transported assignments gives admitted rows because finitely many parameter pins suffice and target permutations relabel all local arguments, including quantified ones. Application takes sections, abstraction takes whole local tables. Composition gives substitution and conversion. Current classical evaluation gives H, and H-equivalence gives identical tables under abstraction, hence C. Interpret relational names by top and individual names by designated individuals at R, transporting the latter as parameters along each arrow.

## Boolean completeness

Use [amalgamation on pins](symmetric-integer-paired-stages.html) at all three
sites. Let $f,k$ have the same target and agree on a finite pin $S$. At source O
include $\ast$ in $S$, so arrows back to O are either both permutations or both
old-range injections.

For finite $T,U$ containing $S$ match each common image of $f[T]$ and $k[U]$ by
sending its $k$-preimage to its $f$-preimage. This fixes $S$. Send the unmatched
elements of $U$ outside $T$ and extend to a source permutation $\pi$. The rules
$a=f$ on $T$ and $a\pi=k$ on $U$ now give an injection on the combined finite
domain. Extend it to a permutation for loops at R and for the permutation case
at O. Otherwise extend it to an injection into the allowed range. From R to O
this may include $\ast$, with shared preimages matched as above. This proves
necessary Boolean Completeness. See also the [upper-site calculation by
representatives](one-new-individual-upper-point.html).

## Strong atoms at the root and Barcan

For a current member take its singleton, propagated by the new permutations, empty elsewhere. This is a strong atom, since all its occupied rows are related by symmetries and every proper entrance kills it. For an occupied proper entrance use the following finite extension of the pin. Keep the source pin, alter the map off it so its range covers a finite support of the chosen tuple and also $\ast$ when the target is O. Enlarge the pin by preimages of these points. Take the singleton orbit of this tuple on entrances matching that finite pattern up to target symmetry, empty elsewhere. It is a subrelation by the original pin. Any two occupied entrances align by a target symmetry even on the additional finite pin of any proposed subrelation, since the preimage of $\ast$ is specified when relevant. This proves atomhood. On a proper entrance the E case leaves a singleton propagated on maps ending at E. The finite marked restriction determines a single tuple up to symmetry at every occupied row, and any two extensions of this restriction still align on additional finite pins. The O case can survive only if $\ast$ is already hit by its designated preimage. Then it survives only on the group at O. Hence every residual is an atom or bottom. Permutations of R preserve atomhood and merely relabel this argument. This proves Strong Atomicity at R.

To verify Barcan at R, consider a possible counterexample to the universal claim, with a witness at the target. For a proper entrance, replace its map by a bijection $f$ to the same target agreeing on the finite pin of the tested property. Its entire extension at that target is therefore unchanged. To lift a target relation b, pull back its finite pin along f. Use at each proper entrance the row of b at a continuation whose composite with f agrees on that pulled-back pin, or empty if none. This is unambiguous, equivariant and finitely pinned. Use empty rows on all root permutations. Its f-image is b. Individuals lift directly, and root permutations are invertible. This proves local BF.

## The obstruction at E

Changing the root symmetries leaves the upper objects intact. The [missing-marker lemma](one-new-individual-upper-point.html#missing-marker-lemma) for the inclusion $E\to O$ and any injection back therefore gives the same failure of Inextensible Comprehension at $E$ for the universal individual property. This refutes its necessity at the root.

At E take p true exactly at E. No ND guard works since every true guard can be restored by returning from O. Yet p witnesses its own two-hat necessity. At any move to O the true test supported on O permutations becomes impossible on leaving that group, so its possibility entails the falsity of the transported p. The latter is therefore not ND-possible there. Since two-hat necessity implies 5-necessity, $p$ is 5-necessary. These two failures refute the corresponding necessities at R.

At E the scalar supported on maps to O is an atom. Any two such maps agree up to a target symmetry on any prescribed finite pin. Its image at the inclusion into O is true, yet properly contains the nonzero scalar supported on permutations at O. Both permutation and old-range arrows lead to O, and the former are detected by the image of $\ast$. Thus necessary Atoms are self-atoms fails already at t.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.
