# Symmetric paired sites with dense cuts

At W the construction gives necessary .3 and necessary Boolean Completeness on propositions, but 5-necessity exceeds two hats. Two hats still imply distinctness-preserving necessity at W. Even local Well-Ordering fails at W.

The starting points are [paired prefix cuts](paired-prefix-cuts.html) for .3 and [symmetric paired stages](symmetric-integer-paired-stages.html) for joins. All external constructions use ZFC.

## Order and maps

Use a dense order I of cardinality the continuum, with that many points above each point. Require a point strictly between any countable lower and upper bounds separated by strict inequalities, allowing either side empty. Require also that every countable partial order isomorphism extend to an automorphism of I.

For existence grow orders of size continuum for ω₁ stages, taking unions at limits. At each step insert witnesses for the countable cuts of the preceding order and continuum many points above it. Track all countable partial order isomorphisms of the preceding order, including all previously tracked maps with their extensions, even if the latter are now uncountable. Extend each map to contain the preceding order in both its domain and its range. One may add a fresh point of the ambient order in any prescribed cut. For each missing input insert a fresh output above the images of all smaller arguments and below those of all larger arguments, and do the inverse construction for missing outputs. Different maps extend independently, retaining old prescriptions. Take unions of tracked maps at limits. There are at most continuum many tasks per step. Every countable partial isomorphism on the union occurs at a bounded stage, and its tracked extension covers both sides of the final order.

At W take auxiliary pairs indexed by I. At V use the same pairs and also continuum many unordered singleton blocks. These sites index arrows only. From either core object to either allow maps sending distinct blocks to distinct blocks with these conditions.

* An initial segment of ordinary pairs survives, each carried bijectively to an ordinary pair, with strictly increasing target indices.
* Every other block maps constantly to one member of its target block. If this block is ordinary, it lies strictly above every surviving image. There is no ordering constraint among the collapsed outputs.

The empty and full initial segments are allowed. The composite has as survivors those surviving both steps, an initial segment. Any image from the remaining blocks either lands in the second map's collapsed part or continues strictly above the composite survivors. This proves closure. At each target take as group G all order automorphisms of the ordinary indices, with arbitrary flips of pairs and permutations of the singleton blocks.

A countable prescription on whole blocks extends whenever it satisfies the stated requirements on those blocks. Choose a cut point above the specified surviving source indices and below the specified collapsing ordinary ones. Choose a second cut point similarly on the target, counting ordinary outputs of source singletons among the upper bounds. Use an order automorphism extending the prescribed surviving index matches and matching the two cut points. Restrict to the open lower segment at the source and implement the prescribed orientations. Complete the collapsed part with distinct unused blocks above the target cut.

Finally add objects T₀,T₁,… with a unique arrow from each core object to each Tₙ and one arrow Tₘ→Tₙ for m≤n. There are no returns. Composition to these objects is by uniqueness.

## Interpretation

Use one individual throughout. At every object a relational entity has one row per outgoing arrow, a subset of the full product of the target argument domains defined at lower types, or a bit in arity zero. Rows into the chain are unrestricted. Impose two requirements on core rows.

1. A countable pin of source blocks suffices. Two arrows to the same target agreeing on its sites have the same row.
2. For a target automorphism π, the row at πf is the π-translate of the row at f by the typed actions on the arguments.

Transport is precomposition. The image blocks of a pin pin the transported entity. Equivariance persists, and agreement on a pin gives equality of the entire transported entities by considering all continuations. The automorphism arrows act bijectively at each type. Truth and application use current rows, and identity compares entire entities. Every current set of tuples invariant under the pointwise stabilizer of a countable pin is represented. On endomorphisms agreeing with an automorphism on the pin use the corresponding translate, and use empty rows elsewhere. The value is independent of the automorphism chosen. At a chain object every current set is represented.

As in the symmetric construction, evaluate an abstract at f using the transported parameters and all target arguments. The union of the finitely many parameter pins suffices, and the group law gives equivariance by induction, including quantification over each whole target domain. The interpretation commutes with transport by composition, giving substitution and beta and eta rowwise. All individual names take the sole individual and all relational names are top. This gives H, and each H-provable equivalence gives identical abstract rows at every arrow and tuple, validating Logical Equivalence and hence C. Necessity tests all arrows by equality to top.

For two arrows from one core object, let g have no more surviving pairs than f. On any countable pin one can follow f by a map agreeing in composite with g. Require the g-survivors among the pinned pairs to survive on their f-images and map as g requires. All other prescribed blocks must collapse, their ordinary input positions above the prescribed survivors. In particular a block already collapsed by f only requires one output value, and all specified images are in distinct blocks. Apply the extension property. Arrows into the chain are comparable with one another and factor through any core arrow from the same source. Thus one cannot respectively settle p while falsifying q and settle q while falsifying p, by using the pin of the proposition that was settled on the less collapsed arrow. This gives necessary .3.

## Joins

At either core object let E be the current extension of a property of propositions with countable pin S. Then E is invariant under pointwise fixation of S. Set J(f) true just if some x in E is true at some k with the same target and k|S=f|S. At chain targets use the pointwise union. J has pin S and satisfies target equivariance, and is an upper bound.

Given an upper bound b with pin P and a contribution x(k) to J(f) with x pinned by L, enlarge P,L to include S. We can find a source automorphism σ fixing S pointwise and a target automorphism τ fixing all blocks meeting f[S] pointwise such that f on P and τkσ⁻¹ on σ[L] extend together to an arrow r.

Here are the merging details. Merge the two countable lists of ordinary source positions over S, keeping all other positions distinct and putting all surviving inputs before all collapsed inputs. This is possible by merging the two survivor lists over the common survivors, then the two remaining lists over their common positions. The rules agree on S. Embed the result into I fixing the first list by countable cut realization, then use homogeneity to implement the second list by σ. Move extra singleton inputs off P as well. Merge the ordinary target positions in exactly the source order on surviving pairs. Above them merge the two lists of ordinary collapsed images in any order extending each list over the common images of S. This includes ordinary images of source singletons. Keep the first target list fixed, implement the second by τ, and move extra target singletons off the first target list. On the shared blocks choose identity flips. The countable prescription now extends as claimed.

Since σx belongs to E, we obtain

$$
 b(f) = b(r) \ge (\sigma x)(r) = x(r\sigma) = x(\tau k) = x(k).
$$

The final equality uses arity zero. For an arbitrary relation the target automorphism may move the tested tuple. This proves leastness for propositions only. At the chain all joins are pointwise, hence necessary Boolean Completeness at t holds. Also every internally countable family is externally at most countable, as the actual set of standard numeral iterates is an admitted inductive predicate by countable pinning. Countably many pins have countable union, so pointwise joins prove necessary Countable Boolean Completeness at all relational types.

## The modal separation

At W take Y on propositions accepting all at W and at the chain, and at V accepting just propositions admitting a pin of ordinary pairs alone. This is equivariant and empty-pinned. A proposition at V testing whether a particular singleton maps into a singleton at V admits no ordinary pin, by the extension property. So P = ∀z Yz fails at the inclusion h from W into V.

For each z at W let q demand a core endomorphism preserving all the pin pairs of z as pairs, without demanding fixed positions. This is an admitted truth. Where q is distinctness-preservingly possible, it is possible. Hence the pin pairs have survived and the transported z has an ordinary pin. This proves two-hat necessity of Yz. As in paired prefix cuts, two hats imply 5-necessity and 5-Barcan at t holds in C. Therefore P is 5-necessary.

Yet at h every true q at W is distinctness-preservingly possible. Given a true r at V take all ordinary pin pairs for q and r. Return by f from V to W fixing these pairs and sending r's pinned singletons to distinct later ordinary blocks. Follow by g from W to V fixing the same pairs and collapsing those later blocks to the respective singletons. The countable prescription lemma applies both times. Now fh realizes q and gf realizes r. This is precisely the return test for distinctness-preserving possibility at h. Thus P fails two-hat necessity.

At W two hats still imply distinctness-preserving necessity. Suppose q witnesses two-hat necessity of p. Let u require a core endomorphism preserving the pin pairs of q as pairs. At any a with u possible these pairs survive. Given a local truth r, choose a return to W preserving as pairs all the ordinary pairs in a pin of r and all the images of the pinned q-pairs, sending pinned singletons to distinct later blocks. On the q-pin the composite agrees with an automorphism by homogeneity, hence q holds. A further return restores the r-pin as above. Thus q is distinctness-preservingly possible at a, and p holds there. This makes u a witness for distinctness-preserving necessity.

There is no Vicinity at W. Any true candidate has a countable pin. At an ordinary position above it a collapse is possible keeping the pin fixed, and thereafter that pair cannot survive. Thus the true test of survival for that pair is no longer possible there.

## Additional signs

At any relational type, use continuum many bit sequences on ℕ any two of which differ arbitrarily late, for instance by repeating every bit infinitely often. For each use the profile full at Tⱼ precisely on its 1-bits and empty at both core targets. These labels stay distinct along every arrow. Arbitrary relations on the labels have target-only rows using the corresponding labelled tuples there. This works also for the families of all such relations on each finite power. Their actual members transport bijectively to the corresponding future members, so the relations are rigid and every local restriction is represented. Taking disjoint labels for ℕ and its full powerset with their ordinary structure gives Second-Order Analytic Necessitism as in symmetric paired stages. At e there is no such structure anywhere. The scalar labels give infinitely many propositions throughout. The orbit of the standard Frege numerals is an admitted inductive property by countable pinning, and each iterate counts its ordinary finite size by finite deletion. Hence the Axiom of Infinity at t holds necessarily.

For revised Mathematical Possibilism use the [bounded-individual calculation](paired-stages-with-zero-arrows.html). With one individual the inexact ordinal benchmark has at most the three threshold names for a well-order, a nonempty well-order and impossibility. The finite family of thresholds is an available induction predicate, successor stays within it and rigidity of a subfamily keeps future members in the finite disjunction of its current thresholds, giving closure under limits. Any infinite field contains a countably infinite subfield. All current subsets and graphs on the latter are admitted by countable pinning, so the subfield exceeds the benchmark, and its strictly smaller subsets are finite with finite powersets. Thus every revised-small complete Boolean algebra is finite. A finite set of d chain addresses gives a scalar interval isomorphic to the powerset of d, including d=0. The isomorphism is admitted by finite pinning. This works at each object.

## Failure of Well-Ordering

No well-order of the whole scalar domain exists even currently at W. Given its pin, move some unpinned ordinary index by an order automorphism fixing the pin. The tests that the corresponding pairs survive are distinct and permuted. The orbit of any moved point under the cyclic group generated by this automorphism is an admitted countable subset, on which the alleged well-order has no least member.

OpenAI Codex, prompted by Daniel Kodsi, 24 December 2026.
