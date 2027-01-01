# Self-atoms on a line of levels

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 1 January 2027.

**Test.** Suppose that at each site arrows have levels numbered by natural numbers. Every arrow u has among its continuations all arrows of its level and later. A singleton at the identity row on any particular tuple is admitted locally. For a self-atom W take an occupied u at its first occupied level. Its shift there is a currently instantiated atom. Hence this shift consists precisely of a singleton tuple at the identity and nothing else. Every other occupied row of W would show up at a nonidentity continuation. Thus W itself has only one occupied row with one tuple. If multiplication by any prefix is injective on continuations, every residual of such a relation is empty or another admitted singleton. Hence W is strong. The argument does not require that every singleton at a nonidentity row be admitted.

This gives necessary Self-atoms are strong atoms at all relation types in the following settings.

* **homogeneous-growing-chain**, unchanged. Apply the test at every tail before the homogeneity step. At each relational type every prescribed tail table extends backwards by empty rows. Hence necessary BF at relational types. The growing population refutes ordinary BF, as in the original calculation. The identity scalar and bottom coalesce at the next row, refuting ND.
* **full-clock-plain**. Use the full clock of [resets](proof-priority-resets.html) with the flag factor deleted, hence just addition of natural numbers. Individuals are fixed and countably infinite. All tables extend backwards, giving necessary BF. Arbitrary direct images compose and are admitted, giving necessary Rigid Comprehension. Singletons are strong since composition is injective on continuations. Use zero and top for constants, giving No Contingency. Both carriers are infinite, with ordinary counts. The same scalar collision refutes ND, and also Gallin comprehension since a persistent predicate with persistent complement cannot separate two coalescing inputs.
* **level-group**. This changes scalar Barcan while preserving necessary Strong Atomicity at t. Details below.

## A group at each level

Let G be the finite subsets of ω₁ under symmetric difference, written additively. Use a single object with chronological multiplication
$$
(n,a)(m,b)=(n+m,b)\quad(m>0),\qquad (n,a)(0,b)=(n,a+b).
$$
Associativity follows by retaining only the labels from the last positive level increment onwards, adding all labels when no increment occurs. Each prefix acts injectively and has precisely the entire tail from its own level as its range. Fix ω individuals, zero and top constants.

Use the supported-table argument in *Direct images and symmetries of words*. Independently at each level n permute the ordinal coordinates of G by g_n. The residual transformation after (n,a) is the tail starting at n, including g_n. Indeed in a continuation of length zero addition commutes with g_n, while after a positive increment the original label disappears. This gives both the multiplication law for residuals and their compatibility with composition of transformations.

A support fixes the entire zeroth level pointwise and pins a countable set of ordinals at each positive level. The tail transformations fixing any prefix include an allowed support subgroup at the destination. Take the identity permutation at the prefix level and all earlier levels, and use the remaining pins after that level. Thus shifts preserve admission. All terms use equivariant current operations on the shifted parameters, with intersections of finitely many supports. Singleton tests at the identity have a support since the tuple does. These give C as in the cited proof. Unions of a supported family are supported, giving Boolean Completeness. The direct-image table of a supported extension E is supported since relabelling its u-image gives exactly the image of the relabelled E at the relabelled u. Hence Rigid Comprehension, and Tame Rigidity by testing weak inextensibility against that direct image. Every scalar singleton is admitted by pinning finitely many ordinals. Prefix injectivity makes it strong. Apply the level test for all self-atoms. The one-object signature, infinity and collision arguments above apply unchanged.

For failure of scalar BF let u=(1,0). Every scalar arriving by u has a zeroth-level truth set invariant under permutations fixing some countable set. This fails for the local scalar true just on (0,{α}) for α in a fixed uncountable, co-uncountable subset of ω₁. The local scalar is admitted by the unrestricted zeroth level. The tester full except for demanding this invariance at u is supported, since u is fixed and existence of a countable pin is invariant under conjugation. It necessarily accepts every original scalar but fails universally there. Strong Atomicity here is restricted to t. Isolating a finite label by a pin need not isolate an arbitrary tuple on that row.
