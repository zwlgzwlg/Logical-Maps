# Unique retractions and decorated branching

Use the action semantics with extension profiles, writing kh for first h, then k. Individuals are singletons. Recursively, a relational entity X at i assigns to each outgoing h a subset X_h of the admitted argument tuples at its target, subject only to the restrictions specified below. Transport is (hX)_k=X_{kh}. Equality is whole-profile equality; entailment is rowwise inclusion. Interpret constants by transport on the rooted unfolding.

For C closure, the lambda row at h is the extension of the body with transported parameters. Thus two arrows to the same target giving identical entire transports of all parameters give identical lambda rows. We verify the restrictions using this criterion. Profiles supported on one tuple at one arrow, whenever admitted, are atoms by rowwise inclusion.

## Atomless sections with a unique retraction

Use three objects, represented for constructing the category by sets S_0={$\ast$}, S_1=S_2=2^ω. Include identities and all constant maps between these sets. Include also two nonconstant maps a,b:1→2, respectively the identity on bit sequences and the flip of bit zero. There are no other arrows. This is composition-closed. Write z_i:i→0 for the unique map. This is another [base construction](finite-fork-over-unique-return.html). Take $a,b$ as the only nonidentity ordinary arrows, one return from each object and Cantor space for each entrance set. Postcomposition acts on these entrance values by the displayed maps.

Require that on constant arrows to each target, a profile's row depends on only finitely many bits of the constant value, uniformly over these arrows. Other rows are unrestricted. Postcomposition with a nonconstant arrow preserves agreement on the indicated bits; postcomposition with a constant ignores them. Consequently agreement on a parameter's bits gives equality of its entire transports. Finite unions give lambda closure. Transport preserves admission: precomposing a variable constant map leaves that map constant with the same value.

At 0 the only atoms, at every relational type, are single tuples at the identity. Indeed any occurrence on a constant arrow into 1 or 2 splits using a fresh-bit test and its complement, retaining the same tuple in both resulting rows. Multiple tuples at the identity can be separated by a singleton profile. The identity-only atoms are self-atoms since they are instantiated nowhere else.

The [coherent-return formula](finite-fork-over-unique-return.html) still gives Gallin comprehension here. The row testing whether the returned tuple belongs to the current field depends only on the target, so its bit pin is empty.

Every arrow from 0 has a left inverse, giving injective transport at every type. At every object the identity-only proposition witnesses vicinity. At 1 take p false just on b and q false just on a. All continuations of a give a or constant arrows, and similarly for b. Thus a witnesses □p∧¬q and b witnesses □q∧¬p, refuting .3 there.

## Atomless branching and an ND root

In this construction distinguish the local conclusions at 0, at 1 and at the added predecessor R.

Take objects 0,1 with generators s:0→1 and r_i:1→0 (i=0,1), imposing r_i s=id_0. The normal forms are the identities, s, r_i and s r_i. Multiply this category by the one-object group H of finite subsets of ω under symmetric difference.

Add an object R with endomorphism monoid of finite subsets under union. Arrows R→i are copies of the decorated arrows 0→i, with left composition inherited from the product category and trivial right action of all R endomorphisms. There are no arrows back to R. These rules are associative.

Require uniform finite-bit row dependence on the decoration at each base arrow, including union-monoid decorations. Left and right composition preserve agreement on bits, giving transport and lambda closure as in the construction with a unique retraction. Every occurrence splits by a fresh bit at fixed base arrow, proving necessary atomlessness everywhere.

From 0 all arrows have left inverses, proving the local implication from distinctness to necessary distinctness there. At 0 and 1 the proposition selecting the identity base arrow witnesses vicinity, since all its decorated arrows are invertible. At 1 the continuation cones of r_0 and r_1 are disjoint, with respective base arrows r_i and s r_i. Selecting the first cone gives a failure of .2.

At R a true proposition with finite pin P contains the proposition q selecting just endomorphisms disjoint from P. No arrow outside q can continue into q, by monotonicity of union and absence of return arrows. Hence q witnesses ND-necessity. Finally take a proposition testing absence of bit zero on arrows R→0, false elsewhere. At the empty-decoration arrow to 0 it is true but fails ND-necessity, since the invertible bit-zero flip falsifies it while preserving possibility of every current truth. This refutes the entailment schema at R.
