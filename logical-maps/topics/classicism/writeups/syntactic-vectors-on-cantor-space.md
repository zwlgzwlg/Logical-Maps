# Syntactic vectors over Cantor space

The first construction separates Maximalism and Barcan from Possibility+. The second, in the pure language, separates Barcan at the propositional type from Barcan at the individual type.

Use an arbitrary fixed signature Σ for M and the pure language for N. Add infinitely many fresh auxiliary constants of each admitted type, obtaining a language L∗. Write Sσ for the closed terms of type σ in L∗ modulo C(L∗)-provable identity. Application on S is induced by application of terms. In particular [A]=[⊤] iff C(L∗) proves A. These are syntactic classes, not classes under agreement at some complete theory. We use conservativity under adding constants, as in the background discussion of maximalization and the Completeness Rule.

## Domains

Let K be Cantor space, G its homeomorphism group, and $G_n$ the subgroup preserving each length-n cylinder setwise. Say an object with a G-action is supported if fixed by some $G_n$. A supported subset of K is clopen: $G_n$ acts transitively on each length-n cylinder. Conversely every clopen is supported.

Put Vσ=LC(K,Sσ), the locally constant maps into the discrete syntactic classes, with G acting by reindexing. All these maps are supported. Application of vectors is pointwise. We construct domains Dσ with equivariant projections πσ into Vσ.

For M put $D_e=\{0,1\}\times V_e$. For N replace $V_e$ here by the singleton consisting of the constant vector [a], for one auxiliary individual constant a. In either case project onto the vector. Put

$D_t=\operatorname{Clop}(K)\times V_t$,

again projecting onto the vector. The first component U of a proposition is its local truth set: truth at u means u∈U. Use the natural actions on these domains, with trivial action on labels.

Recursively $D_{\sigma\tau}$ consists of supported pairs (f,s), with s∈$V_{\sigma\tau}$ and f:Dσ→Dτ, satisfying

π(f(d))=s·π(d) for every d∈Dσ.

Use conjugation on functions and the indicated action on vectors. Application uses f. Projection returns s. Thus agreement of current extensions is not identification of relations.

Every relational vector has an equivariant lift: start with $r_t$(s)=(∅,s), and set $r_{\sigma\tau}(s)=(d\mapsto r_\tau(s\cdot\pi(d)),s)$. The displayed map of s is equivariant, so supported inputs give supported outputs. In M the same recursion starting with $r_e$(s)=(0,s) works for individual-valued types as well, if admitted. In N any additional individual-valued arrow domains are nonempty by constant functions lifted from an existing output, with the corresponding syntactic constant-function vector. Original signature constants in M receive lifts of their constant syntactic vectors. Auxiliary symbols need not be interpreted as object-language constants.

## Soundness for C

Here are the details, since arbitrary restrictions of higher domains or external intersections of clopens would not suffice.

Logical operations have their ordinary local Boolean truth conditions, literal domain equality for local identity (K or ∅), and local universal quantification takes the intersection over the admitted domain. Their vector operations are the corresponding syntactic operations pointwise. The local intersection for a supported predicate is supported: every homeomorphism fixing the predicate permutes the arguments and carries their truth sets along with it. It is therefore clopen. The logical operations are equivariant and compatible with projection, so their curried interpretations are admitted. If equality is presented by Leibniz's definition, local singleton tests are admitted: use local truth K exactly on the given argument, ∅ elsewhere, and constant syntactic bottom-predicate vector. Such a test is supported by the argument's support. Thus this definition also gives literal local equality.

Under an assignment, the vector of a term at v∈K is its syntactic class after substituting representatives of the assignment vectors at v for its free variables. For abstraction use the actual body-evaluation function on Dσ together with this syntactic abstraction vector. This prescription is well defined by substitutivity of provable identity, with capture avoided. Vectors are locally constant because each term has finitely many parameters. Structural induction gives projection compatibility (β for abstraction), and equivariance in the assignment. Hence each abstraction is supported by a common support of its finitely many parameters. This also verifies substitution and βη, including equality of the vector components in η.

Consequently the ordinary H axioms and rules are sound locally: the Boolean and quantified clauses are classical at each point, identity is literal and substitutive, and abstraction has the stipulated application behavior. For C's Logical Equivalence rule one must check more than local truth. Induct on C derivations. For a theorem equivalence the induction hypothesis gives agreement of the local truth sets under every assignment, also after varying all abstracted arguments. The syntactic abstraction vectors agree because the very same rule is available in C(L∗), followed by substitution of the remaining parameters. Thus the abstracted relations are literally identical, recursively through their function components as well as their vectors. This validates the rule without inferring provability from local validity. The analogous congruence check for theorem identities is identical. This gives C-soundness at every local point, using H together with Logical Equivalence.

## Distinctness and atomlessness

Each closed original-language term has the constant vector of its own syntactic class. Conservativity therefore gives every requested distinctness instance, including those with signature constants in M.

In both models every proposition other than bottom has a nonzero proper part. If its local truth set is nonempty, take a nonempty proper clopen subset and bottom vector. Otherwise its vector is constantly some nonbottom class on a nonempty cylinder. Keep that vector on a proper nonempty subcylinder and set it to bottom elsewhere. These are admitted propositions, and the claims about ≤ and strictness follow from the Boolean identities on both components. Hence atomlessness holds, and Atoms Are Self-Atoms holds vacuously.

## Barcan

At any type σ where every constant syntactic vector lifts, Barcan holds. Indeed suppose ∀x □Xx locally. Then Xd is literally top for every d. The local intersection is K. At each vector coordinate v take a representative F of π(X)(v) and an auxiliary constant b of type σ fresh for F. Lift the constant vector [b]. Projection compatibility gives C(L∗) ⊢ Fb=⊤. Generalizing the fresh constant gives C(L∗) ⊢ ∀x Fx, so the vector of ∀x Xx is constantly [⊤]. Thus the universal is literally top. This fresh-constant step is essential: universal truth at a component would not by itself give necessary universal truth.

This proves Barcan at every type in M and at t in N. In N take X of type et with constant local application value top and vector constantly [λx.x=a]. Compatibility holds since all individual projections are [a]. Yet ∀x Xx has vector [∀x.x=a], not [⊤], by the ordinary two-individual two-valued full model of C. Thus Barcan fails at e.

## Failure of Possibility+

In M choose distinct individuals d₀,d₁ with labels 0,1 and the same constant vector [a]. Use the pure instance P(x,y):=□(x≠y), consistent by the two-individual two-valued full model with distinct assignments. Its guard holds locally. But d₀≠d₁ has local truth K and syntactic vector constantly [⊥], so is not top. Consequently P has empty local truth set. Its vector is also bottom since C proves ¬□(a≠a). Thus P is literally bottom, falsifying ◇P. There are no individual constants in P, so exactly the same instance defeats signature Possibility+. The two labels are genuinely distinct at the distinguished point, not necessarily distinct. The distinction between these two conditions is what makes the counterexample work.
