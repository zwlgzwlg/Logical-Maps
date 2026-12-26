# Independent pairs at terminal points

In ZFC this root has the necessary forms of Strong Atomicity, Barcan, Boolean Completeness, Rigid Comprehension and both rigid power principles. Intensional Choice and Relational Choice both fail.

## The action

Take one root with countably many exits to separate terminal points. The only further moves are identities. Each terminal has three individuals $\ast$, 0, 1 and the ordinary full typed hierarchy. Root individuals are sequences of terminal individuals eventually equal to $\ast$. Exit i projects to coordinate i. Use the product group of independent swaps of 0 and 1 at the exits, fixing $\ast$. These permutations act as symmetries of the diagram. Only the exits and identities are modal arrows. Interpret individual constants by the constant $\ast$ sequence and its projections, and relational constants by top.

At a root relational type take an arbitrary family of current argument tuples and one terminal relation of this type per exit. Require the current family to be invariant under all swaps outside some finite set, and require each terminal component outside that set to be invariant under its own swap. (For propositions the components are bits.) The product group acts by relabelling the current family via its action on the lower types and componentwise on the terminal relations. Read the family at the root. Exit i projects to the indicated terminal relation. In particular every object has finite support, each projection is equivariant and all projections are onto, by prescribing a single coordinate.

Interpret abstractions at all the displayed rows. Induction on the terms gives equivariance, since application is by local membership, each quantifier ranges over a domain carried bijectively onto itself, and necessity reads all exits and the identity, commuting with relabelling. The union of the parameter supports is therefore enough for both restrictions, also for a formula quantifying over the whole type of parameters. Abstraction commutes with exits by construction. The rows separate literal objects at every relation type. These facts validate the usual typed semantics and Logical Equivalence, including on fresh terminal arguments. Any supported current extension has a representative with empty terminal rows. This gives, in particular, singleton tests for equality of whole values.

## Atomicity, completeness and rigidity

* Any occupied row admits the singleton of one of its tuples supported only there. At the root this uses the support of the tuple, at an exit just that coordinate. This is an atom and each of its images is an atom or zero. Thus Strong Atomicity holds throughout. Grz holds throughout since any truth true at an exit stabilizes there, and if true only at the root it cannot return after loss.
* Boolean joins are taken row by row. For any current family of relations given by a predicate, a support of the family supports its union at the root and ensures the required separate swap invariance at the exits by equivariance. Barcan follows from surjectivity at every sort.
* Each current family has an exact spelling by putting its direct images on all exits. The support argument is the same. Exactness persists, and gives rigidity by persistence and the necessary-test criterion for inextensibility. Conversely any weakly rigid relation equals this exact representative. Weak persistence gives one inclusion, and testing against the exact representative gives the other by weak inextensibility. For such a relation $F$, every terminal subrelation of its image lifts to a rigid subrelation by taking the current tuples in $F$ projecting into it, then using their exact representative. The added support needed is just this exit. Thus the predicates of rigid and of weakly rigid subrelations are themselves exact, giving Rigid Power and Weakly Rigid Power. All these laws also hold at the terminals.

## Choice and representatives

The property with current family $\{\ast\}$ (the constant individual) and terminal extensions $\{0,1\}$ is necessarily inhabited. Any necessarily singleton refinement would distinguish a member of the pair at every exit. This violates the finite support requirement. Thus Intensional Choice fails already for individuals.

For Transversal take the property of having empty exit rows. Its extension has empty support and contains exactly one representative of each coextension class. At a terminal the extension already determines the entity, so Transversal holds necessarily.

For Relational Choice use the serial request for a member of any nonempty property of individuals, allowing any answer on empty properties. Consider the two sequences equal to $\ast$ except for 0 and 1 respectively at exit $n$. The representative with empty exit rows of this pair is invariant under the switch at $n$. Taking $n$ outside the support of a proposed selecting graph gives a contradiction, since that switch exchanges the two answers.

## Further properties

The proposition true only at the current observation is a true atom and becomes bottom after any proper move, so Strong Actuality and Vanishing Actuality hold everywhere. Its only possible occurrence is the current observation, so it witnesses ND-necessity of every current truth. Distinct terminal exits can settle opposite answers to one proposition, refuting .2 at the root.

Every proposition is fixed by the group, so all current tests of propositions are admitted. In particular, the property of being one of the standard Frege numeral iterates is admitted as well, since these iterates are fixed. The universal property of propositions is outside every such finite cardinality by finite adjunction and the infinitely many distinct exit propositions. This gives the Axiom of Infinity at $t$ at the root.

OpenAI Codex, prompted by Daniel Kodsi, 24 December 2026.
