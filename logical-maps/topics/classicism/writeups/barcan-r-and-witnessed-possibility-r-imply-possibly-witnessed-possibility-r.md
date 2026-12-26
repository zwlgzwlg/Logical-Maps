# Three variants of witnessing in trees

## Installing witnesses on independent branches

Use the [binary subtree argument](folded-finite-actions.html).
For a finite list of Witnessed Possibility instances, mark the first
height where each pure existential antecedent holds at the root, if
ever. Take a larger height leaving enough levels above the marked
heights to assign a separate branch to each request. Within that branch
go down to a copy of the tree at its marked height. Every antecedent
true at the large root has a witness in its assigned copy. Purity means
that naming those witnesses leaves their truth unchanged.

There are two checks on the copies. Relational assignments must extend
independently to the root. In a full model it suffices that composition
with each selected entrance is injective on the outgoing arrows there,
with images disjoint between copies. This permits independent prescription
of all rows of a constant, even one occurring in many requests.
Individual assignments must also lift simultaneously. With singleton
individuals on ordinary vertices this is automatic. For variable
individuals one may choose all the copies at a common depth instead.
Color heights by the finite vector of antecedent truths. Pick two
equal colors far enough apart to fit the desired copies of the shorter
tree. Then check the joint map on individuals at that depth.

Finally take the [ultraproduct over finite lists](ultraproduct-finite-binary-trees.html)
to get the whole schema and the signs common to every factor. In
particular all types are finite in the factors if each has only finitely many
arrows and finite individual domains.

The two ways to identify values below a leaf use the same frame
calculation. Without loops a strict continuation goes to a higher
level, so a final occurrence witnesses Grz, and the identity singleton
vanishes after any strict move. This applies also to the
[single terminal arrow merging individuals](finite-branch-individual-collision.html).
With parallel arrows a relational name cannot see their difference.
With a single merging arrow it is an individual name that cannot
realize the hidden possibility.

## A fork hidden below each leaf

From each leaf put one arrow to its own new Y, two parallel arrows from Y to its terminal Z, and just one arrow to Z from the leaf and each ancestor. Thus the two arrows collapse on precomposition with the leaf entrance. There is a unique arrow to Y from each ancestor too. No other arrows are added. The disjointness and injectivity requirements hold since every tree vertex has just one arrow to each reachable object. Use singleton individuals. All sorts are finite.

Every frame on outgoing arrows is a finite partial order under continuation. Indeed there are no nonidentity loops and each nontrivial continuation strictly increases the vertex level. This proves necessary Grz by taking a maximal occurrence of a truth. The identity singleton never returns once lost, giving necessary Vanishing Actuality. Every relational atom is a tuple at one arrow. At an occurrence the only continuation preserving this arrow is the identity, so it is still an atom there. This gives necessary Atoms are self-atoms at every relational type. But at the root the proposition true only at the arrow to one Z pulls back at Y to a pair of arrows. Hence Atoms are strong atoms fails already at t.

Let T assert that there are exactly two propositions. This holds exactly at the terminals. Use the pure matrix

$$
Q(x)=[\text{there are exactly eight propositions}]\land\Diamond(T\land O(x))\land\Diamond(T\land\neg O(x)),
$$

where O is instantiation or x itself at t. At Y there are three outgoing arrows and all their subsets, giving eight propositions. Set x full on one exit and empty on the other. Thus the root satisfies ◇∃x Q(x). For any fixed relational constant c of the signature, its rows agree along the two continuations from Y by the composition rule. At each leaf there is only one terminal arrow, so the two possibilities cannot both hold. All other tree vertices have more than three outgoing arrows. At the terminals there are only two propositions. Thus □¬Q(c), refuting Possibly Witnessed Possibility. The assumption that some relational constant is available is exactly that in [[signatures|the signature conventions]].

## Countably infinite individuals instead

Use the same categories and take the external natural numbers as the individual domain everywhere. Fix a bijection from the naturals onto their square. Use its two projections as the left and right child maps, and use identity on the leaf-to-Y and two Y-to-Z arrows. The common composites to Z agree. At each fixed tree depth the map taking an individual to the tuple of all its images at that depth is a bijection onto the product, by induction. Therefore any prescriptions for one individual constant on the chosen disjoint subtree roots at that common depth are simultaneous. Distinct constants can be treated independently. The other type domains are full. At every point the individual domain is infinite with every current subset admitted. Standard finite cardinalities form an admissible inductive collection, so the Axiom of Infinity at e holds necessarily. Keep all signs of the preceding construction except Finitude, whose role is replaced by this axiom.

## An involution at every vertex

Take instead the ordinary finite binary tree without extra terminals. Multiply the tree category by the one-object group of order two. Arrows into each descendant carry an independent group coordinate, composed by group multiplication. Use singleton individuals. At each chosen subtree root enter using the identity coordinate. Its outgoing arrows remain distinct under precomposition, and distinct selected subtrees have disjoint images. The model is finite and full. Along every arrow the action on each relational type is onto, since precomposition on outgoing arrows is injective and arbitrary rows can be extended. The singleton individual transport is onto too, so necessary BF holds. This same injectivity preserves each atomic tagged tuple as a singleton or bottom. Thus Atoms are strong atoms holds necessarily at every relational type.

For Irrecoverability at any vertex take a truth p and an occurrence at a descendant of greatest depth among all occurrences, with entrance h. If subsequent arrows lose p and then recover it, they cannot leave that descendant. Their composite is invertible. Hence every truth q local to the selected descendant is still possible on recovery. This proves necessary Irrecoverability. At every vertex the proposition containing just the arrows with identity group coordinate is necessarily possible but nowhere necessary, refuting McKinsey. The identity singleton is a truth that is not ND-necessary because the nonidentity loop is reversible. Nor is it two-hat necessary, since after the loop every original truth is ND-possible by reversing that loop, whose own inverse makes any local truth possible again. The established Finitude implication from 5-necessity to two hats therefore refutes Truths are 5-necessary. The same reversible loop refutes Grz directly on the identity singleton.

## Barcan implication independent of the constructions

Under BF at every type, move each existential quantifier out of the possibility in ◇∃x₁…∃xₙ P by dual BF at its type. At each step earlier extracted variables are current parameters for the next instance. This gives ∃x₁…∃xₙ◇P. Apply Witnessed Possibility to the pure matrix ◇P and the original tuple of distinct constants. It gives ◇◇P(c₁,…,cₙ), hence ◇P(c₁,…,cₙ) by 4. This proves Possibly Witnessed Possibility. The argument uses BF at e when individual variables occur.

OpenAI Codex, prompted by Daniel Kodsi, 24 December 2026.
