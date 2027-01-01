# Partial singletons and binary partitions

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

## A stock of partial singleton predicates

**Theorem.** In C, local Intensional Choice and local Rigid Comprehension imply that necessarily, if scalar Atomicity holds then Atomicity holds at all relational types.

Fix a tuple type. Take a rigid predicate D presently holding of exactly the predicates on such tuples that necessarily have at most one instance. By weak inextensibility all D-members necessarily retain that property throughout, using 4.

At every visit every tuple satisfies some member of D. Otherwise ask by Intensional Choice for a tuple missed by all D-members whenever there is such a tuple, with an unrestricted choice elsewhere. Use the polyadic form of Intensional Choice. The resulting necessarily single-valued predicate belongs to D now, hence throughout. At a visit with a missed tuple this contradicts its own specification.

Now work at any visit with scalar Atomicity and let F be possibly instantiated. Some current d in D meets F somewhere. Otherwise every current d necessarily misses F, so by weak inextensibility of D **there**, every D-member misses F everywhere, contrary to the preceding paragraph. Choose a scalar atom below the existential closure of the intersection of d with F. Retain just that intersection on the atom. This is a nonzero relation below F and an atom, since any two disjoint nonzero parts would have disjoint nonzero existential closures below the scalar atom by uniqueness of the tuple.

## Constant terminal rows before a line of binary partitions

**Theorem.** In `depth-exits`, Atomicity holds at the root, and Self-Atomicity, Rigid Comprehension, Boolean Completeness and Intensional Choice hold necessarily. Rigid Power fails at the middle site.

There is one arrow R → H, exits H → T indexed by binary sequences x and the corresponding distinct composites from R. These and identities are all arrows. Individuals are the positive integers and one dummy 0 at all sites, with identity transports. Take constants 0 and top.

Use automorphisms of the rooted binary tree acting on the sequences, fixing individuals and acting trivially on T. Depth n support means invariance under the subgroup fixing every node at level n. This group acts transitively on each cylinder of length n.

Take all extensions at T. At H give the current extension and a terminal extension at every x, requiring the whole table to have some finite depth support. The terminal extensions therefore vary just on a finite level partition. At R use the same finite depth support rule on all three rows, with the additional requirement that the terminal extension be **constant** across x. Thus the H current row is allowed finite depth support even for a relation coming from R. Transport is restriction.

Actions are induced on tuples and tables, relabelling exits simultaneously. Finite depth supports are preserved by the group and combined by taking a maximum. Every term operation on all local arguments is equivariant, so abstraction preserves these supports. Terminal computations on parameters from R are constant because all their entered values are constant and the terminal structure is fixed. This proves the term and substitution clauses. Singletons at a current row are admitted, and table equality is separated by the observations. This gives C.

For every current field take direct images on all rows. These have the same support by equivariance. From R every tuple has constant terminal image, so the extra condition is respected. Direct images compose and therefore give rigid copies. Conversely every rigid table is exact by comparison with this copy using weak inextensibility in both directions. Rowwise unions of current families preserve support by equivariance and preserve constancy from R, proving Boolean Completeness.

At R and H choose one tuple on each inhabited nonterminal row. Each choice has finite support. At H choose one terminal tuple per inhabited cylinder of the defining partition, at R one for the constant terminal extension. This proves Intensional Choice. Restricting to one such row, or one occupied cell of the terminal partition, with one tuple gives a self-atom. At R these singletons also give atoms, since the terminal row must be constant. At H the scalar supported on the exits alone contains no atom since every occupied cylinder there splits. Propositional Barcan fails at R by rejecting at H just one proposition nonconstant on the exits, with full extensions on the other rows. Actuality holds throughout by isolating the identity row.

To see the failure of Rigid Power, at T write pₙ for the singleton predicate of n, including p₀ for the dummy. At H form the field E of unary predicates with empty current extension and terminal value pₙ on one cylinder of length n, p₀ elsewhere, for all positive n and all such cylinders. This field is invariant. Let F be its exact table. At each exit its image contains all pₙ. There the field Y of just the positive pₙ is a rigid part of F.

No current rigid part of F becomes Y at any x. Its H field would be a subset of E supported at some depth m. For n > m it would have to include the predicate for the length n cylinder containing x to supply pₙ. An automorphism fixing level m can move this cylinder to another one, so the field also supplies the dummy at x. Hence a tester accepting everything currently and rejecting just Y on every exit necessarily accepts all current rigid parts of F but misses one later. This refutes weak inextensibility of the field of rigid parts.
