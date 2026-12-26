# Adding signature witnesses to class-reflecting surjections

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 26 December 2026.

At K, Logical Necessity and necessary Boolean Completeness at $t$ coexist with failure of Weakly Inextensible Comprehension at $et$. The preceding root has Rigid Comprehension and the same necessary scalar completeness.

Use [[symmetric-class-reflecting-surjections|Dorr’s class-reflecting surjections and scalar meet argument]]. The change is to allow independent prescriptions on finitely many disjoint word cylinders, including for individual names.

## The target K

Let A be countable with infinitely many infinite equivalence classes for E, all classes infinite. Use the monoid M of surjections h on A such that E(hx,hy) implies E(x,y), and the group G of automorphisms of E. Take the product with the free words on a,b. Following (u,h) by (w,k) gives (uw,kh).

Individuals are finite-range functions x from words to A. Their transport along (u,h) has value h(x(uw)) at w. A relation F has at each (w,k) a set of argument tuples, with current application at the empty word and identity. Require
* F(w,gk) = g[F(w,k)] for every g in G, acting by transport along (empty,g).
* A single finite N in A suffices for all words. At fixed w, the row depends on k only through its restriction to N.

Transport replaces F(w,k) by F(uw,kh). Postcomposition preserves the first clause and h[N] is a pin. These rules apply also at t, with one empty tuple.

For C, if two maps agree on the pin of an entity, at each fixed word they transport it to the same **whole entity**. For individuals use their finite ranges. For relations the agreement persists under arbitrary postcomposition. For an abstract evaluate the body on the transported assignment and all local argument tuples. The parameter pins suffice by whole agreement. Evaluation commutes with G since invertible arrows biject the domains and reindex the outgoing arrows bijectively. This gives the first clause, including for modal matrices. Sections use the same calculation after adjoining the supplied arguments to the parameters. Composition gives substitution and conversion. Distinct relation tables differ at some observation and tuple. Singletons are admitted by the rows testing equality with the transported entity. Hence whole equality has the required extensional separation and Logical Equivalence holds.

## Scalar meets

Let S be the current members of a property of propositions with pin N. Its pointwise stabilizer preserves S. Write I for the intersection of the truth sets of its members on words and maps. Put (w,h) in P just when (w,k) belongs to I for all k agreeing with h on N. This scalar is admitted, since left multiplication by a symmetry bijects the agreement classes and preserves I.

To see that any scalar lower bound q is contained in P, take (w,h) in q, a k agreeing there on N, and r in S. Use finite pins L,T of q,r containing N. Take a symmetry g fixing N and moving T outside L except for N. Take a symmetry b fixing k[N] and moving each class of k[T] missing k[N] clear of h[L]. Prescribe v=h on L and vg=bk on T. The prescriptions agree on the overlap. For reflection across the two parts, if h(l) and bk(t) are classmates, this class contains some k(n)=h(n) with n in N. Thus l and gt both belong to the class of n. Extend to a reflecting surjection by allocating each mentioned target class to its forced source class and distributing the unused classes so every source class has a target. Each source class can cover its assigned union extending the finite prescription.

Now (w,v) belongs to q, and g acting on r gives another member of S. Hence (w,vg) belongs to r. Pinning gives (w,bk) in r and symmetry gives (w,k) in r. This proves the meet claim and hence necessary scalar completeness in this one-object model.

## Failure at the individual type

Fix n in A. The current field X consists of x whose empty-word value is outside the class of n. Use the row testing that value against the class of h(n) at (empty,h), and full rows on all nonempty words. This is admitted. Suppose Y has current field X and is weakly inextensible. Enlarge its pin N to include n.

For each classmate m of n use the same test with both h(n) and h(m) excluded by class, again full at every nonempty word. Every current X-member necessarily passes by reflection. Thus Y lies below each such tester. Choose a fresh class D missing N and a classmate m of n outside N. A reflecting surjection k fixing N can send m into D by assigning D and the class of n to the latter source class and keeping the other pinned classes fixed. At (empty,k), Y still has extension X. The constant function with any value in D belongs to X but fails the m test there. This is impossible.

## Logical Necessity

Pure existential truth is the same at every visit. For finitely many witness requests choose tuples of current witnesses and separate the requests by prefix-free words, for instance baⁱb. For a named individual paste the required function on each of its cylinders, stripping the prefix, and use a fixed value elsewhere. The range is finite. For a relational constant paste its requested tables there and use empty rows elsewhere. The finite union of pins suffices, and equivariance is unchanged. Transport along the chosen word with identity map therefore supplies the exact tuple. This proves the witness direction, applying it also to negated matrices. Universal truth implies necessary truth at the constants by the single pure interpretation. Compactness in the action presentation gives all instances for any fixed signature, with the pure signs retained.


## A common pin

Fix a nonempty finite $F\subset A$. An object is pinned by $F$ if, at a fixed word, maps agreeing on $F$ transport it to the same whole object. For individuals it suffices that all values belong to $F$. For a relation it suffices that each row, at a given word, depend on the map only through its restriction to $F$. This gives agreement of the transported objects by postcomposition with every further arrow.

## The entrance

Put a new root $r$ before $K$, with only the identity at $r$ and one entrance $j$ followed by all arrows of $K$. Keep all domains and arrows at $K$ unchanged. Write $P_\tau$ for the objects at $K$ of type $\tau$ pinned by $F$. Use $P_e$ as the root individuals, projected by inclusion. At every relation type $\tau$ with product $D$ of root argument domains, take
$$
 \mathcal P(D)\times P_\tau.
$$
Read the first coordinate here and send the second to $K$ by $j$. For propositions $D$ contains just the empty tuple. The further transports are those at $K$.

Apply the [projection lemma](indistinguishable-pairs-at-an-exit.html#restricting-a-projection)
with just the tests for $F$. Agreement on $F$ is equality of whole
transports, so the lemma applies even with fresh arguments at $K$.

## Why every root extension has a rigid spelling

For any set $D_0$ of root tuples let its spelling have current extension $D_0$ and at every arrow $h$ of $K$ the row
$$
                         h[j[D_0]].
$$
All tuples entering from the root share the same pin $F$, whatever the size of $D_0$. Thus each such row depends only on the word and the restriction of the map to $F$. Postcomposing by $g\in G$ translates this row by $g$, as required. The full table is an allowed second coordinate. At every later step its extension is exactly the direct image of the preceding one. This gives persistence. At any point a tester necessarily accepting each current member accepts every member at every continuation since each is an image of one such member. This gives inextensibility, including for the empty tuple. All root types have Rigid Comprehension.

## Completeness and the failure after entry

The scalar order at the root is the product of a bit and the $K$ scalars pinned by $F$. The latter admit arbitrary pointwise meets since the same pin and the symmetry law hold for each table. With just one label in $F$ and no words the second factor is a single bit by transitivity of $G$. At $K$ the meet on the family’s pin proved above gives scalar completeness for all admitted families. This proves necessary scalar completeness. The failure at K exhibited by the test with a fresh class above therefore refutes necessary Weakly Inextensible Comprehension at the root, and hence also necessary Rigid Comprehension.

## Using both points with one signature

For any finite collection of Logical Necessity instances at $K$, first use the disjoint cylinders of the word construction to assign their constants. Take $F$ large enough to pin all these finitely many values, including every value of the finitely many individual functions. They can all be the projections of root constants. The preceding arguments work for every such $F$. Compactness in the action presentation with the two points named gives all signature instances at $K$ at once, while retaining the pure statements at both points. No assertion that Logical Necessity holds at the root is needed.

The root also has actual Relational Choice and Transversal Choice by full current extensions. Both fail at $K$. For the former ask at each individual for an individual with different but equivalent initial value. At a constant input in a fresh class, a transposition in that class fixing the input and a proposed graph's finite pin moves the chosen output. For the latter partition by equivalence of initial values. A transposition in a fresh class moves its chosen member within that class while preserving a proposed transversal. Both requests are admitted by using their invariant current extensions as constant rows.
