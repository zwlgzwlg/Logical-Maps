# Random graph embeddings and failure of Inextensible Comprehension

Evaluate the counted model L and the terminal model M at R. The auxiliary model uses just E and O and is evaluated at E. All three use the same amalgamation of graph embeddings.

## Sites and arrows

In L and M give R,E,O, and optionally T a common pointwise fixed core of continuum many individuals and a countable moving part carrying the countable random graph. At O distinguish one moving vertex $\ast$. Old means excluding $\ast$. All maps fix the core and are induced graph embeddings on the moving part. Symmetries are graph automorphisms, fixing $\ast$ at O.

In model L arrows have labels (n,m) in ℕ×ℤ, added under composition. For n>0 allow every embedding between R,E,O. For n=0 use precisely these arrows:

* R automorphisms and all embeddings from R to E,O;
* all embeddings from E,O to E and into the old part of O;
* additionally the O symmetries.

The integer coordinate is unrestricted. Only symmetries with label (0,0) serve as the designated symmetry groups. These arrows compose. Model M instead uses only label (0,0), keeps the displayed arrows, and adds all embeddings from R,E,O to T and the automorphisms at T.

In the auxiliary model restrict M to E and O, and use their vertices solely for pins. There is only one individual, fixed throughout. The ordinary arrows still act on the graphs. The [auxiliary calculation](random-graph-embeddings-with-marker.html) uses this action to represent vertices by propositions.

We use two elementary random-graph facts: every finite partial isomorphism extends to an automorphism, and every finite induced graph extension embeds over its specified finite base, avoiding any additional finite forbidden set. Both follow by the usual back-and-forth or successive applications of the random-graph extension property. In particular removing $\ast$ leaves another copy of the graph.

## Interpretation of C

Recursively at each relational type use tables indexed by outgoing arrows, with rows arbitrary subsets of the full target argument product (bits at t), subject to finite pinning and target equivariance. Pinning means that same-target, same-label arrows agreeing on a finite source set give equal rows. Postcomposition by a designated symmetry acts by direct image. Transport is precomposition.

The image of a pin pins the residual. Agreement on a pin with equal target and label gives identical transported objects, by considering all postcompositions. In particular current extensions are invariant under the stabilizer of a finite pin. Conversely every such invariant extension A is available. At E, on zero-label E endomorphisms f use πA for any automorphism π agreeing with f on the pin, and empty rows elsewhere. Finite completion gives existence and stabilizer invariance gives independence. At the other sites propagate on the designated group alone, using the additional pin $\ast$ at O to distinguish the old-range arrows.

Compute terms by current classical clauses on transported assignments at every arrow, using sections for application and the entire local argument table for abstraction. The union of parameter pins suffices because transported assignments agree literally. Equivariance follows by bijective relabelling, including quantified arguments. Composition gives transport and substitution, and slicing and reassembly give both conversions. Current singletons separate objects. Classical current evaluation gives H, and H-equivalences yield equal abstract tables at every transported assignment, giving C. Use fixed individuals and top relations as signature values. Necessity tests all arrows and entailment is rowwise inclusion.

## The amalgamation calculation

Let A be a current tuple family invariant under the stabilizer of S, including $\ast$ in S at source O. Set

Y(f)={kx:x∈A, k agrees with f on S and has its target and label}.

These rows are pinned and equivariant. At identity the row is A, by completing the restriction of k on S and a tuple pin to a source symmetry. Persistence is immediate.

Suppose L necessarily accepts every current member. Enlarge its pin D and a contributor x's pin U to contain S. There are a source symmetry π fixing S and an allowed arrow a with a|D=f|D and aπ|U=k|U. Indeed copy the finite induced graph on f[D]∪k[U] back over D using the inverse of f on f[D]. The copy of k[U] prescribes a partial isomorphism on U fixing S; complete it to π. The combined prescriptions for a are an induced embedding. Extend it into the required target, avoiding $\ast$ for old-range arrows. For group arrows use automorphism completion; at O the star pin ensures both prescriptions are of the same kind. Core points require no choices.

Thus kx=a(πx)∈L(a)=L(f), proving weak inextensibility. This works at every site and every type. The graph structure is decisive: unlike an arbitrary colouring it permits the cross-edges of the two finite restrictions to be copied back at the source.

The identical calculation gives Boolean joins. For a current family A of relations use J(f)=⋃{P(k):P∈A, k matches f as above}. This is an admitted upper bound. For any upper bound L apply the calculation with U a pin of P; then P(k)=(πP)(a)⊆L(a)=L(f). Complementation gives meets.

## Scalar atoms everywhere

An occupied old-range n=0 arrow into O from E or O cannot belong to a scalar atom. Choose a fresh moving source vertex outside the scalar pin (also outside the star pin). Its image can be made adjacent or nonadjacent to $\ast$ while retaining the prescribed finite restriction, by the extension property. Both refinements are admitted scalar tests. The star pin separates group arrows at O.

On all remaining components, an occupied arrow gives a scalar subtable restricted to its target and label and, for an O target hitting $\ast$, its specified star preimage. For unrestricted O entrances one may first complete the original finite restriction to an isomorphism hitting $\ast$. Group arrows at O are treated separately. Each resulting component is atomic: any two occupied arrows align on any additional finite pin by a target symmetry. After any prefix, a surviving restriction still has a unique remaining label, and the same alignment applies; for a marked star the prefix must already hit it at the designated preimage when the residual is true at identity. More explicitly, a true residual at O is supported on O symmetries of zero label, and a true residual at E, R or T is supported on the corresponding zero-label endomorphisms. These are atoms. Hence every scalar atom is a self-atom at every site.

## Strong atomicity at R in L and M

For an occupied row and tuple, complete its arrow off the original pin to an isomorphism covering a tuple pin and also $\ast$ for target O. Enlarge the source pin by their preimages. Use the singleton transported by target symmetries on the resulting finite pattern at that target and label, empty elsewhere. This is well-defined and below the original table. For any prefix, two occupied continuations align on any additional finite pin by a target symmetry: embeddings preserve the induced graph, and for target O the marked preimage specifies the same preimage of $\ast$ among the continuation's source vertices. Thus a nonempty subtable of the residual contains every occupied singleton. Every residual is bottom or an atom. The additive nonnegative return count prevents a direct E endomorphism and a path returning through R from splitting the same residual component. This proves strong atomicity at all types, and in particular scalar self-atomicity.

## Failure at E

For L and M apply the [missing-marker lemma](one-new-individual-upper-point.html#missing-marker-lemma) to all individuals. Use label $(0,0)$ on the old entrance and return. The composite fixes the core and agrees on each finite pin with a graph automorphism. The first test omits $\ast$ just on entrances from E into O with that label and is otherwise full. It depends only on target and label, and every such entrance misses $\ast$. For the second test use $x\ne\ast$ throughout, since even the additional arrows are injective. Thus Inextensible Comprehension fails at E in both models, refuting its necessity at R.

## Closed sentences, McKinsey and Analytic Necessitism

In L every site returns to R with positive count. Closed sentences have the same evaluation at R on every such return because the signature values transport identically. Thus every closed R truth is necessarily possible, giving Signature B. In M every site reaches T, where scalars are constant on all arrows. Necessarily possible scalars therefore have necessary images there, giving necessary McKinsey.

Finally in L at any relational type code D⊆ℤ by the table full exactly at integer labels in D. Transport translates D by minus the prefix integer; distinct codes remain distinct everywhere. At individual type use core individuals. Choose disjoint codes for the standard naturals and all their subsets. Give N,S,X,E the standard number, successor, real and membership extensions translated by the row integer. These tables have empty pins. At every projection all continuation rows are precisely direct images of the current extensions, proving both rigid clauses with their leading boxes. Every subset of the coded numbers is represented by its distinct real code, and every subset is available as a current predicate by stabilizer invariance. Thus the standard full real structure exists necessarily with rigid structure relations and necessarily distinct elements at each type, proving analytic necessitism outright.
