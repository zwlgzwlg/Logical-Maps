# Paired observations over an ultrafilter retraction

We work in ZFC and use the retraction over one fixed free ultrafilter from [Ultrafilter stack](ultrafilter-stack.html). The [Cantor space construction](paired-cantor.html) gives another application of the same method of paired observations.

Strong Atomicity at all relational types and necessary Weakly Rigid Power hold at one root, although Inextensible Comprehension and the implication from 5-necessity to ND-necessity both fail at an accessible point. The two devices are paired observations, forcing uniformity at a limit, and simultaneous observations, keeping projections of restricted families internal.

## The retraction

Fix a free ultrafilter U on the natural numbers. All ordinary sites have natural numbers for individuals with identity maps. At each relational type let $A_b$ denote the local tuple domain, already specified at lower types. At r and s take
$$
 D_r=\mathcal P(A_r)\times (\mathcal P(A_s)^\omega/U),\qquad
 D_s=\mathcal P(A_s)\times D_r .
$$
Write $j$ for projection to the second coordinate at $s$, use a left superscript $*$ for ultrapower by $U$, and write $\iota$ for the diagonal map. There is a single entrance h from r to ${}^*s$ given by
$$
 h(x)=[(V_i,x)]\quad\text{if }x=(E,[V_i]).
$$
At individuals h is diagonal. Thus $({}^*j)h=\iota$. We use the term interpretation of the ultrafilter retraction. At r use the current row and as forecast the internal current row at ${}^*s$ on h-images. At s use the current row and as return the r term on returned parameters. The definitions work by term induction. Internal evaluation is the ultrapower of the same typed operations, including application, quantification, and each abstraction with its free assignment. Indeed the return and entrance computations commute for each term, by the projection formula for j and by the two coordinates of h (the second by $({}^*j)h=\iota$). Necessity of a proposition at r tests its current and forecast bits, at s its current and entire return. Necessary inclusion is componentwise inclusion, using internal subsets in the forecast. These are exactly the two reduced-word coordinates of the retraction.

At r a weakly rigid relation with actual extension E has finite $E$. Here is the argument, also for inextensible relations. Write $[V_i]$ for its forecast. For every $x\in E$ we have $x\in j[V_i]$ at $U$-almost all $i$. For persistence use $h(x)$. For inextensibility the $s$ relation $(V_i,F)$ is weakly inextensible for almost all i. Its returned actual row E cannot omit the requirement that every x there have a preimage in $V_i$. Otherwise test with a full s row and a return omitting just x from its actual row and with full forecast. All original s members necessarily pass but the relation does not entail the tester.

For distinct x₀,x₁,… in E, choose yᵢ in $V_i$ returning to xₖ with k the largest available index ≤ i. These indices tend to infinity modulo U, ignoring indices with no such k. Delete yᵢ from the full forecast row on the good indices, leaving a full current row. Each fixed tuple necessarily passes by its fixed return. The relation does not entail the tester, contradicting weak inextensibility in either case. In particular Inextensible Comprehension fails at r for the field of all individuals.

For finite E the union of its haecceities has actual row E and forecast h[E]. Any weakly rigid spelling must equal this, by persistence and weak inextensibility. This works also for the empty tuple type. At r the power of any such relation is weakly rigid. Its actual members are precisely the finite subunions and these persist. At ${}^*s$ the transported finite union is again a finite union of haecceities of the h-images. Every weakly rigid subrelation of it equals the subunion given by its current members, by the same two tests. Each subunion lifts, so the forecast of the power consists exactly of the images of its actual members. This proves weak inextensibility as well.

## Finite diagrams

A finite diagram has a top vertex reaching all the others by downward paths. Each vertex has one independent current row, and there is one shared r return. The terminal site with this return is s. A nonterminal site has one row per vertex on that vertex's local arguments and one whole r object. The finite diagrams used here are built by attaching a new current vertex over earlier diagrams, keeping their shapes and identifying prescribed equal observations. Projection to a lower site reads its specified rows and the shared return. A repeated vertex in the lower site's display can read the same independent row twice, provided both occurrences have the same descendant data. Each position uses its full assigned local tuple domain, even for a projection that is not onto. This allows projection from a diagram with shared observations to a full binary tree by unfolding. Term calculation uses current clauses at each vertex on the projected parameters and the r clause on the return. It commutes with all projections by identity of assignments. Use also the ultrapowers of these diagrams, where all row sets are internal.

At each ordinary diagram, weak rigidity is equivalent to two conditions on a relation with current extension E.

1. Each vertex row is exactly the image of E by its projection.
2. The returned tuples form a finite set and the r object is the corresponding union of haecceities.

For the first use persistence and a tester deleting just one extra tuple at that vertex. Repetitions of the same address always carry the same tuple. For the second use a full tester at every vertex with arbitrary return necessarily accepting all returned tuples. This forces the return to be weakly inextensible with exactly the required actual row (in particular omit any extra actual tuple with full forecast). Persistence there follows from persistence here. Apply the finiteness argument at r. Conversely these conditions give the two weak conditions directly by testing each coordinate.

This description passes to every projected site. All subsets of E admit weakly rigid subrelations by the same prescription. Any weakly rigid subrelation at a projection lifts by taking the inverse image of its current members in E. At r this uses finiteness and uniqueness of the spelling. Thus the power property has exact images at all vertices and its return is exactly the finite power at r, proving Weakly Rigid Power. The result transfers to all these ultrapowers with internal subset quantifiers.

## The new root R

Use a countable partially ordered set of coordinates with finite downward closures.

* Basic vertices (l,n) use l a natural number and n a natural number or ∞. The local site is the ultrapower of the full binary tree of height l with a shared return, at level zero just ${}^*s$. At (l+1,2n) read children (l,n) and (l,∞). At odd indices and ∞ read (l,∞) twice. A child is below its parent.
* At each successive round adjoin for every two existing vertices a new vertex over the union of their downward closures. Use the ultrapower of the finite diagram with one new current row and one row per distinct lower vertex in that union, with a shared return. Projection to a basic vertex reads out its full binary tree, repeating equal addresses as specified above. Projection to an earlier joint site restricts to that subdiagram. Thus one internal observation projects by internal maps to any given pair. There is no independent choice of a second row for a repeated address.

An R object at a relation type consists of an unrestricted current row, one r object a and an internal current row at every vertex. All projected objects use shared return $\iota(a)$. The (0,∞) whole value must be h(a), so its row is the forecast. At each basic level the rows must eventually equal the limit row as whole sets. Hence the whole projected objects do so by induction. There is no convergence condition on the joint sites. Individuals at R are the natural numbers. Use the identity to r and the diagonal to the internal sites. Interpret names by zero or top.

Terms use current clauses at R, r computations on returned parameters and internal computations on the observed parameters. The shared return and (0,∞) requirement follow from commutation with ι, j and h. Convergence follows since each finite parameter list settles in whole value at each fixed level. These calculations give substitution and both conversions. Classical current clauses give H, current singletons separate values, and H-equivalence gives identical abstract tables at every observation, using transfer at internal sites. Thus C holds. Entailment tests inclusion of current extensions, inclusion at r and internal row inclusion at every vertex. No individual index of an ultrafilter representative is a semantic arrow.

## Exactness at R

Let F be weakly rigid at R with current tuple family E. At every joint vertex and every basic finite-index vertex the current row is exactly the set of projected tuples. Use persistence and, for any extra tuple, a tester deleting just that tuple from that one internal row. It still converges and retains its shared return. The same works for the r actual row with forecast unchanged, since its diagonal return then still accepts the returned values of all E tuples.

Apply the [common comparison argument](tower-of-paired-observations.html#common-comparison-argument) to (l+1,2n) and (l+1,2n+1). For all sufficiently large n the projections at (l,n) and (l,∞) agree **uniformly over E**. Thus the limit row of F too is exact.

Write B for the returned tuples in the actual r row. The forecast, by exactness at (0,∞), is precisely h[B]. This internal set has return image ι[B]. Consequently B is finite by the [diagonal subset argument](hyperfinite-stage-rigid-powers.html#an-internal-subset-of-the-old-elements) for an ordinary ultrapower over the natural numbers. Hence the r object of F is precisely the finite union of the returned haecceities. In particular F projects to weakly rigid objects everywhere. At an internal diagram each row equals the appropriate direct image by composition, and the shared return is the diagonal finite union, so the transferred characterization applies.

To lift a weakly rigid subrelation at a vertex v, pull back its internal actual field C inside E. This gives an external subset B′ of E. For any vertex w its image is internal. Indeed take a common higher joint observation. Restrict its exact internal F row by requiring that the projection to v belong to C, and project the result to w. That internal set is exactly the desired image, including for limit vertices. For a lift at r instead restrict by a subset of the finite r image, using the internal shared return at each vertex to test that condition.

Prescribe these images as rows, the finite union at r and B′ at R. Uniform convergence for E ensures convergence for B′. The forecast is the required limit since the returned image is finite. These data give a weakly rigid subrelation by direct testing. Its projection is the requested object by equality of current rows and uniqueness of weakly rigid spellings. At R itself a lift is tautological.

The power property therefore has the exact image on every internal vertex, including (0,∞), and its return is the finite power at r. This suffices for weak rigidity by the same direct tests. With the ordinary and transferred diagram results it gives necessary Weakly Rigid Power.

## Strong atoms and the failures

Use a singleton at R only, at the r actual row only with empty forecast, at a joint vertex only or at a finite-index basic row only. The local order is a product of independent row orders and one shared return. The r singleton stays a strong atom, since its entrance has empty current row and just that return. Its diagonal remains strong by transfer. A single nonlimit vertex can occur at most once in any displayed binary tree: only a left child of a finite even index can have finite index. In a joint diagram it occupies only one independent row, even if several subdiagrams use that row. Thus each displayed singleton is strong, including under all further projections. They are dense by convergence, including at the forecast. This proves Strong Atomicity at R.

The failure of Inextensible Comprehension at r was shown above. There p with current bit true and empty forecast is not ND-necessary. Any true guard remains possible at the entrance by its return. But p is two-hat necessary, witnessed by p. At the entrance hp is false, and the true s test supported at its current row alone is impossible after the return. Thus the possibility of that test entails the falsity of hp, so hp is not ND-possible there. This gives the two-hat assertion and therefore 5-necessity since two-hat necessity implies 5-necessity. Both failures at r refute the corresponding necessities at R.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.
