# Finite partitions at the arithmetic entrance

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 1 January 2027.

There is a point with **ND, Mathematical Possibilism, necessary individual Infinity and necessary individual Potential Infinity**, yet **failure of necessary propositional Infinity**. The same point has Finite Weak Rigidity and Finite Inextensibility. Every actual extension is available throughout. All Frege numbers are standard. The construction uses the [finite label rows](finite-label-rows.html) with a directed set of finite partitions and the [satellite omission argument](proof-satellite-marked.html). An arbitrary fixed pair of root propositions remains distinct on all sufficiently fine partitions. No single partition has to preserve all the distinctions.

## Domains

Take μ = beth_ω and the [Stone host](proof-separated-observations.html) K of the product of one representative of each isomorphism type of nontrivial complete Boolean algebra of size below μ. Thus Clop(K) has every such algebra as a principal interval. In the alternative setting take K the Stone space of the atomless complete algebra of regular opens of Cantor space. Use the set of finite clopen partitions P of K, omitting empty cells. Order by refinement, writing P ≥ Q when P refines Q. Take an ultrafilter U containing the cone of refinements of each partition. The sizes |P| are unbounded modulo U since both spaces have arbitrarily large finite clopen partitions.

Use one root R and one site S_P for each partition. Individuals are ω throughout with identity maps. Use zero for individual names and top for relational names, for any set-sized signature.

At a relation type first form its root domain and then the site domains. Write D, D_P for the tuple sets of the already constructed argument types at R and S_P. The empty tuple set here means the one-element product.

* A raw root representative is an arbitrary current extension X on D and, for each P, an array of arbitrary subsets of D_P indexed by the cells of P. Write Y_P(k) for the entire row indexed by the cell of k in K. Require that some finite clopen partition Q bounds this array. This means that for P ≥ Q, the function k ↦ Y_P(k) is constant on each cell of Q. There is no requirement of uniformity in P. Rows at P not refining Q may be empty.
* Identify records with equal X and with equal Y_P(k) on a U-large set of P for each k. Equivalently, require equality of the whole functions Y_P on one U-large set. Take one point per cell of a common bound and intersect these finitely many large sets with the refinement cone. A class has bound Q if it has a representative with that bound. Any finer bound works too.
* At S_P use an arbitrary current extension on D_P paired with a root class of bound P. The return J reads that class. For a representative of x of bound Q and P ≥ Q, entrance H_{P,k} gives (Y_P(k),x). Thus JH_{P,k}x = x whenever defined. An entrance acts on representatives. On changing representatives of any finite tuple the entire tuple of images agrees for every k on one common U-large set of P.

## Terms

Use the ordinary current clauses with quantifiers over the entire local domain and identity of whole entities. Given current prescriptions of a term at both kinds of site, compute its root record using the prescribed current row and, for P refining the common bound of the parameters, the prescribed site row on the H_{P,k} images. Give it empty rows at other P. For any such P the entire images, including the tags, are identical as k varies within a cell of the common bound. Thus so is the entire output row, with all fresh bound arguments included. Equality of the input classes suffices for equality of these arrays on a common U-large set by the preceding paragraph. Consequently parameters of bound P always give a result of bound P, by using representatives with that bound.

At the site compute the prescribed current row and for the return take the root term on the returned parameters. This has the required bound. These two clauses use only current prescriptions from proper subterms, first at root and sites and then for attaching the return. They apply to an abstraction by adjoining the bound argument and all remaining arguments to the tuple at each site. For application take the corresponding current slice. Logical constants have the usual local extensions.

Return commutes with terms by construction. Entrance commutes on a U-large set of P, simultaneously in k, since current prescriptions agree by construction and the parameter tuple returns exactly. The equality is uniform on the newly bound arguments because the parameters agree before any such argument is chosen. These facts give substitution by induction, beta by the section identity, and eta by reconstruction from the whole rows. Singletons are available currently. H-equivalent matrices agree on every local assignment, hence give equal abstracts by both computations. This verifies C with the theoremhood condition of Logical Equivalence.

Thus at R the box requires current truth and, for U-almost all P, truth at all the entrances k. At S_P the box requires current truth and root necessity on the returned parameters. A distinction at R persists by joint recovery of the two parameters, proving ND. A true sentence with the specified names is possible at every site by return, proving the two B schemas for closed sentences.

## Finite and infinite counts

A root scalar is exactly a bit together with a clopen of K. Its array gives one ultrafilter bit per cell of a bound Q, and every such function is available by repeating it on all refinements of Q. This is a Boolean order isomorphism by the box test. A root scalar of bound P has its clopen a union of P-cells, and every such union works. Thus there are precisely 2^(|P|+2) scalars at S_P, including the extra current bit there.

At each site and the root, all actual extensions are available. The ordinary finite iterates of zero give an admitted inductive field, so they exhaust the Frege numbers. Their counts are exactly ordinary finite sizes by removing one member. In particular individual Infinity and Potential Infinity hold necessarily, but each S_P has a finite number of propositions. Hence necessary Infinity at t fails at R.

In both settings the root has infinitely many propositions. Each site can return to R, with its n-th numeral going to the n-th numeral there. Thus every count is possible at each site, giving necessary Potential Infinity at t. The root scalar order is a complete Boolean algebra. At S_P it is the product of the current bit and the bound-P part of the root order by the formula for necessity, so is finite and complete. This proves necessary scalar Boolean Completeness and in particular local Countable Boolean Completeness at t.

Plenitude fails already on individuals with propositional outputs. Use a current graph assigning pairwise distinct root scalars to the individuals. Any representing operation has one bound Q, and so do all its values since individuals move identically. Only finitely many root scalars have that bound.

## Small ordinal field

Let F be weakly rigid at R with infinitely many distinct current tuples a₀,a₁,…. For each m take chosen representatives of these tuples and F. Weak persistence gives a U-large set of P where the first m+1 tuples have defined entrances and pass the entered F for every k. Include the condition |P| ≥ m and the relevant bound cones. For a given P let m(P) be the greatest successful m ≤ |P|, if any. Then m(P) is defined and exceeds any given constant on a U-large set.

Use a root tester full currently. Where m(P) is defined omit at S_P the entire fibre under J of a_{m(P)}, independently of k, and elsewhere accept everything. This is admitted with the trivial bound. Every fixed tuple passes necessarily since it returns to itself and can be the omitted tag for at most one m. Yet whenever m(P) exists, the entered tuple at that index witnesses failure of inclusion. This contradicts weak inextensibility.

The same conclusion holds for inextensible F. On a U-large set at every entrance the entered F is weakly inextensible. Its current members must project onto every current root member a of F. Otherwise use the site tester full currently with return the root record deleting a only at the current root extension and full on every array. This return is allowed even if a has a complicated bound, since its array is constant. Each entered member passes necessarily but inclusion fails on return. So in this case omit the entire fibre of a_{|P|} at each P and argue as above.

In particular every weakly rigid family is finite. It equals the finite union of haecceities of its current members by weak persistence and weak inextensibility. Such a union is rigid, proving Tame Rigidity. The actual field of finite iterates of the inexact ordinal successor on ordinal zero therefore meets OrdClosed. Indeed at every row ordinal zero tests well-orderhood and each step tests also length at least the next finite number by the restricted initial-segment clause. A limit of a rigid family drawn from the list is the conjunction of its finite tests and well-orderhood, giving the maximum index, or zero for the empty family. This is an identity of records by the term clauses. Thus the inexact ordinal field H at the root is at most countable.

## Mathematical Possibilism in the universal setting

Any actual carrier of size at least μ has a subset of size μ strictly larger than H. Every subset of that subset of strictly smaller size has its full powerset coded on a subfield of size below μ by the strong limit property. Use a unique code per extension and relate every spelling to that code by the current graph, which is available. Thus this subset is power closed and the carrier is not small. For any small complete Boolean algebra the size is therefore below μ, and completeness is ordinary completeness by availability of every actual family. Use the corresponding factor of Clop(K) with root bit zero, or bottom for the trivial algebra. Every required isomorphism graph is available currently. This gives the exact revised Mathematical Possibilism at all carrier types.

For comparison a scalar atom at an isolated point of the universal K is true at its own entrance and there has both current bit and nonzero tag, hence splits.

## Scalar atoms in the atomless setting

With the atomless host, the only root scalar atom has current bit one and empty clopen. It is false at every entrance, so it is a self-atom. Indeed there it has current bit zero and an atomic return tag, so it stays atomic. This alternative setting fails Mathematical Possibilism, since it lacks a four-element scalar interval.
