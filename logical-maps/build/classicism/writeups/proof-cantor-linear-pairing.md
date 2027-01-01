# A self-atom counterexample with one individual

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 1 January 2027.

**Claim.** There is a C point satisfying Necessary Distinctness, Mathematical Possibilism and Atoms Are Self-Atoms at t, at which propositional finiteness is possible. The individual type is a singleton throughout.

The [numerical coding argument](ordinal-codes.html) rules this out under Potential Infinity at e. With a single individual the inexact ordinal benchmark is finite. We still have to realize all small complete Boolean algebras, including some infinite ones. We put an atomless part of each required shape at the finite exits of [the Stone partition construction](proof-stone-partition-returns.html), and place the atoms at separate ordinary observations. The designated observation pairs two vector spaces at one point of Cantor space. This supplies new subsets of any infinite orbit of candidate atoms. Varying the pairing away from that point removes the second space from every small carrier.

## Symmetries

Let V be the direct sum of countably many copies of the two-element field with its displayed basis. Write V_n for the first n coordinates as a subspace and L for the union of the finite general linear groups on these subspaces, acting by identity on the remaining coordinates. Write L_n for the pointwise fixer of V_n in L. It allows shears into V_n.

Let C be the Cantor group of binary sequences, Z the eventually zero sequences acting on C by translation, and K the group of locally constant functions C → L with L discrete. Use
$$
 G=L\times(K\rtimes Z)
$$
with translation of the input on K. Let U_n require the first factor to fix V_n pointwise, every value of the second to do likewise, and the translation to vanish in its first n places. These groups decrease. Each fixed group element normalizes U_n for all sufficiently large n. Take n beyond the matrix supports and a cylinder level determining the function. The matrix bound suffices for conjugating pointwise fixers, and the translations in U_n then fix the conjugating function. A G-object is supported when some U_n fixes it.

Take Ω the orbit of (0,1) under
$$
 (d,f,s)(z,M)=(z+s,\ f(z+s)M d^T).
$$
Here 1 is the identity matrix. Thus Ω = Z × L. At the designated observation (0,1) the stabilizer H consists of triples with s=0 and f(0)=d^{-T}. Its subgroup H_n=H∩U_n projects on the first factor to the full finitary linear group on the tail after n, acting trivially on V_n, with **both** off-diagonal blocks zero. Indeed d and its inverse transpose must both fix V_n pointwise. Conversely one may use the constant function of value $d^{-T}$.

Each U_n has finitely many orbits on Ω. After moving z within its cylinder it suffices to count double cosets of L_n and the transpose of L_n on L, by using constant functions. Modulo left multiplication by L_n a matrix M is specified by the ordered independent vectors $M^{-1}e_i$ for i≤n. The inverse transposes acting on this tuple allow arbitrary finitary changes of basis on the tail. The first n coordinates and the linear-dependence pattern of the tails give finitely many possibilities. On the other hand every nonempty supported subset of Ω splits into two nonempty supported subsets by testing a fresh bit of z. On V, acted on by the first factor, U_n also has finitely many orbits, and every singleton has a support.

## Small carriers

The construction below gives G-sets of literal entities with every element supported. At (0,1) it gives precisely the current extensions on each tuple set fixed by some H_n. This includes arbitrary relations on a set of elements fixed individually by a common H_n. Here H denotes a group, distinct from the ordinal benchmark.

In these circumstances a small carrier X has only finitely many members fixed by H_m, for each m. Indeed the inexact ordinal field has at most three members. The first three thresholds say well-ordered, well-ordered and nonempty, and false. This computation uses all rows, including the finite exits. These three form an admitted field closed under successor and the required limits. A rigid family currently contained in this finite list is the finite union of its members' haecceities by weak persistence and weak inextensibility. Its limit thus gives the largest listed index present, or zero for the empty family. This is the finite bound argument in [Mathematical Possibilism in full action models](mathematical-possibilism-in-full-action-models.html), using only these finite families.

If infinitely many members of X were fixed by H_m, take an externally countably infinite subset of them. All subsets and all comparison graphs on it are available at the designated observation. It strictly exceeds the benchmark and is power closed, since every strictly smaller subfield is finite and its subsets can be coded on a finite subfield. This contradicts smallness. Consequently X is externally at most countable, since every element has some support.

## Eliminating variation off the designated point

Let the carrier X and order of a small complete Boolean algebra be fixed as current extensions by H_n. We first prove that every x in X is fixed by **all** functions in K with values in L_n, acting with d=1 and s=0. These functions need not fix the designated observation.

Otherwise, partitioning into cylinders gives a constant matrix g in L_n acting on a single cylinder Q and trivially elsewhere that moves x. Refine so the level of Q exceeds a support of x. At every finer level the action restricted to at least one subcylinder moves x, since the product moves it. Translations fixing the prefix of Q fix x and act transitively on those subcylinders, so every such restriction moves x.

Take m large enough to contain g, exceed a support of x and have m−n ≥ 3. The subgroup of GL(V_m) fixing V_n pointwise is perfect. Elementary matrices with off-diagonal entry in column j>n generate it, by elimination on the tail block and the rectangular block above. For an elementary matrix in position (i,j) choose a third k>n distinct from both. The commutator of the elementary matrices in positions (i,k) and (k,j) gives that generator.

Use infinitely many disjoint subcylinders of Q missing 0. On each, the finite perfect group just described acts by constant matrices, trivial elsewhere. These actions commute pairwise, belong to H_n, and each moves x. The joint orbit stays inside X and is fixed pointwise by H_m. Indeed, if r is a product of the cylinder actions and h∈H_m, then $r^{-1}hr$ has zero translation and still fixes V_m pointwise in both matrix coordinates. Thus $r^{-1}hr\in U_m$ and fixes x.

The orbit cannot be finite. In a finite permutation group two of the nontrivial images would be equal, hence abelian since they commute elementwise, contrary to perfectness. This contradicts the bound on H_m-fixed members, proving the assertion.

The tail group in the first factor **alone** therefore acts on X by Boolean automorphisms. Pair each such matrix with its constant inverse transpose to see this. Each element has a finite vector support for the tail action, since the original G-support gives one.

## Only finitely many atoms can be required

For this tail action each element has a least finite-dimensional supporting subspace. The intersection of two supports supports. In a basis adapted to the intersection and the two subspaces, the pointwise fixer of the intersection is generated by elementary matrices whose source column lies outside the intersection. Each fixes at least one of the two subspaces. The basis change is finite. Taking a support of least dimension proves the assertion. Least supports are equivariant.

Suppose an atom has nonzero least support in the tail. In its tail orbit select all atoms whose least supports lie in the kernel of the first coordinate functional on the tail. This family is H_{n+1}-invariant, so has an admitted current predicate. Its join in X exists by internal completeness. Among the atoms of that orbit exactly the selected ones are below the join. For each unselected atom its complement bounds every summand.

But this family is not invariant under the pointwise fixer of any finite initial subspace in the tail. Place a support of the required dimension on fresh basis vectors beyond that subspace and the first tail coordinate. Then add the first tail vector to one of those vectors by a shear fixing the prescribed subspace. The support changes from selected to unselected. This contradicts the finite vector support of the join. All atoms are thus fixed by the whole tail group, hence by H_n. There are finitely many.

## A single host algebra chosen in advance

For the first factor L take all at most countable nontrivial atomless Boolean algebras B on subsets of the natural numbers equipped with an L-action by automorphisms in which every element is fixed by some L_m. This is a set. No external completeness is required. For each such B put one copy at every finite-dimensional subspace W of V. Use the quotient V/W for its coordinates. More precisely choose identifications $j_W:V\to V/W$ taking the ith basis vector to the class of the (i+dim W)th for all sufficiently large i. This is possible by completing a basis within a finite initial segment. For $W=V_n$ use this shift throughout. Transport the copy at W to the one at dW by the action of
$$
 j_{dW}^{-1}\bar d\,j_W\in L,
$$
where $\bar d:V/W\to V/dW$ is induced by d. This is an action by composition, and every element of a specified copy is fixed by some L_m that also fixes its address. Indeed pin W and finitely many lifts of supporting vectors.

Form the Boolean algebra A of families in this product agreeing off finitely many components with constant zero or constant one. Use just the first factor of G to act on A. Every element is supported, A is atomless, and each specified copy is an entire principal interval. There are components, for example the clopen algebra with trivial action. Nonzero elements split by splitting a nonzero coordinate.

Our model's scalar order will be the product of A and the supported subsets of the disjoint union Ω ⊔ V, with usual inclusion on these subsets. This suffices for Mathematical Possibilism. Split X above into the powerset of its finitely many atoms and the Boolean interval under the complement of their join. The finite part is realized by that many distinct singleton addresses in V, adding a finite pin. For a nontrivial remainder use its countable Boolean algebra with the tail action, renumbering the tail from the beginning. Its carrier and order with action are among the specifications B up to renaming. At $W=V_n$ the chosen copy transforms under H_n exactly as the remainder of X. Hence the isomorphism graph into this interval is H_n-invariant. Together with the finite part this realizes X below one scalar, with an admitted comparison graph after increasing n for the finitely many pins if needed. Empty parts use bottom. This uses only the abstract description of the scalar order and its G-action, so the specification of A is independent of the eventual domains of the types.

## The sites

The ordinary observations are Ω ⊔ V on common domains, with no changes of parameters between them. Additional sites are indexed by pairs i = (B_i,P_i), where B_i is any conjugate of a U_n and P_i any finite Boolean subalgebra of A fixed pointwise by B_i. The action on indices uses conjugation and translation of P_i. Write $A_i^*$ for the finite set of atoms of P_i.

Choose an ultrafilter on the indices containing the following sets.

* For each n and finite subalgebra Q take the indices with $B_i\subseteq U_n$ and $P_i\supseteq Q$.
* For each g∈G take the indices fixed by g.

These sets have the finite intersection property. Any finitely many group elements generate a finite group. Use a common cylinder level determining the functions, a common finite bound on translation supports and a common finite matrix block. Close the specified finite Boolean data under this group and generate the resulting finite Boolean algebra P. Choose m sufficiently large that U_m fixes P pointwise and is normalized by the group. Then (U_m,P) works. Thus the ultrafilter exists and is G-invariant. Say “almost all” for membership in it.

Use a singleton individual domain everywhere. At each relation type build the common ordinary domain first, then the additional domains of that type. Use D for the already constructed argument tuples at the ordinary observations and $D_i$ for those at site i. For propositions take the one empty tuple. All data below transform by moving observations, indices, cells and lower type arguments.

An ordinary representative has a subset of D at every ordinary observation and an array $Y_i(k)\subseteq D_i$ for each i and $k\in A_i^*$. Require a single U_n to fix this whole record. Require also a bound Q, a finite Boolean subalgebra of A such that whenever $P_i\supseteq Q$, the array at i depends on k only via the atom of Q above k. Identify representatives with identical ordinary rows and equal **whole** arrays at almost all i. This quotient carries the G-action by invariance of the ultrafilter. A representative qualifies for i if it is fixed by B_i and has bound P_i. Each representative qualifies for almost all i.

An entity at site i consists of any subset of $D_i$ and an ordinary tag, namely an ordinary class having some representative qualifying for i. Return J reads the tag. For a qualifying representative r, entry at i,k gives
$$
 H_{i,k}r=(Y_i(k),[r]).
$$
Thus return recovers the exact class. The definitions give bijections of the whole site domains along g taking i to gi. For individuals all moves are trivial. Use the sole individual and top for any signature constants.

At the distinguished ordinary observation the possible current extensions are exactly the H_n-supported sets as promised. Necessity of that restriction follows from the support of a representative. Conversely translate such a set on the U_n-orbit of the observation and give empty extensions elsewhere, with empty arrays. This is well-defined because the stabilizer within U_n is H_n. In particular singletons can be tested at every ordinary observation. At the additional sites the current tests are unrestricted.

## Terms and modal tests

Use the two local prescriptions of [finite label rows](finite-label-rows.html). Current prescriptions at every observation and site are the usual ones, with identity of whole objects, current application by taking the section, and quantification over all local entities. An abstraction has the current extension given by its body on all local bound arguments, including any remaining argument places. Whole objects are formed as follows.

* On ordinary parameters compute the prescribed rows at every ordinary observation. For the arrays choose representatives of the parameters. At i where all qualify compute the current site prescription on their entries at k, for every k. At other i use empty rows.
* On site parameters compute the prescribed current extension and attach the ordinary result on the returned parameters.

In the first clause common support for the representatives fixes the answer by equivariance, including the qualification test. If Q is a common bound then at any i with $P_i\supseteq Q$ the whole parameter entries, when defined, agree within each Q-cell. Thus the entire rows agree there, including on fresh arguments. At an unqualified index all rows are empty. Changing representatives has no effect on the class since a finite parameter list has identical entries for all k at almost all i. In the second clause the tag is allowed: compute its ordinary result with representatives qualifying for i. The resulting representative is fixed by B_i and has bound P_i by the very same argument.

This is an induction on terms. Both current prescriptions use proper subterms before attaching a return. Entry commutes with the operation at almost all i simultaneously for every k, since current rows then agree by construction and the two returned tags are the identical ordinary result. Return commutes exactly. These equalities give substitution, beta by sections and eta by recovery of the whole record. For abstraction the parameter agreement precedes the choice of any bound tuple. H-equivalent bodies agree at every observation and every site under all assignments, so their abstracts have the same records. This verifies C including the theoremhood condition on Logical Equivalence.

In particular, ordinary necessity of a formula requires truth at every ordinary observation and truth at every k for almost all i on the entries. Site necessity requires current truth and ordinary necessity after return. These follow by comparison with the top record. Ordinary distinctness persists throughout since entry retains the whole tag. Thus ND holds. Each site has finitely many propositions. Its current bit has two choices. The ordinary part of the tag is fixed by B_i, with only finitely many possibilities by the orbit calculation for U_n and conjugacy. The array part is in P_i by the scalar calculation below. Local finiteness in the map's sense follows by finite adjunction. Thus the necessary Axiom of Infinity at t fails.

## Scalar calculation

On ordinary records the scalar arrays with bound Q return just one element of Q. On the cone where P_i includes Q the bits are constant per Q-cell, so for almost all i the same finite pattern prevails. Refining the bound gives the same element of A. Conversely every element of A is obtained by using it on the cone of finite subalgebras containing it and zero elsewhere. This prescription is equivariant. Equality and order are exactly equality and order on A, by taking a common finite refinement. Arbitrary supported ordinary truth sets can be used independently. This proves the claimed product and G-action, and completes the argument for Mathematical Possibilism.

The only ordinary scalar atoms are the singleton V observations, with zero elsewhere. They cannot hold at an additional site on entry except on a negligible set of indices. Wherever one holds on the ordinary part, the order is the identical ordinary scalar order, so it is an atom there. This proves exactly the required self-atom assertion.

## Population size

The same counterexample works for every fixed positive finite number d of individuals. Use one common d-element set with trivial action, identity entries and identity returns. Every current test on its tuples is available. The three thresholds in the smallness argument are replaced by the first d+2, ending in bottom. At every site the nth threshold tests whether a well-ordered field has at least n elements by the usual finite initial segment calculation. As before the finite list is closed under the limit operation on rigid subfamilies. All the other steps apply unchanged, including the calculation that the extra sites have finitely many propositions.

One can consequently impose, simultaneously for each **standard** positive integer d, that necessarily there are at least d individuals. Every finite fragment holds by the preceding construction, so use compactness in the ordinary many-sorted first-order presentation of C. This still gives a counterexample, hence still fails Potential Infinity at e by [the coding argument](ordinal-codes.html). There is no contradiction between the external list of bounds and failure for a number quantified over inside the model. Even Possible Infinity at e, which would imply Potential Infinity, is excluded in every counterexample. Compactness in this paragraph does not assert that the concrete finite-site presentation survives verbatim.
