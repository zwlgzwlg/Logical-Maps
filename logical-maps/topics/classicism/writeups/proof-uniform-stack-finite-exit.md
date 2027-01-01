# Returning to a point that sees only the kind of observation

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 1 January 2027.

The ingredients are the [ultrafilter stack and retraction](ultrafilter-stack.html) and the exits in [Finite rigidity with two readings of analysis](proof-analysis-fan.html).

The new point Z has independent current extensions and Boolean Completeness at every relation type. When it observes a stack it sees just one extension, repeated throughout the stack. A return carries each original object back unchanged. Thus even an infinite stack contributes only one bit to the propositions of Z, but the finiteness bound on inextensible relations at the stack applies at Z as well.

## The construction

Start with either of two systems, using letters written in travel order.

* **Stack.** At D the entrances H_n and the return R are loops, with H_n R = 1.
* **Retraction.** The entrances H_n go from D to S and R from S to D, again with H_n R = 1.

Take one free ultrafilter on the natural numbers. Tables on these sites have arbitrary whole extension rows on reduced words. Compare them on a tree of unreduced paths containing the root, retaining R whenever legal and an ultrafilter-large set of the H_n whenever legal, separately at each retained node. There are no restrictions on the entries. Reduction is unambiguous since the cancelling pairs do not overlap.

Use ω individuals with identity shifts on these sites and Z. The extra exits, if any, are specified below. Describe the domains by induction on the argument types. Write U_C for the powerset of the tuple domain at site C, also for the empty tuple. A Z relation consists of

* one member of U_Z,
* one member of U_C for each old site C (D, or D and S),
* one independent whole object of each extra exit at its designated point.

Compare these entries exactly, using forced equality for names. At an old site a relation consists of an old table as above **and one Z relation** z of its type. Compare the latter exactly. This is a definition by type, since the U_C were computed at lower types. Use constant zero and top for the signature, with their indicated images at the exits.

From each old site reset to Z by reading z. An old shift prefixes its table and keeps z unchanged. From Z enter an old site C by sending z to the table whose row at any word ending at C' is the C' entry of z, with reset component z. Thus every old continuation of such an entrance is the indicated entrance to its endpoint. Entering and then resetting is the identity of Z. In the other direction resetting and entering discards the old table. These equations are literal on the specified representatives. Extra exits are reached from Z directly or from any old site by resetting. After exit use only the given model's own observations.

## C and the order

At a term, use the ordinary current clauses on each local domain. For a Z assignment compute the Z result on the current data, on the entered assignments at each old site, and on the projected assignments in the exit factors. For an old assignment put the results on all shifted assignments in its table and the Z result on the reset assignment in its last component. At binders use all local arguments, including at an entrance. The result computed on entering a Z assignment is precisely the prescribed constant-by-endpoint table, since every parameter has this property and each reset is the original assignment. At an old shift the calculation commutes with prefixing by associativity, and the reset component is unchanged.

For equivalent old representatives intersect the finitely many comparison trees. At each retained word the shifted parameters agree in class by the corresponding subtree, and the Z assignments agree literally. Thus comparison covers the entire output row, independent of the fresh arguments at a binder. Single H_n need never act on classes. Current singletons exist by the unrestricted current row, with arbitrary other data. These calculations give substitution and both conversions. Agreement on all tuples in equivalent bodies gives the same abstract at every observation and hence literal identity. This verifies C. At an old point a box tests top on a retained tree and top at the reset. At Z it tests the current bit, the one bit per old site and the exit entries. In particular a pure assertion holds necessarily at Z when it holds at each of these points and throughout the exits.

The relation order at Z is the direct product order on the indicated entries. All current extensions are present, so Transversal Choice holds. Arbitrary unions work in each ordinary factor. The exit factors used below have joins of every ground family. This gives Boolean Completeness at Z at all types. On the old sites and Z the standard Frege iterates exhaust the numbers because their inductive test is an available current extension. The usual induction by adjunction and removal identifies finite current fields with externally finite ones.

## The common bound

Let P be inextensible at D, with current extension E. Write L for shifting by the mandatory R. On an ultrafilter-large set of n the shift of P by H_n is weakly inextensible. At each such n, the L-images of its members cover E. Indeed use a tester there accepting everything except at reduced word R, where it accepts just those images. Use top at its reset component. It necessarily accepts every current member, since paths reducing to R give its L-image. Inclusion at R now gives the assertion by cancellation.

If E is infinite take distinct x_n in E. At D use the tester with top reset, full except at the reduced one-letter words H_n, where it excludes precisely tuples y with L(y)=x_n. Each original tuple x necessarily passes. At every node reducing to the empty word drop the at most one entrance index with x=x_n. Any retained path reducing to H_n has this unmatched letter after an identity prefix and before an identity suffix. The R-image of the transported x is therefore x, so it passes. The top reset accepts all continuations through Z. But every n in the large set has an omitted member, contradicting weak inextensibility at D. This proves Finite Inextensibility there for every arity.

An inextensible relation at Z enters D as an inextensible relation, hence with finite current field. Weak inextensibility at D bounds it by the finite disjunction of the tuple haecceities of those members. At the compulsory reset this bounds the original relation on Z by finitely many tuples. Thus Z satisfies Finite Inextensibility and Finite Rigidity. In the stack these bounds hold at both points. The retraction argument does not need a bound at S.

## Four readings

1. **Stack alone.** At Z there are exactly four propositions. At D the indicators of the mandatory words R^k, with bottom at reset, are pairwise different. Thus there are infinitely many propositions at D. Both points can access D, hence both satisfy Potential Infinity at t by the possible-infinity lemma. Each point has a true atom, given by the current bit alone at Z and the indicator of the empty reduced word with bottom reset at D. By Actuality implying Vicinity and Sun's theorem, 5-necessities are two-hat necessary throughout. Both points satisfy Finite Rigidity. Necessary propositional Infinity fails already at Z.
2. **Stack with one finite exit.** Add one full one-world exit with one individual, collapsing individuals. The number of propositions at Z becomes eight. At D it remains infinite. All counting types are finite at the exit, which defeats every boxed Peano antecedent and gives Arithmetic Necessitism at Z. At Z the individuals are infinite. The exit has only finite relations and has Actuality.
3. **Retraction with the same finite exit.** At Z there are sixteen propositions. At D an old scalar table is a bit and one sequence of bits modulo the ultrafilter, since only the empty word and H_n are reduced. Thus it contributes four choices beside the Z component. At S it is a current bit followed by the same D table, contributing eight choices beside the Z component. These comparisons suffice because the same large entrance set can be used after every cancellation. All sites have a common finite upper bound on their number of propositions, so even Potential Infinity at t fails at Z. Explicitly, take a standard numeral larger than the bound. It counts ordinary finite sets of that size wherever it is tested. Current individuals are still infinite. Each point has the current singleton atom.
4. **Stack with the three analysis exits.** In addition to the finite exit, in L take a full S5 factor with countably many worlds and individuals, and a second such factor by names after adding ℵ₂ Cohen reals. Use identity transport on the natural-number individuals to these factors. At the second use names up to forced equality. The join at Z takes the name of the world-by-world union of the indicated family, as in the cited analysis fan. The factors both admit real structures at et, giving the two full first-order analyses and opposite readings of the analytical sentence that all reals are constructible. CH changes too. Arithmetic Necessitism still holds by the finite exit. The result on Transversal Choice, the finiteness bound at Z and its Boolean Completeness are unchanged. This avoids using a further line construction for this question.
