# Comparing an exit to its own limit

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

**Proposition.** Local Barcan at all types, Strong Atomicity and Rigid Power are compatible with necessary Boolean Completeness, Weak Rigid Comprehension, Atomicity, Self-Atomicity, Strong Actuality, Intensional Choice, Relational Choice and Modal Well-Ordering, while Rigid Power and scalar Barcan fail later. The local assertion of Strong Atomicity matters.

**Construction.** Use tables of extensions on all local tuples at each outgoing arrow, including the identity. Compose arrows in chronological order and restrict tables by precomposition. Individuals are singletons throughout. Use their unique member and top relations for names. Fix a free ultrafilter U on the positive integers. The terminal site T has full extensional domains. Unless specified, rows are arbitrary.

* V has separate exits to T indexed by the positive integers, and one distinguished exit.
* S goes to V and separately to T at each positive integer n. Write ∞ for the path through V's distinguished exit. At each type its extension is the U-limit of the S numbered extensions. The other paths through V are free.
* Put $D_0=T$. For $k>0$, put two arrows $p,q:D_k\to D_{k-1}$. Identify paths of equal length from the same source if they both contain q. So to each strictly lower level there are exactly two readings. The $D_k$ have unrestricted tables.
* B goes to S. Denote the composites to the numbered exits and ∞ of S by $d_{0,i}$. Add $d_{k,i}:B\to D_k$ for every $k>0$ and every $i$ including ∞. Impose
\[
 d_{k,i}p=d_{k-1,i},\qquad d_{k,i}q=d_{k-1,\infty}.
\]
These equations respect the path identifications. Impose no further identifications. For each k the extension at $d_{k,\infty}$ is the U-limit of those at $d_{k,n}$.

**Admission.** Each type at each $D_k$ is finite. The limit exists automatically. At fixed k the *entire* projected value of a B parameter agrees with its limit on a U-large set, by intersecting the finitely many agreement sets through height k. This works for a finite list of parameters at once. Every term therefore has the required limit, including abstracts on all destination arguments and quantifiers over the whole local domain. The argument at S is the height zero case. Restrictions commute with term evaluation, current singleton tests separate values and necessary agreement of extensions on all tuples gives identity of tables. This verifies C as in the [fan calculation](fans-with-limit-observations.html).

**Barcan at B.** Every S object lifts. At any fixed numbered $d_{k,n}$, prescribe the desired current row and its all-p rows down to level zero at n. Put the rows for paths containing q at every other number at the corresponding lower heights, hence also at ∞. This lifts every $D_k$ object. The remaining free rows through S can also be prescribed individually. Any occupation at infinity repeats at some numbered row with the same local domain. Together these observations give Barcan at every type. In contrast, on the q arrow out of $D_2$ every projected scalar agrees on the two $D_1$ exits. A test confined to the q row can demand a scalar distinguishing them. This refutes necessary scalar Barcan.

**Power at B.** A rigid field F has exactly its direct images at each row. Persistence gives one inclusion. For the converse, omit one unwanted tuple just at a free row, with all other free entries full. This is an admitted tester. Each infinity row is also reached by taking a numbered arrow one level higher and then q, where the same argument works in unrestricted tables. Exactness composes.

For each k there is a **single U-large set** on which $d_{k,n}x=d_{k,\infty}x$ for all present tuples x in F simultaneously. Indeed the extensions of F at $d_{k+1,n}$ and $d_{k+1,\infty}$ agree on such a set. At the latter row every member has equal p and q projections by exactness and the equations. Projecting the tuple from the numbered row proves the claim.

Consequently every subset of the current extension of F has an admitted table of exact images. This table is rigid by composition. Given a rigid part at any destination, pull its current extension back to F and use this table. Its projection is exactly that part, since rigid parts have exact images there too. This also lifts parts from any later point to any intermediate point by projecting a B lift. Rigid parts persist, so the power has exact images everywhere and is rigid.

**Failure at S.** Take $x_n$ true just at the direct numbered exit n and the nth ordinary exit through V. Take y true just on all direct numbered exits and the limit. The family of all $x_n$ together with y admits an exact-image table since both truth values occur at each numbered exit and at the limit. At V take the rigid part consisting of the images of the $x_n$ alone with exact images thereafter. A rigid lift below the family would have to start on precisely the $x_n$, by exactness at V and distinctness there. This forces both bits at each numbered exit, hence at ∞, where the proposed part has only the false bit. A tester omitting this part just at V refutes weak inextensibility of the power.

**Other signs.** The order is inclusion on free rows, since all prescribed limits are monotone. Arbitrary joins exist by taking unions there and recomputing limits. Direct images at free rows with these limits give weakly rigid copies. Each fixed present member persists by agreement on a U-large set, and a tester necessarily covering all present members contains all the free images, hence also the limits. Rigid Comprehension fails at B since otherwise Barcan gives rigid universal fields, contrary to the later Barcan failure.

At each free row a singleton with all other free entries empty is an atom. It is a self-atom since when instantiated the row has been reached and no continuation stays on that row. At B these atoms are strong. Each prefix admits at most one continuation to a fixed free row, since a numbered target can only be reached in the tower by all-p continuation. This fails inside the tower. A singleton at the T row reached from $D_2$ by a path containing q splits upon taking q. Thus ordinary Atomicity holds necessarily and Strong Atomicity does not.

Identity-only truths give Strong Actuality, full current extensions give Relational Choice, and one singleton per free row gives Intensional Choice, since the limit of singletons is a singleton. Repeat a fixed well-order per site for Modal Well-Ordering.

**Unused variation.** With natural individuals carried identically and eventual agreement instead of U-limits, impose the agreement conditions on the rows. The same arguments for Barcan, power, atoms and choice work, choosing a singleton at the limit and copying it on the tail for Intensional Choice. This gives necessary individual Infinity. No completeness or weak comprehension conclusion is used for this variation. It can be omitted from the calculation.

In the ultrafilter construction Tame Rigidity also fails at B. Take the weak copy, as constructed above, of the field of all scalars. By Barcan at B the copy is universal by persistence. This cannot be rigid since scalar Barcan fails later.

## A two-level truncation

For the comparison fork use only $D_2,D_1,T$ with the same identifications, one arrow from B to $D_2$, and extra numbered arrows from B to $D_1$. Omit S and V. The whole value at the composite through q must be the U-limit of the numbered $D_1$ values. Use singleton individuals. Thus the two paths from this composite to T are identified. Require the two terminal limits to agree. Concretely prescribe a whole $D_2$ value and any sequence of $D_1$ values agreeing with its q projection on a U-large set. This is the same finite-domain agreement calculation, now on arrows to $D_1$ rather than arrows to T. Every $D_2$ value lifts. All positions not individually onto repeat an occupation on a numbered copy or its continuation. Hence Barcan holds at B.

The free entries are the B and $D_2$ current rows, the p row, pp and every numbered diagram. The q and merged terminal rows are determined. For Boolean Completeness take the coordinatewise unions of the free rows and the U-limits on q and the merged terminal **provided the two terminal limits agree**. For arbitrary families they need not agree. Likewise arbitrary direct images need not have the required equality. Neither of these signs is used for the truncation.

For Intensional Choice, choose a singleton per occupied row of the $D_2$ value, using the same singleton on the merged terminal. Repeat the resulting q value on a U-large set, and choose on the remaining numbered copies independently. At B a single tuple at any free row is strong. At the lower levels all atoms are self-atoms. The splitting under q refutes necessary strong scalar atomicity. Well-orders by site, current choices and identity-only truths work as before.

Every rigid field has exact images on the free rows by omission. All composite rows through $D_2$ are then exact by rigidity there. Every later tuple domain is finite, so any rigid part of an image lifts by taking one preimage per tuple, then a finite union of the corresponding haecceities. This proves necessary Rigid Power. For Tame Rigidity the universal scalar field is already weakly rigid by Barcan at B and cannot be rigid by the scalar failure below.
