# Releasing a hidden block one label at a time

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

**Claim.** Necessary Boolean Completeness, necessary Weak Rigid Comprehension, necessary Rigid Power and necessary strong scalar Atomicity are consistent with failure of relational Atomicity. At an earlier site all four signs hold together with Strong Atomicity, while the latter fails later.

The point of the infinite chain is to distinguish two conditions on a family. A weakly rigid family may gain tuples at the terminal site. Every such extra tuple can eventually be excluded individually. Consequently a rigid family has no extra tuples there. This forces a common finite support on the terminal image of the rigid family and allows lifting arbitrary admitted parts.

## Domains

Use a line
$$
 S\longrightarrow H_0\longrightarrow H_1\longrightarrow\cdots\longrightarrow T
$$
with one arrow per comparable pair, including all arrows into T. At the finite sites individuals form countably many ordinary countably infinite blocks. At T add one more such block L. The maps are inclusions. Write L as the union of increasing infinite sets $V_i$, with $V_0$ coinfinite and $V_{i+1}$ adding just one point, so no $V_i$ is all of L. Take an ordinary individual and top relations as constants.

Relations are tables of extensions on local tuples over all remaining sites, with restriction as transport. Permutations act recursively by direct images of rows. To specify supports write

* $O_M$ for all permutations of the ordinary blocks, allowing arbitrary bijections within and between blocks, fixing finitely many blocks M pointwise.
* $U_{i,P}$ for all permutations of $V_i$ fixing $P\subset V_i$ finite, extended by the identity outside $V_i$.
* $G_P$ for all permutations of L fixing P pointwise.

At T allow extensions supported by finitely many whole blocks, possibly including L. The group here permutes **all** blocks.

A table at $H_i$ has the following requirements.

1. Its entire table is fixed by $O_M\times U_{i,P}$ for some M, P.
2. Its T row is fixed by $O_M\times G_P$ for the same supports.

There is no further restriction. Upon starting instead at $H_j$ for $j\ge i$, add $V_j\setminus V_i$ to P, a finite enlargement. Thus a suffix is admitted. At S require condition 1 with $i=0$, and require the T row to be fixed under **all** block permutations fixing M pointwise, including exchanges with L. Enlarging pins is always allowed.

For clarity, the permutations preserving $V_i$ and fixing its complement act on the whole cone starting at $H_i$. For $j\ge i$ they preserve $V_j$ too, so they act by bijections on every later domain. The ordinary group acts throughout. All terms are equivariant for those actions, including abstraction on the entire local argument domains. At the T row only transported parameters enter, so the larger group of that row applies by equivariance there. Unions of finitely many parameter supports therefore suffice. Singletons on current rows are admitted since each tuple has a support, and equality on all tested rows detects the table. These observations verify C.

## Least terminal covers

At $H_i$ suppose A is a family of T tuples, invariant under $O_M\times U_{i,P}$, each member individually supported by some ordinary pins and some finite subset of $V_i$ for the **larger** action on L. Every direct image of a current field has these properties. Indeed each of its individual tuples is transported from $H_i$, and the required support for an individual argument is just its ordinary block. The least permitted terminal field containing A is
$$
                        G_P[A]=\bigcup_{g\in G_P}g[A].
$$
It is permitted by construction. For minimality take any permitted upper bound C with L pin N contained in $V_i$. Fix $x\in A$ with individual L pin F. Given $g\in G_P$, use a permutation $h\in U_{i,P}$ agreeing with g on the entries of F sent into N and taking the remaining entries outside N. This is possible by infinitude of $V_i$, also respecting the fixed points in P. A permutation fixing N then takes the finite tuple $h|_F$ to $g|_F$. Since $hx\in A$ this gives $gx\in C$. All moves in this argument fix the ordinary blocks pointwise.

At S use the [hidden block calculation](proof-hidden-binary-periods.html). For a current field the terminal image A is invariant under $O_M$, and each tuple individually admits a finite pin of whole ordinary blocks with L omitted. Its least admitted cover is its union of translates by all block permutations fixing M pointwise. Indeed if C is an upper bound with pin N of whole ordinary blocks, first implement the desired permutation on a tuple's supporting blocks using ordinary blocks alone, replacing any image L by a spare ordinary block outside M, N and all the other images. An exchange fixing N then implements the desired map exactly.

## Completeness and weakly rigid copies

For an admitted current family of relations take unions of the corresponding extensions on all finite rows. These have a common support given by the family, since all projections commute with that action. For T apply the least-cover calculation to the family of **terminal relation values**, then take the union of those relations' extensions. This union is the least permitted terminal upper bound. In fact a permitted bounding extension contains each translate needed for the union, by applying minimality to the field of all T relations included in that extension. This field has the bound's support. The resulting table satisfies every support rule, so gives Boolean Completeness. At T arbitrary admitted families simply use their unions.

For any current field take its exact images at all finite sites, and the least cover of its image at T. The same support calculations give an admitted table. Its members persist and any tester necessarily covering each current member contains the table, by leastness. This is the required weakly rigid copy, unique since weak inextensibility of either copy applies against persistence of the other.

## Exactness for rigid fields

A rigid table from $H_i$ must equal that weak copy. If its terminal row has a tuple b outside the actual direct image, b is a translate as in the least-cover calculation and thus has finite L pin, which might use points outside $V_i$. Choose a finite $j\ge i$ so large that the whole pin lies in $V_j$. At $H_j$ the tester full except for omitting b at T is now allowed. Every current member of the transported table necessarily passes the tester since at $H_j$ the image is exact. The tester contradicts weak inextensibility there. Thus the terminal row is exact as well. From S exactness follows by first passing to $H_0$. Conversely any admitted table of exact images is rigid, by composition.

## Rigid Power

For a rigid field at $H_i$ write A for its T image and P for a finite L pin of that field. **Every member of A is individually fixed by $G_P$.** Each member has some finite L pin F contained in $V_i$. For $b\in F\setminus P$, exchange b with a point outside $V_i$. The translated member belongs to A, so by exactness has a pin contained in $V_i$. Swapping back gives a pin of the original tuple omitting b. Intersecting pins removes b and iteration proves the assertion. Here finite pins for the full permutation group of L are closed under intersection. Indeed the pointwise stabilizers of two finite sets generate that of their intersection. Generate every transposition off the intersection using a fresh point, match the finite prescription on the first set and leave a remainder fixing the first set pointwise. The transposition argument works for permutations of arbitrary support.

For a rigid field from S the same argument with whole blocks shows that a common finite ordinary block pin M fixes each member of the T image, even for permutations exchanging other blocks with L. Every member has a pin omitting L, so exchange any extra supporting block with L and intersect. For block pins the generating argument uses exchanges with prescribed internal bijections and the independent permutations inside each unpinned block.

At a later finite site take any rigid part of the transported field. Pull its current field back inside the original field. The pullback has finite support because the earlier finite-site group acts equivariantly on the later site. Take the union of the ordinary pins and retain, from the later L pin, the finitely many points in the earlier visible set. Use exact images on the finite rows. The T image is permitted by the common-pin conclusion for L, together with ordinary support by equivariance from the pullback. From S the common whole-block pin alone suffices for T. For a part at T take its inverse image in the original field as well. Its ordinary pins can be retained at the earlier site and its use of L imposes no further restriction because the common pin fixes each member. These tables are exact, hence rigid. Each projects to the requested part, by exactness at every later row. Thus the property of rigid parts itself has exact images and is rigid everywhere.

## Atomicity and Barcan

At S one can take a singleton of one tuple in any occupied finite row. For a T occupation move any tuple support involving L to a spare ordinary block by an exchange fixing the row's pin. Its singleton is then admitted. Such one-row singletons are strong. Relational Barcan fails at S. Take the $H_0$ individual predicate empty at all finite sites with terminal extension precisely L. This single predicate is fixed by all the finite-site symmetries, so one may demand just that predicate on the $H_0$ row and allow nothing on any other row. No S predicate can project to it since the terminal field L is moved by an exchange with a spare ordinary block.

At $H_i$ take a field empty before T and holding there of individual predicates whose extensions are infinite coinfinite subsets of L. It is admitted. Any nonzero part is invariant under permutations of L off a finite pin in $V_i$. A visible label outside that pin can have either membership value in a translated instance, so testing membership splits the part. This disproves Atomicity. For the failure of Intensional Choice use the infinite coinfinite predicate request above, allowing all predicates on prior rows. No such individual predicate is fixed by all permutations off a finite visible pin. Relational Barcan fails by the same test, empty at all earlier rows. Rigid Comprehension fails at $H_i$ because the universal current field of individual predicates has no exact T image allowed there. It would contain all individual singleton predicates of visible labels and omit all those of hidden labels.

Self-atoms must be single tuples confined to one row. At the earliest occupied site the table must be an atom and the singleton can be isolated at that site. All scalar rows are free. Thus scalar Barcan and Strong Atomicity hold throughout, and linearity gives .3. Individuals are infinite throughout with all finite fields admitted and the ordinary finite counts forming an admitted inductive test. This gives the Axiom of Infinity at e.

## A second entrance with Rigid Comprehension

For `hidden-ladder-static` change just the terminal restriction at S. Require invariance under ordinary permutations off an ordinary finite block pin and under **every permutation of L**, with no exchanges between L and ordinary blocks. All other restrictions stay in place. In particular the resulting terminal values are admitted at all later sites. The term argument works with this group. Each individual coming from S is fixed under permutations of L, and so is the terminal value of each predicate from S. Consequently every admitted current field has an admitted exact image table, giving local Rigid Comprehension. Ordinary support of the images follows by equivariance. Boolean Completeness at S now uses ordinary unions, since each terminal row is invariant under every permutation of L. For Rigid Power the common L pin is empty and the same inverse-image argument applies. S no longer has Strong Atomicity at every relational type. The terminal field of individuals in L is an atom at S which splits at T. Ordinary Atomicity does hold at S, by taking any terminal tuple and keeping precisely its orbit under permutations of L, adding its finite ordinary block pin, or using a singleton on one earlier row. The failure of Atomicity at $H_0$ is unchanged.
