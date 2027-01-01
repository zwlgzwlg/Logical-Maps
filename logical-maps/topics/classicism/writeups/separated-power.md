# Rigid fields and weakly rigid parts

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

## Separated arguments and weakly rigid parts

Local ND, Tame Rigidity and Rigid Power give Weakly Rigid Power directly by Lemmas 3 and 6 of the map's `distinctness-necessary-t-and-inextensible-comprehension-imply-weakly-rigid-power`. In detail, start with a weakly rigid F. It is rigid by Tame. Identity between its argument tuples is necessarily settled throughout, since ND and NI settle each present comparison necessarily, 4 maintains this, and weak inextensibility of F twice extends the test to all later comparisons inside F. At any visit, for a weakly rigid X≤F each local F-member has settled X-membership. Use persistence for positives and, for an outsider a, apply weak inextensibility of X to exclusion of a. By 4 and weak inextensibility of F this settledness holds throughout on F. Thus X is rigid. At every further visit a test U necessarily covering the X-members makes X→U necessarily cover each F-member, so F gives X≤U. Consequently the two powers of F are literally equal, so the weak power is rigid too.

## A fan with a common return

Adapt the discrete pair-switching fan and [the entrance construction](proof-common-permutation-entrance.html). Use countably many root readings R_i on common domains, with identity transitions between them. At V there is one distinguished exit * to T and one for each natural number n to T. At both V and T allow a return to every R_i. The root has one entrance to V and one to T. Include all composites. The individuals at R are a continuum-sized set D with a distinguished d. At V and T they are D plus a disjoint copy of the natural numbers. Entrances are inclusion, returns send the extra individuals to d and fix D. Exits fix D and on the extra individuals act as identity at * and transpose 2n and 2n+1 at n.

At relation type, each letter in the displays below stands for a free extension on the argument tuples at that site. Compute tuple sets by type induction.
~~~text
R  = ((E_i)_i, B, C)
V  = (B, C_*, (C_n)_n, r)     with C_n eventually constant
T  = (C, r)
~~~
Here E_i is read at R_i, B at V, C at T and r is an entire R value. Return projects to r. The entrances of r take B and C from r, with every exit entry equal to that C, and keep r as return. An exit projects to its indicated C together with r. Exits after entrance therefore give the direct entrance to T, and return undoes either entrance.

Current operations are as usual, with abstraction over every current argument. Compute each extension at its indicated reading on transported parameters, including the R value on returned parameters. This works by induction on terms, computing R before either of the other two whole results, as the current rules need only proper subterms. At the numbered exits each parameter transport is eventually constant as a whole T value, so the same is true of the whole computed extensions. The displayed projection equations prove commutation, also for entrances because the parameters then have the same T value at all exits. Thus these clauses give substitution, slicing on application, both conversions and abstraction of equivalent matrices. Current singleton tests exist and differences are seen on current arguments at one of the readings, giving C. Take d and top for constants. Entailment is componentwise inclusion by these same observations.

At R distinct objects stay distinct, by return. Each algebra is atomic. Use a singleton in any occupied coordinate, including a single isolated numbered entry or an atom in the return coordinate. Every current relation at R has the rigid spelling using its same extension at every R reading and its direct images at V and T. Direct images along the entire system give rigidity by composition.

At each reading a weakly rigid relation necessarily has exact images. Persistence supplies inclusion of the images. For any surplus in a displayed extension, use a tester deleting that tuple just there and full elsewhere. One exceptional numbered exit is allowed. For a surplus in the return component delete it in that single coordinate of the R tag. These tests necessarily cover all current members, since repetitions of the displayed observations along composites give the very same tuple maps. Exactness from the starting point entails exactness after every step by composition. Thus Tame Rigidity holds throughout.

At V the field of extra individuals is rigid. Use all extras at each exit and the haecceity of d on return. At T the evens are a rigid part with the same return. No rigid predicate at V has the evens as its * extension. Its current extension would be the evens by exactness, and the numbered extensions would fail to stabilize. A tester on predicates full except for omitting this part at * therefore witnesses failure of weak inextensibility of the rigid power at V. Evaluate at R.

At all readings all current extensions are available, so Infinity and Potential Infinity at e follow from the infinite individual fields. There are continuum many mutually distinct coherent labels at each type. Use D at e and distinct bit sequences on R_i with zero ordinary bits at t, distinguished at V and T by the return tag. At higher types take the corresponding singleton tables on tuples of labels, with rows the indicated singletons and return the resulting R value. More generally any fixed set of label tuples gives a rigid table by this rule, since its rows are exact images, the T extensions constant across exits. Use such tables for all constituents of a standard real structure on the labels, then for every relation of each requested arity on those labels and the property of precisely these representing tables. These are exact images too. Full current semantics gives the structure and representation assertions at every reading, including on all new tests. This proves Second-Order Analytic Necessitism, in particular at V.

## Collapsing one label before a return

This uses a fresh label at a composite arrow, using finite permutations. The decisive asymmetry is that the direct arrows collapse one old point each, while the composite collapses none.

Take one R individual d and the same set X at A, B and C, consisting of the labels in ℕ and two other points d,a. Entrances from R send d to d, returns send everything to d. The map A→B is identity. The direct arrows f_n from A to C collapse n to a and fix every other individual. The arrow B→C is an injection i fixing d,a and mapping ℕ bijectively to ℕ minus one label z. Write f_∞ for the composite. Use d and top as constants.

Let G consist of the finite permutations of the labels, fixing d and a. Act on C by G. At B let g act on C data via i*g, fixing z and acting as g in the i-coordinates. At A act by G, including on the sequence index n. All R data are fixed under the actions. A pin is a finite set of labels whose pointwise stabilizer fixes the indicated object. Use the following domains at relation types. Each current row is a set of argument tuples at the indicated site.
~~~text
R = (E_R, E_A, E_B, (E_n)_n)
A = (E_A, E_B, (E_n)_n, r)
B = (E_B, L, r)
C = (L, r)
~~~
Here E_n and L are C rows and r is a whole R value. Use direct actions on extensions, with (gE)_{gn}=gE_n on sequences. Require finite pins on the displayed data at A, B, C, and at R require E_A, E_B and the sequence to be invariant with empty pin, E_R free. These prescriptions are inductive in argument types. At B a pin inside the i-coordinates together with z works for L at C. Conversely any finitely supported C row is permitted as L.

Given an A-sequence with pin M, define its extra value
~~~
E_∞ = p E_n     for n outside M, p in G implementing i on M and sending n to z.
~~~
Indeed E_n is pinned by M together with n. Two choices give the same result since the comparison permutation fixes M and carries one index to the other. Enlarging M makes no difference. This operation preserves inclusion and complements by common choice. It intertwines g with i*g, by taking index gn for gE and permutation (i*g)p g^{-1}.

Return by the tag r, and enter A from R by the displayed data and the given r itself as tag. Use projection to (E_n,r) for f_n, to (E_B,E_∞,r) for A→B and to (L,r) for B→C. Include all composites. In particular all entrances followed by return are identity on R, and every return after an ordinary arrow still gives its input's return.

### Interpretation

Current operations use ordinary extensions on all local tuples and literal equality. Fill each row by the current operation at its site on the transported parameters, and use the entire R denotation on returned parameters for tags. Compute R before A, B, C at each compound expression, since for the current computations only proper subterms are needed. Use the projections above for the A, B and C rows of R. These are term rules for the displayed independent coordinates. The extra C value of an A result requires a check.

For a finite parameter tuple x at A pinned on M the composite f_∞ x equals p f_n x for any common choice as above. For individuals this holds since a pin contains the individual if a label, and for relations it is the extra-value definition. This also works for tuples entered from R. All current computations are equivariant, since whole argument domains are preserved. More explicitly, f_{gn}(gx)=g f_n x, A→B is equivariant, and B→C intertwines g with i*g. Every A-entrance is fixed. Thus the corresponding pin of the parameters pins the resulting current rows and sequences, and empty pins work for R projections. At C equivariance on **all** bound arguments gives exactly the extra-value equation for the computed sequence, using the same n,p for the free parameters only. The return tags commute directly. This proves admission and commutation by induction, giving substitution and both conversions by the ordinary rowwise operations and sections. Current singleton tests exist since tuples have finite pins. Agreement on all arguments at all reachable rows detects every displayed coordinate, establishing literal identity and the C equivalence rule.

### Order and the entrance

The order is coordinatewise inclusion, since the extra value preserves order and the remaining composite observations just repeat projections. At A, B, C the coordinatewise unions for any admitted family are permitted. A pin on its current extension fixes the corresponding unions of rows and the union sequence wherever present. At R take even arbitrary unions, since invariant data remain invariant. For a tag coordinate use the R join. This gives least upper bounds and hence Boolean Completeness throughout. Atomicity holds too. At A, B and C a singleton at any occupied ordinary row alone has a finite pin, including a single tuple at just one specified n. At R use a singleton in E_R, or one orbit of a tuple or of an index-tuple pair in the other independent coordinates. These invariant orbits are minimal. In tag coordinates take any such R atom alone.

At R distinct things stay distinct by return. Every set of R tuples has a rigid spelling. Use the exact sets of their images in the displayed R coordinates. They are invariant by equivariance, and the composite image at f_∞ is also exact since one and the same permutation p sending n to z works for **all** entered tuples with empty pin. Thus all extensions along all paths are direct images and this persists by composition. This gives Rigid Comprehension.

### A rigid part which does not lift

At A take F with current and B extensions X, E_n equal to X minus n and tag the haecceity of d. Its extra extension is X minus z. These are exactly the images of X along each arrow and remain so after return. Hence F is rigid. At B the image of F has a rigid part Y with current extension X minus a, C extension X minus a and z, and the same tag. Again these are exact images.

For a weakly rigid H at A its B extension is its current extension. Persistence gives inclusion and the reverse follows by a tester using just that current extension on the B row, full everywhere else. This is permitted since the extension has a finite pin. If H reached Y at B, therefore, every n would belong to H now. At f_n persistence would put a in E_n of H. But every permutation in G fixes a, so a would belong to E_∞ as well, contrary to the C extension of Y.

The predicate on predicates with B row omitting Y alone and other independent rows full at A is admitted, since Y is invariant. It necessarily accepts every present rigid part, including after resets because its tag is top. It fails to accept Y at B. Thus the rigid power is not weakly inextensible at A. This refutes necessary Rigid Power at R.

## Common split returns

Use one individual throughout, top constants and the standard principal split return, as in [paired returns](paired-returns.html). R has one entrance to V and V a return to R. At V there are ordinary loops from a monoid. A relation at R consists of an arbitrary current extension and one invariant V extension. At V take an ordinary table as specified below and a whole R tag. Enter with the given V extension constant on the ordinary rows and the original R object as tag. Return by the tag. Ordinary transport acts by precomposition, preserving tags. Thus ordinary loops fix entered objects and return undoes entrance. In particular ND holds at R.

For C use current operations on the transported parameters at each ordinary row and at the entrance, and R operations on returned parameters for the tags. As above these equations use the whole argument domains for binders. The controls below ensure equality of whole transported parameters and hence of the computed extension on all arguments. Equivariance holds by bijective relabeling on invertible moves, with entrance rows invariant since entered parameters are fixed. This gives the ordinary conversions, substitution and equivalence rule. Current singleton extensions are available, and all coordinates tested. At R use exact image spellings for all current fields, which are rigid since ordinary moves fix entered tuples. Thus R has Rigid Comprehension and Tame Rigidity.

For either monoid let F be weakly rigid at V with current extension E. Its return tag must be exactly the rigid spelling of j[E], with j the return. Persistence gives the necessary inclusions, and a tester full on ordinary moves with this tag gives the reverse. After any ordinary h the returned set of the members of F_h contains j[E] by persistence and jh=j. It is also contained in j[E] since F-membership persists throughout. Indeed weak inextensibility applied to boxed membership gives this persistence by 4. Consequently any tester necessarily accepting the F_h members contains the whole return tag. It remains to check the ordinary rows.

### Minimum

Use the monoid of natural numbers with infinity under minimum, identity infinity. Require the whole ordinary extensions eventually equal the infinity extension. No symmetries are required. Equalities on all sufficiently high rows also give equal whole transports because minimum preserves the cutoff. Every current extension is available by taking constant rows.

At R choose one member at each of the two independent extensions of a necessarily inhabited property. The relation with these singleton rows is necessarily uniquely instantiated and below the original, giving Intensional Choice.

Both algebras are atomic at every type. At R take a singleton in one coordinate. At V take an R atom in the tag, or a singleton at an isolated finite row. Occupancy at infinity implies occupancy at finite rows. At V no true scalar can be an atom by those same finite rows. Thus necessary Actuality fails at R.

On each finite row n, F has the exact n-image of E by testing with that image at n and top elsewhere. At infinity exactness is automatic. Hence after any ordinary move the remaining ordinary observations are exact by composition, giving weak inextensibility together with the return test. After return F has a rigid spelling. This proves necessary Tame Rigidity.

### All maps

Use every map of an auxiliary countably infinite set to itself, with the full permutation group. Require finite source pins and target equivariance as in [paired sites](complete-symmetric-paired-sites.html), using singleton blocks. A table with pin S has equal rows at maps agreeing on S. This gives equal transports by postcomposition, and the transported pin is the image of S. Tuple haecceities provide the current singleton tests.

At R unions are taken directly. At V take the R join of the tags of a current family of relations H. With S a pin of the family, take at h the union of X_d over current X in H and maps d agreeing with h on S. This is equivariant and pinned by S, and bounds the family. For any other upper bound with pin T including S, move the pin of X off T outside S by a permutation u fixing S. The relation uX is still in H. One can prescribe a map k agreeing with h on T such that ku agrees with d on the pin of X. Thus the upper bound at h covers (uX)_k = X_d. This proves leastness, hence necessary Boolean Completeness by duality.

For a pin S of F the ordinary row F_h consists of all dx with x in E and d agreeing with h on S. Indeed this profile with top tag is an admitted tester necessarily accepting E, and the opposite inclusion follows by persistence and pinning. For a tester U with pin T necessarily covering F_h, take dx in F_{kh} with d agreeing with kh on S. Choose h' agreeing with h on S and mapping the rest of a pin of x injectively into fresh points outside T and h[S]. Choose k' agreeing with k on T and h[S] and prescribed on the fresh points so k'h' agrees with d on x's pin. Then h'x belongs to F_h, so dx belongs to U_{k'}=U_k. Together with the return argument this proves necessary Tame Rigidity. Consequently necessary Inextensible Comprehension follows also by the map theorem from Boolean Completeness and Tame.

At V any true proposition has the same bit at all maps fixing its finite pin. Two fresh points outside the pin can either coalesce there or stay distinct. The event testing their coalescence is admitted and splits the proposition. Hence necessary Actuality fails at R.

## Atomhood by recording all local answers

Assume local ND, local Intensional Choice and necessary Rigid Comprehension. The map gives local relational Atomicity by B + Rigid Comprehension + necessary BC (Rigid Comprehension gives BC by rigidifying the indexing property and taking the ordinary existential join). We thus have local Rigid Power as well. Here and below rigid fields remain rigid at every visit.

Suppose Atomicity at a relation type τ can fail. Pick a source scalar atom h entailing that failure. Use the argument of [Two joins](truths-by-stable-names.html) for **all** objects of type τ. At the source consider the field of all A of type τt that necessarily select a unique τ-object whenever h holds and are empty outside h. Let N be a rigid coextension of this field. The defining condition is boxed, so by weak inextensibility of N all its members remain names throughout. Moreover N is necessarily separated, by ND and two uses of weak inextensibility as in the first proof above.

Everywhere on h, every X of type τ has some name a in N reading X. Otherwise h entails that some X has no such name, by atomhood. Intensional Choice on this missed-object request on h, unrestricted elsewhere, followed by masking with h, gives an original name for such an X. This name necessarily belongs to N, impossible.

At an h-visit fix a nonzero W of type τ with no atom below it. Take a rigid coextension L of the current graph
~~~
(a,X) ↦ N(a) ∧ a(X).
~~~
Throughout the future L has inputs inside N and is functional. For the first claim use persistence and weak inextensibility. For the second, any two present entries (a,X),(b,Y) necessarily satisfy a=b → X=Y by separation in N or NI for equal outputs. Extend the implication by weak inextensibility of L twice. The graph therefore records the actual reading at this visit even where h later fails.

Write P for the property of rigid parts of N. It is rigid at this visit by Rigid Power **at the source**, since N is an original rigid field. For D in P and tuples z of the argument sorts of τ put
~~~
Q(D,z) = W(z) ∧ ∀a (N(a) → (D(a) ↔ ∃X (L(a,X) ∧ X(z)))).
~~~
At a further visit instantiating W take a rigid coextension of the recorded yes answers on N, false elsewhere. It lies below N by persistence of N and weak inextensibility of the coextension. Thus some D in P satisfies Q there. Hence **some current D** in P at the h-visit has Q(D,–) nonzero. Otherwise every current D in P necessarily fails to have any such instance, contradicting weak inextensibility of P.

For each current X choose a current name a in N reading X. L(a,X) persists, and functionality means that Q(D,z) forces X(z) to have the value of D(a). This value is settled, by persistence if true and by weak inextensibility of D excluding a if false, since N is separated. So Q(D,–) decides every current X. Being nonzero it is an atom under W, a contradiction. The proof includes τ=t with the empty tuple. The name choices for individual X need no uniformization.

## Binary exits with a countable reserve

Use singleton individuals, top constants, and objects R, A and C. There is one entrance h from R to A, a return j_A and j_C from each of A,C to R, and exits f from A to C for every binary function on an uncountable set I. Include composites. There are no other ordinary moves. Use G the full permutation group on I, acting on functions by relabeling. This is a symmetry of the construction.

A pin is a countable set of labels whose pointwise stabilizer fixes the indicated object. At each type use the following coordinates, extensions on the tuple sets at the indicated objects.
~~~text
R = (E_R, E_A, V)
A = (E_A, (V_f)_f, r)
C = (V, r)
~~~
The V entries are C extensions. Enter from R using the displayed A data, with V constant across exits and the given r as tag. Return by the tag, and project at f by taking V_f and the same tag. Thus j_A h is identity and j_C f = j_A. Let G act trivially on R and C objects. At A use direct images on E_A and relabel f by g, so the new row at gf is the former row at f. E_R and the C extensions are unrestricted. At R require E_A invariant. At A require E_A to have a pin and V_f to depend only on the bits on a countable pin.

We have (gf)(gx)=fx for every A tuple. For the C-logic compute current operations, use A and C computations on projected parameters for the specified coordinates and the R result on returned parameters for tags. All projected arguments at C depend only on a common pin for the finitely many free parameters at A. An entered parameter is invariant at A and its C transport is independent of f. Thus the corresponding R prescription is satisfied. Operations commute with projections by the coordinate equations and are equivariant by induction, computing the R result before the A and C tags. Whole current extensions at binders give the same support calculation on fresh arguments. Sections, substitution, both conversions and abstraction of equivalent formulas follow as in the previous returns. There are singleton tests on current tuples and differences in every displayed row are detected. ND holds at R by return. Necessary Atomicity fails there because at A any nonzero proposition under the exit-only event can be split by a bit outside its pin.

### Rigid spellings

For a current field U at A with pin M use C extensions
~~~
B(U)_f = {d x : x in U, d agrees with f on M}.
~~~
This construction does not depend on enlarging M. Given a larger pin T and dx as above, move a pin of x outside M to avoid T by a permutation g fixing M. Now gx is still in U. Choose d' agreeing with f on T and with gd on the moved pin. Then d'(gx)=dx. Consequently any tester necessarily accepting U covers these C extensions, by enlarging M to include the tester's pin.

At R give every current field E its exact image profile. Its images h[E] are invariant and are pointwise fixed, with the same C images for all f, so this is admitted and rigid. At C any current field V is spelled rigidly using the R spelling of j_C[V] as tag, again by exact images. At A use U, B(U) and the R spelling of j_A[U]. Each C extension returns onto j_A[U], since j_C d = j_A and d=f is allowed. Thus each C projection is itself the rigid spelling just described. The A table necessarily accepts every present member of U and is least for this property by the tester calculation and exact tags. This proves rigidity and hence necessary Rigid Comprehension. Weakly rigid spellings are unique by mutual testing.

### Rigid parts

At R the property of rigid parts has exact images. At A any part of h[E] lifts by inverse image since every member of h[E] is individually invariant, and B applied with empty pin gives its exact C images. At C take inverse images under fh. At C itself all parts after return lift by inverse image under j_C within the given field. These facts also give exactness after further steps starting with these moves.

At A take the rigid spelling of U. Every part of its returned field lifts by inverse image restricted to U, since j_A is invariant. For the exits take a tester necessarily accepting every present rigid part. Fix f and a C part with current extension Y contained in B(U)_f. Include both a pin of U and the tester's exit pin in M. Choose d agreeing with f on M and taking each bit on infinitely many points of a countable reserve D outside M. Each y in Y has the form bx with x in U and b agreeing with f on M. Move a countable pin of x outside M into D, sending each point to a point where d takes its b-bit. Extend this partial bijection to a permutation g fixing M, possible since I is uncountable. Then d(gx)=bx and gx is pinned by M union D. Thus the set of all tuples in U pinned individually by M union D and sent into Y by d has image exactly Y. It has this same common pin. Its rigid spelling is a part of the spelling of U by the enlarged-pin formula, and at d has extension exactly Y. Its d-image is therefore the requested C part. The tester accepts it at d, hence at f. This proves weak inextensibility of the parts property at A, including the return coordinate by the inverse-image argument. Membership persists. All resulting C and R projections are rigid by the preceding cases, proving Rigid Power throughout.
