# A marked graph separating two comparison principles

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 1 January 2027.

**Claim.** At one point C holds with BF at t, Finite Rigidity and the implication from two-hat necessity to ND-necessity. An infinite property of individuals is inextensible there.

Ordinary maps on a countable graph force a common finite support for members of a rigid field. A second coordinate then rules out infinitely many members with common support. This coordinate leaves the graph maps intact, even after a return. In particular the exclusion used at the second graph site holds after returns, as required for the pin argument.

## 1. The graph

Use two sites W and D. At W take one point s and four disjoint countably infinite sets E, F, A and B. Pair each point of A with a different point of E bijectively, writing m(a) for the mate. At D add just one point z. The following are all the directed edges.

* E and F point to every point except s, themselves included.
* Each a in A points just to m(a).
* From B into A, F and B use a generic directed graph without loops on B. There are no edges from B into E or into z.
* No edge has endpoint s. The extra z has no outgoing edges.

Here generic means that a fresh B vertex can be given any finite prescription for its outgoing edges into A, F and old B and incoming edges from old B. A fresh A (with its new mate) or F can be given arbitrary incoming edges from finitely many B. Use the same graph on the common vertices at W and D. Existence follows by successively satisfying all finite requirements. Every finite induced isomorphism preserving sorts and defined on a set closed under mates extends to a symmetry by extending it one vertex or one pair at a time alternately in each direction. Symmetries preserve all displayed structure.

Ordinary arrows between either pair of sites are all maps h with the following properties.

1. They fix s and reflect edges. An edge from h(u) to h(v) requires an edge from u to v.
2. Each a goes to s or to an A vertex. In the latter case its mate goes to that vertex's mate.
3. B and z go to B, z or s, using only available vertices. No extra condition applies to E or F.

These rules compose. Maps on a mate-closed finite set satisfying the rules there extend by sending everything else to s. Deleting just one A, F or B vertex to s, fixing the rest, is also legal.

**Finite image requirements from W.** Given an arrow h from W to X, a finite pin S in W and a finite set T in X, some arrow h' agreeing on S hits all of T. Close S under mates and add s. For each required E vertex not already hit on S use a fresh E vertex as preimage and send its A mate to s. No retained A points to this target after applying h, since its mate would already supply the preimage. For any other needed vertex apart from s use a fresh F receiving edges from all B in S. No image of an A vertex points to these targets either. All these preimages emit universally away from s. This verifies edge reflection, including between the added preimages. Delete all unused vertices to s.

**A finite list for E.** At either site X and for a fixed finite mate-closed S including s, take all E points in S and one further E point. At any arrow h out of X every target E point can be hit by a member of this list after changing h only off S. If the image of a retained A points to it, use that A's mate. Otherwise send the extra point to it and delete everything else off S. Incoming edges can then be required only from images of universal emitters, whose preimages emit universally too. The same finite list works for all h.

**Restoring a pin.** Enlarge a pin S at W to contain s, close it under mates, give every B there an outgoing edge to a chosen F there, and every F there an incoming edge from a B there. Only finitely many additions are needed. Suppose h from W to X can be followed by an ordinary arrow making the composite agree on S with a symmetry of W. Then h embeds S as an induced copy respecting all sorts. Edges are reflected in both steps. The A markers force the E images, the loops force F images into E or F, and their incoming B edges exclude E. Each B stays in B by its outgoing witness. For any finite pin T at X there are arrows k from X to W and l back with kh the identity on S and lk the identity on T. Embed the finite diagram on T and hS back into W over the prescribed inverse, closing under mates. If it includes z use a fresh B with no outgoing edges to that diagram and no incoming edges from its B vertices. This realizes z's incidences, including the incoming edges from universal sources. The inverse on the finite diagram is legal since B may map to z. Complete both maps by deletion.

**An omitted vertex on return.** Let j be inclusion W to D. For every finite mate-closed S in W containing s and every v outside S in A, F or B, some k from D to W fixes S and sends z to a B vertex pointing to v. Choose it fresh with no outgoing edges to S and no incoming edges from B in S. Delete the remaining vertices. More generally for every arrow k out of D, every outgoing neighbour of k(z) is absent from its image, by edge reflection. Such neighbours are all individually deletable. This last assertion holds for every composite out of D.

## 2. The second coordinate and C

Use the following word equations independently of the graph. At each graph site X there is an ordinary level and one additional level for each countable ordinal α. Individuals are the vertices of X, unchanged by level or word. Use s and top for signature names.

At each relation type use the already constructed tuple domains of lower types at all sites and levels. At ordinary X an object x is a table. At every finite word w in letters αi (i a natural number) and every graph arrow h from X to Y, give a subset of the tuple domain at ordinary Y and one at each additional level of Y. At t use the empty tuple. Tables are equivariant in the target, so postcomposing h with a target symmetry translates the row by that symmetry. Require one finite source pin S for the entire table. Arrows to the same target agreeing on S give identical rows at all words and levels. Ordinary graph transport h acts by precomposition. Word transport to \(x_w\) prefixes w, in travel order. The two commute. Require at every residual y, including x,

1. \(y_{\beta i}=y\) for all β above some countable cutoff and every i.
2. For each α and all sufficiently large i,
\[
 (y_{\alpha i})_{\alpha j}=y_{\alpha j}\quad(j\ge i),\qquad
 (y_{\alpha i})_{\beta j}=y_{\alpha i}\quad(\beta>\alpha),
\]
and the initial level-α rows of \(y_{\alpha i}\) equal those of y at all ordinary graph arrows.

The first two displayed equalities concern whole tables. At level α of X use exactly the images \(J_\alpha x\), given by those initial level-α rows at all graph arrows and the sequence \((x_{\alpha i})_i\) of whole ordinary tables modulo eventual equality. Thus graph arrows act also at this level, commuting with J, and \(J_\alpha x_{\alpha i}=J_\alpha x\) eventually. A local parameter at this level returns to ordinary X at index i by taking \(x_{\alpha i}\) for any chosen lift x. Only eventual claims about returns are used. At any level the current extension is the initial row there at the identity graph arrow.

For precision, the operation for a term on ordinary parameters uses the following prescription. At each word and graph arrow take the shifted parameters, and at level α take J of these as well. Compute the current extension by the current clauses there. Application takes the section at the whole argument, abstraction evaluates the body on every local bound argument, quantification uses the whole local domain, and equality is of whole objects. On level-α parameters lift the parameters to ordinary X and take J of the ordinary answer.

This works by induction on terms. For a variable the prescription reads exactly its rows. At each step the current clauses use just proper subterms. They commute with symmetries by bijectivity at every type. A common pin fixes the entire shifted assignments, since postcomposition preserves agreement on that pin. A common cutoff and the finite maxima of the bounds in (2) work for the answer. For the last row requirement use \(J_\alpha y_{\alpha i}=J_\alpha y\) eventually on the parameters, before choosing any bound argument. The other equations follow from the whole parameter equalities. The J of an answer is independent of lifts because the level rows depend only on J of the parameters at each graph arrow and the returned parameter tuples agree eventually as whole objects. The prescriptions commute exactly with graph and word shifts on the ordinary part and graph shifts at each level. Return commutes eventually on a given finite parameter tuple.

These facts give substitution and β by sections and η by equality of the rows, with equality at an additional level also using the eventual whole answers on return. Equivariant current sets on a finite pin can be prescribed at an ordinary site by using translated rows whenever the map agrees on the pin with a symmetry of that site and empty rows otherwise, independent of words. Here the set only needs invariance under symmetries fixing the pin pointwise. The same prescription in just the α rows, then J, works at level α. In particular singletons separate, and the set of standard numeral iterates is admitted by symmetry. Thus the current Frege counts are the ordinary finite counts, by zero and deletion of one tuple at successor. H-valid equivalences hold on all shifted assignments and arguments, so their abstracts agree in all ordinary and additional rows, and as J images. This verifies Logical Equivalence and C.

Comparison with top at an ordinary site tests all rows, including additional levels. At level α it tests all local graph rows and, for cofinitely many i, all ordinary-table rows on return at i, including their further levels. Inclusion is computed the same way by comparing the meet with its left argument. Graph shifts preserve boxed facts and equality. All of these statements apply also to relations at fresh tuples. No cofinite intersection over the domain of a quantifier has been used.

## 3. Scalar Barcan and the two hats at ordinary W

Each word shift is onto there. For a single letter αi prescribe an arbitrary residual after that letter. Higher priorities stutter at the root, and all other first moves at or below α enter a permanently empty table. Use empty initial rows. For the second equation at α take the threshold strictly above i. This works with any pin of the prescribed residual. Iterate for a word.

Suppose a property of scalars necessarily accepts each original scalar. Consider one row of this property, at a word and an ordinary graph arrow h from W to X, and a scalar p at X. For a level row take p to be an ordinary lift of the desired scalar. Let T pin p. Replace h by h' agreeing on a pin of the tester and hitting T, by §1. Fix a preimage \(v_t\) for every \(t\in T\). There is an ordinary scalar at W mapping to p by h'. On a graph arrow f out of W, use the bits of p at any arrow u out of X to the same target with \(u(t)=f(v_t)\) for every t in T, or all zeros if none exists. Do this for all words and levels. This is well-defined by T, equivariant by composition with symmetries, and has finite pin. All the word equations hold since the same u or default applies across words and levels. On \(f=u h'\) it gives exactly p's rows at u. Now lift through the initial word shift too. Necessary acceptance of this original scalar gives the desired acceptance at h', hence at h. This proves BF at t.

Write \(Dq=\Diamond_{\ne}q\), so every current truth r must admit a further observation with \(q\land\Diamond r\). For any original truth q take an enlarged pin S as in §1 and a cutoff c of q. Define b true just on ordinary W targets with all letters strictly above c and graph map agreeing on S with some symmetry of W. This is an admitted scalar. Above c letters stutter at its initial state, and any letter at or below c enters permanent falsity. All additional rows are false.

At any row with b possible the word has only high letters and the graph arrow h has a continuation agreeing in composite on S with a symmetry. At level α there are no local rows satisfying b. Its possibility thus requires infinitely many returns with nonzero ordinary value, by duality with the cofinite rule for necessity. In particular α must be above c since otherwise every return kills b. To prove Dq take a local truth r. At ordinary level choose k and l by the restoration argument on S and a pin of r. After k, q holds, and after l the truth r is restored. At level α lift r to an ordinary scalar u. Return at every sufficiently large i. The original q is unchanged by the high letters, and \(J_\alpha u_{\alpha i}=r\). At the returned ordinary site take k and l using a pin of \(u_{\alpha i}\). After k, q holds, and after l and passage to level α the original r has been restored. This yields the required possibility by the cofinite rule. Therefore
\[
                      \Box(\Diamond b\to Dq).
\]
Taking q to witness two-hat necessity of any p proves ND-necessity of p.

## 4. The infinite inextensible field

Use E at every row. At either ordinary site take a tester necessarily accepting each current E-member. Given any observation, take the finite list for E for a pin of this tester. By varying the graph arrow off that pin, the images of these individuals cover E at the target. Neither word shifts nor level changes alter the individuals. Hence the tester includes E everywhere.

At an additional level use a lift of the tester and the finite list for its pin. The local graph rows are covered just as before. On a cofinite set of returns all individuals in this **finite** list are necessarily accepted together. Since the pin works for every residual, variation off the pin again gives coverage at every row on each such return. Thus E is weakly inextensible at every site and level. Its name is unchanged by all transitions, so E is inextensible. Its current extension is infinite.

## 5. The common pin for rigid fields

Let P be rigid on W at either the ordinary or an additional level. Use a mate-closed finite pin S of P containing s, taking a pin of a lift at an additional level. Let u be a tuple in its current extension. We show that deleting all vertices outside S to s fixes u.

First take v outside S in A, F or B. At D after j use the following tester. At a graph arrow k out of D accept just the tuples fixed by each deletion of a single outgoing neighbour of k(z) to s. Use this prescription at every word and level, taking its J image if needed. It is equivariant, has pin z and is constant in the word coordinate. Every current tuple at D necessarily passes. Indeed each indicated deletion d satisfies \(dk=k\). This equation acts on all tuples, including after word shifts at arbitrary observations. For an additional level, on return the same tester again accepts every graph image of every returned tuple since the equation holds for every k. So the weak inextensibility of jP bounds jP by this tester. Take the k from §1 omitting v with kj fixing S. As \(kjP=P\), its row includes u, proving that deleting v fixes u.

Now take v outside S in E. Let T be a mate-closed pin for u containing S and v. Choose a fresh F vertex f receiving **no** edges from B in S. Use an endomorphism h fixing S and all E in T except v, sending v to f and deleting the rest. Use l fixing S and all E in T except v, sending f to v and deleting the rest. The A mate of v lies off S. Hence the marker rule holds for both maps. The choice of f makes h reflect edges, and no B can point to v, so l also reflects edges. Then \(lhu=u\) since lh agrees on T with a composite of the harmless single deletions already proved. By persistence \(hu\) belongs to the current P since h fixes S. Thus deleting f fixes \(hu\). Applying l shows that deleting the pair consisting of v and its marker fixes u as well. Indeed l after deleting f after h is exactly lh followed by this pair deletion.

Compose these deletions over the finite T outside S. Agreement on T proves the assertion. Consequently each u has S as a pin since precomposing with deletion outside S makes agreement on S sufficient. At level α one can choose a lift with this very pin by applying that deletion to any lift.

## 6. Finiteness at ordinary W

Suppose P is rigid at ordinary W with distinct members \(a_n\) for \(n\in\mathbb N\). Use S as above. Choose a countable ordinal α above the cutoffs of P and of all these tuples. At level α the tuples \(J_\alpha a_n\) are still distinct since their return sequences are distinct constant sequences. They belong to \(J_\alpha P\) by persistence, and \(J_\alpha P\) is rigid. Section 5 applies to **all** current members there with pin S.

Make an ordinary tester at W, with every row full apart from certain ordinary W rows. The following states specify its word behaviour.

* Start with full rows. Letters above α do nothing. A letter below α enters a permanently full state. Letter αi enters state i.
* In state i ignore all higher priorities. Letter αj with \(j\ge i\) enters state j. A smaller j or lower priority enters the permanently full state.
* In state j omit just \(\pi a_j\) at an ordinary W row whose graph arrow agrees on S with a symmetry \(\pi\) of W. All other rows are full.

This is well-defined since \(a_j\) has pin S. It is equivariant and pinned by S. Higher priorities stutter. For the repeated-letter equations at priority α in state i one may take indices at least i. At lower priorities the letters lead to permanent fullness. The level rows are all full, so the level condition also holds. Call the tester R.

At level α every current tuple y of \(J_\alpha P\) necessarily passes \(J_\alpha R\). The level rows are full. Lift y to x pinned by S. For sufficiently large i, \(J_\alpha x_{\alpha i}=y\) and both repeated-letter equations for x hold. On return at such i, any later omission must occur in state j with \(j\ge i\). At that row the word shift of the lift is exactly \(x_{\alpha j}\), since only higher stutters and nondecreasing α indices can precede the omission after αi. The graph arrow acts like \(\pi\) on that tuple by its pin. Thus a hit forces \(x_{\alpha j}=a_j\), hence \(y=J_\alpha a_j\). This is possible for at most one j. Beyond it all returns pass at every row.

Yet at every return i, P returns to P and R omits \(a_i\) at the ordinary identity. This contradicts weak inextensibility of \(J_\alpha P\). Thus every rigid field at ordinary W is finite.
