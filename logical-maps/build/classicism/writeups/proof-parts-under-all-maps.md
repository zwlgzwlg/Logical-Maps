# Rigid Power on all maps between an infinite base and a finite one

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 1 January 2027.

The conclusion is necessary Rigid Power for the variants of the symmetric two-object model with all maps. The proof also covers the pointed variants specified below.

## Model and inherited verdicts

Use the symmetric ideally-full semantics of the named models. Bases are A countably infinite and B nonempty finite. All maps between and within them are arrows. Designated groups are Sym(A) and the trivial group at B. Individuals are the points with these maps or a single individual with identity transports. At every relational type use all profiles assigning to each outgoing arrow h a set of tuples of target entities, equivariant for postcomposition by designated symmetries and pinned by a finite set of source points. Arrows with the same target agreeing on the pin get the same extension. Transport is precomposition, so (hF)ₖ = Fₖₕ. At B the pin can be all of B. For the *pointed variant only*, mark a point at each base, restrict maps and symmetries to preserve it and always include it in pins. For the unpointed settings omit this last requirement.

Application is current membership, abstraction takes the satisfaction extensions on transported parameters, quantification ranges over the admitted domains, and box uses all continuations. These clauses commute with transport. Agreement on the union of parameter pins yields identical transported parameters, and permutations reindex all continuations and domains bijectively, so abstraction is admitted. Distinct profiles differ on some tuple at some continuation, giving identity by necessary coextension. This is the established C construction, with relational constants top in the default setting. No new restriction on the signature is used.

Evaluate at A with B singleton. The existing map already records BF, Arithmetic and Analytic Necessitism, necessary Potential Infinity at t and failure of necessary Axiom of Infinity at t. See the model file and [symmetric two object all maps](symmetric-two-object-all-maps.html). In brief any tester pin permits changing an outgoing map to a surjection with a section, giving BF. Finite cardinalities are standard by the admitted family of standard iterates at every endpoint. The infinitely many scalar tests of pair identifications at A realize arbitrary finite counts via finite sets of scalars, and both sites see A. B has only four scalars by symmetry. The numerical profiles transport exactly. For analysis the small carrier types have only finitely many objects fixed by a given finite pin stabilizer, so cannot carry a real structure. At every other type a relational argument provides infinitely many orbits at A. Using arbitrary unions of these orbits at arrows ending at A and empty at B supplies continuum many coherent fixed labels and hence rigid structures, as in [symmetric maps to a doubleton](symmetric-maps-to-a-doubleton.html).

## New power argument

Write hD for the tuplewise image of a set D. A profile of exact images is rigid by composition. At B every tuple set has an admissible exact-image profile, so every rigid relation is of this form by coextensive weak rigidity. Its power is weakly inextensible there. Indeed if Y is rigid below kF, take the inverse image of its current extension inside F's current extension and form the exact-image profile. It lies below F and its k-transport equals Y by coextension and rigidity.

At A let F be rigid, E its current extension, and P any finite pin of F. Then

    F_h = ⋃ { gE : g agrees with h on P and has the same target }.       (1)

Persistence and pinning give one inclusion. The union profile is admissible by pinning and equivariance, and necessarily accepts E, giving the other by weak inextensibility.

**Subsets.** Suppose D ⊆ E is closed under all A-endomorphisms fixing P pointwise. Let X be (1) with D instead of E. Then X ≤ F, X has current extension D, and X is persistent by composition. In fact X is rigid.

At h landing in A, let a test Z pinned by U necessarily accept X_h. Consider a tuple ga in Xₖₕ with a in D, so g agrees with kh on P. Choose f agreeing with h on P and embedding A minus P into A outside U and h[P]. Take l agreeing with k on U and satisfying lf = g. This is possible by using k on h[P] and prescribing l separately along the new embedding. Then fa belongs to X_h, so ga belongs to Z_l = Z_k. This is weak inextensibility at h.

At h landing in B, consider the same tuple ga in Xₖₕ. As hF is rigid at B, Fₖₕ = kF_h. Thus ga is in the image of k on tuples. Choose r going back to B with krk = k, preserving the marked point in the pointed case. Hence kr fixes ga. Define f equal to h on P and rg elsewhere. Then kf = krg everywhere, since g agrees with kh on P. Thus ga = k(fa) and fa belongs to X_h. This gives exact images from h and finishes the rigidity proof.

**Lifting.** At A let Z be a tester necessarily accepting all rigid subrelations of F, and let M contain finite pins of F and Z. Given h and a rigid Y ≤ hF, we find j agreeing with h on M and rigid X ≤ F with jX = Y. Write L for the current extension of Y.

If h lands in A, take j agreeing on M and mapping its complement bijectively onto the complement of h[M]. Then j is onto, and F_j = jE by (1). Indeed any g agreeing on M factors as ju with u fixing M, and uE ⊆ E by persistence. Take P extending M with a j-preimage of each point of a pin of Y. Set D = {a in E : ja belongs to L}. For u fixing P, ju = vj for an endomorphism v since all nonsingleton fibres of j lie in M. This v fixes the pin of Y, so vL ⊆ L, and uD ⊆ D. The subset argument gives X with extension D. By (1) for X and surjectivity of j, X_j = jD = L.

If h lands in B, take j agreeing on M, onto via a fresh finite set of representatives for B outside M. Add these to M to form P. Take D to consist of tuples a in E pinned by P with ja in L. This is fixed pointwise under endomorphisms fixing P. For b in L ⊆ F_j use (1) with M to write b = ga, where a is in E and g agrees with j on M. Write g = ju with u fixing M and sending other points to the selected representatives. Then ua is in E and pinned by P, hence in D, with j(ua) = b. Again the subset argument gives X and X_j = jD = L by the common pin of all tuples.

In each case jF = hF and both jX and Y are rigid and coextensive, hence equal. Therefore Y belongs to Z_j = Z_h. This proves weak inextensibility of the power at A for every rigid bound. At B it was proved by inverse images. Power membership persists by 4, and the argument applies at both sites to all rigid bounds, giving necessary Rigid Power at every relational type.
