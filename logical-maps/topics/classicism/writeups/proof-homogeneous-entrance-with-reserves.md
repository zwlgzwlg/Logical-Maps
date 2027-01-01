# A homogeneous entrance with reserves for choice

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 1 January 2027.

**Result.** At one point A there are Rigid Comprehension and Strong Actuality, and necessarily Intensional Choice, Boolean Completeness at all relational types, Rigid Power and Tame Rigidity. At an accessible point K even the current field of false propositions has no weakly persistent copy. Necessity of Second-Order Analysis follows already by [the map implication](necessary-boolean-completeness-and-rigid-power-imply-necessity-of-second-order-analysis.html).

This adapts the [homogeneous entrance](proof-homogeneous-compression-power.html) to the finite defects used for [Intensional Choice at paired sites](paired-terminal.html). At A a single observation must be able to supply a reserve for a selector. Its images should leave infinitely many fresh labels even after further moves. We keep a countable support at each point of an observation space and allow identifications only over one marked label, so the support can be pulled back exactly even when an identification erases information. This also works with the simultaneous lifting of rigid parts.

## 1. Labels and contexts

Use a set N of size ℵ₁ with one marked label o. The monoid M consists of surjections N→N fixing o with finite fibre over o and singleton fibres elsewhere. These compose. A partial map on a countable domain containing o, fixing it, with finite fibre over o and at most one preimage for every other value, extends by matching the uncountable complements bijectively. In particular we can always extend countable partial injections fixing o to permutations fixing o. The labels are auxiliary, with a single individual throughout.

For an M-set a countable T containing o supports p if fp depends only on f restricted to T. A context P is a nonempty M-set of size at most λ = 2^ℵ₁, with each f acting onto. Each p has a specified support s(p). Require s(fp)=f[s(p)]. The support need not be least. Use equivariant surjections d:Q→P satisfying both

* s(dq) ⊆ s(q),
* if d(q')=fp then there exists q with d(q)=p and fq=q'.

Call these maps open. They compose, and the singleton with support {o} is terminal. Pullbacks of two maps to a common base use the union of supports on each pair. Their projections are open, since a lift in one factor can be matched in the other by the second clause. In particular each f acts onto the pullback.

**Reserves.** For any P a context over P has points (p,w,u). Here w:ω→N lists s(p), each element infinitely often, and u:ω→N is injective off finitely many positions with range meeting s(p) only finitely. Use the componentwise action and support s(p) ∪ ran u. The conditions are preserved by M since each f has just finitely many collisions and s(fp)=f[s(p)]. Given (fp,w',u') lift w' by distributing the occurrences of each value among its preimages in s(p), each infinitely often. Lift u' by choosing one preimage of each distinct value under f. This lift meets s(p) only finitely since u' meets its image only finitely. Thus the projection is open, and f acts onto since it acts onto P.

**Simultaneous lifting context.** Given P, p and any countable T containing s(p), there is one open R→P with a point r₀ over p satisfying the following. For each open d:Q→P and q over p, there is a span of open maps R ← D → Q over P containing (r₀,q), in which every incident pair (r₀,x) satisfies x=vq for some v∈M fixing T pointwise.

Use contexts coded on subsets of λ, recoding constructions by isomorphism when necessary. Index by all triples i=(Q,d,q) as above, a set. States over b∈P carry for each i a nonempty subset Sᵢ of the fibre of d over b. Act on b and take direct images on all components. The state also carries one common countable support B for b and all the sets under this action, containing s(b). Its transport is f[B]. This is well defined, since the image of a support supports the image.

Include the full-fibre state over each b with support s(b), admissible by openness. For r₀ use support T and Sᵢ={vq : v fixes T}. To see that T supports these sets, take f,g agreeing on T. For each v fixing T choose u fixing T with gu=fv on a countable support of q. Prescribe the identity on T and elsewhere on that support choose g-preimages of the desired values, using o for o. The partial prescription has a finite fibre over o and is injective into other values, since fv belongs to M and agrees with g on T. Extend on the complements. Thus fvq=guq, and reversing f,g gives equality of the direct images.

Close the states under M and the following inverse operation. For a state r' over fb, take over b
```
Sᵢ = {x : d(x)=b and fx belongs to Sᵢ(r')}.
```
These sets map onto Sᵢ(r') by openness. If B' is the support recorded at r', put B=f⁻¹[B']. This contains s(b) since f[s(b)]=s(fb) ⊆ B', and contains every collision point of f since o∈B'. Also f[B]=B'. To check support, each u fixing B has fu=vf for a surjection v fixing B', by factoring on the fibres. The map v fixes o and belongs to M since its composite with the surjection f belongs to M. Hence u sends each Sᵢ into itself. This forward stability gives support under direct image by the same lifting calculation as for r₀, replacing T by B and using a countable support of each x. Thus the constructed state maps exactly to r', including its recorded support.

There are at most λ states after this closure, since each step adds at most λ per state, and ω steps suffice. They form R, with open projection to P. Use the incident pairs (r,x), x∈Sᵢ(r), for D, assigning the union of the supports. Its projection to R is open by the direct-image law. Projection to Q is onto by the full states. For openness if fx∈Sᵢ(r'), apply the inverse operation with b=d(x). The resulting r has x∈Sᵢ(r) and fr=r'. This proves the span assertion.

## 2. Countable bookkeeping and the entrance

Pass to a countable elementary substructure of a sufficiently large H(θ) containing the preceding sets, the coded category and chosen constructions. For example take θ regular above the hereditary sizes of their sets of data. Use the objects, points, maps, pins and permutations in this substructure, evaluated on its labels. In particular the pins at K are the traces of internally countable subsets of N. All internal countable sets in the substructure have all their members there. Keep the internal finite-defect monoid and symmetries. All the preceding assertions hold for these data by elementarity, including extension of internal partial prescriptions and the spans with incidence and their witnesses. The category and each context are now externally countable. The interpretation below uses **all external profiles** satisfying the stated pin and symmetry requirements. We never extend an arbitrary external countable prescription as an internal map.

Here are details of the homogeneous sequence, following the cited construction. Build contexts P₀,P₁,… starting with the singleton and open projections cₖₙ:Pₖ→Pₙ for k≥n. Require for every d:Q→Pₙ some k≥n and a:Pₖ→Q with da=cₖₙ. Pull back d along the projection from the latest stage, dovetailing the countable requests.

Write πₙ for a formal projection. An observation into Q is a map from a stage into Q up to equality after pulling back to a later stage. A thread h consists of coherent points pₙ∈Pₙ, with the extension property that whenever d:Q→Pₙ and d(q)=pₙ, some observation a satisfies da=πₙ and a(h)=q. Such threads exist through every specified stage point. Given a finite prefix ending at m≥n, pull back Pₘ and Q over Pₙ, then lift the compatible pair to a further stage using the sequence property and surjectivity. Dovetail the countable requests. The property also works with any observation replacing πₙ by a pullback. For f∈M the pointwise image fh is again a thread by openness.

Let G be the group of invertible substitutions of observations given by coherent systems of observations into the Pₙ. Write ag for substitution into a, with a(hg)=(ag)(h). It preserves the thread property and commutes with M on threads. Two homogeneity facts will be used.

* Any two observations into Q are conjugate by substitution. If both project along a given map to πₙ, the substitution fixes πₙ.
* Two threads agreeing at n differ by a substitution fixing πₙ.

For the first fact, start with the given pair of observations. For the second start with the two projections at n and require matching values at the two threads. Factor the observation on one side through a stage as late as desired. Lift the other through the resulting open map from that stage, using the sequence property, or the thread property with the prescribed value in the pointed case. Alternate sides with cofinally large stages. The successive factorizations give inverse coherent substitutions since their consecutive composites are the stage projections. The initial match gives the required fixation or thread equality.

Use A with group G of loops and one entrance to K per thread, and K with the monoid M of loops. Compose with substitutions before an entrance and with the pointwise M-action after it. There are no returns to A.

## 3. Typed domains and choice

Use the singleton individual with identity transport, and top for all relational constants in any set-sized signature. At every relational type take all profiles assigning a subset of the target tuple domain to each arrow, including the empty tuple at t. Transport precomposes the profile. Postcomposition by target symmetries carries rows to their direct images, using G at A and the permutations in M at K. Impose these pin conditions.

* At K the row at f depends only on f restricted to one internal countable T.
* At A, for one n, the row at g∈G depends only on πₙg and the row at an entrance h depends only on πₙ(h).

These conditions persist under transport. A root substitution gives an observation represented at some later stage. At an entrance h one can use any internal support of πₙ(h). Agreement on the prescribed data also gives equality of whole transports by postcomposition.

The usual typed profile interpretation therefore gives C. Application uses rowwise sections on the transported argument. An abstract takes the truth extension of its matrix on all local arguments with the parameters transported along that arrow. Symmetries act bijectively and preserve current membership by equivariance, so these term clauses are equivariant, including quantification. A common pin for the finitely many parameters suffices. The clauses commute with transport by composition, hence give substitution and both conversions. Current quantifiers range over the stated domains. Haecceity profiles are available, since tuple images are pinned. Equality is literal, with different relations differing on a tuple at some continuation. Logical Equivalence follows by checking the theorem at every arrow on arbitrary local arguments. Box tests every arrow and entailment is rowwise inclusion.

For **Intensional Choice** at K, let F be necessarily inhabited, pinned by T. Enlarge T to U with countably infinitely many extra labels. For each f the row of F is invariant under the permutations fixing f[T]. The set f[U] minus f[T] is still infinite by finite defects. Choose a witness and move the part of its internal countable pin outside f[T] into this reserve by a permutation fixing f[T]. Such a permutation exists by internal countable matching, applied to the pins alone even for an external witness. This gives a witness fixed by all symmetries fixing f[U]. Choose one at a representative of each orbit of restrictions f|U and transport its singleton to that orbit. This is well defined, equivariant, pinned by U, and gives the required selector.

At A let F have pin n. Take an observation a into the reserve context over Pₙ projecting to πₙ. At a thread h write a(h)=(p,w,u). The entrance row of F depends only on p and is invariant under permutations fixing s(p) pointwise. Move a witness into a pin contained in s(p) ∪ ran u by the same argument. Every symmetry fixing (p,w,u) fixes this entire pin pointwise by the two listings. Thus choose singleton witnesses on orbit representatives of a(h) and extend equivariantly. The selector is pinned by a stage representing a on these rows. At the identity choose any current witness, and on root loops take its translates. Enlarge the stage pin to include a pin for this witness. The resulting profile witnesses Intensional Choice at A.

## 4. Exact images and power

A relation with current field E and extension h[E] at each arrow h is rigid. These exact images persist by composition, and a test necessarily covering every current member covers every subsequent image, at any starting point. Two coextensive weakly rigid relations are identical by applying weak inextensibility to each against the other.

**At K**, let E be closed under every u∈M fixing a pin T pointwise. Its exact image profile is pinned by T. Indeed if f,g agree on T, for x∈E take u fixing T with fu=g on a pin of x, by the preimage prescription in §1. Then gx=f(ux) belongs to f[E]. Reverse f and g. Equivariance is automatic. Every weakly rigid relation at K has a field E with this closure, using weak persistence and a pin T of the relation. Thus each such relation is the exact image and is rigid.

For a rigid F with this E take a rigid Y≤fF with current field L. Put D={x∈E : fx∈L}. Enlarge T to contain the preimage under f of a pin of Y. For every u fixing this larger pin, fu=vf with v fixing a pin of Y, by the same fibre calculation as in §1. Thus u[D] ⊆ D. Take the rigid exact image X of D. Then X≤F and fX=Y by coextension and rigidity, since f[D]=L.

**At A**, every current field E of a relation pinned by n is invariant under substitutions fixing πₙ. Its exact images are therefore admitted. For loops this follows by taking the quotient of two group elements with equal readings of πₙ. For entrances it follows because threads agreeing at n differ by a substitution fixing πₙ. This proves Rigid Comprehension, and any weakly rigid relation is again the exact image, hence rigid. The same argument gives the exact image for any subset invariant under the stabilizer of a specified observation, by passing to a stage representing it.

For a rigid root F with current field E and pin n take any entrance h and rigid Y≤hF with current field L. Put p=πₙ(h), and let T contain s(p) and a pin of Y. Use the simultaneous lifting context R of §1 and choose an observation a into R projecting to πₙ with a(h)=r₀, by the thread property. Set
```
D = {x∈E : lx∈L for every thread l with a(l)=r₀}.
```
The stabilizer of a preserves D, since it preserves E and permutes the threads in this test. Hence D has an exact rigid image X≤F. Certainly h[D] ⊆ L.

Take y∈L, so y=hx for some x∈E. Let k≥n pin x and put q=πₖ(h). Use the span for Q=Pₖ and d=cₖₙ with this q. Lift a through the span's projection to R, prescribing the pair (r₀,q) at h. The other projection b is an observation into Pₖ over πₙ with b(h)=q. By homogeneity b=πₖg for some g∈G fixing πₙ. Hence gx∈E and hgx=hx. At every l with a(l)=r₀ we have
```
πₖ(lg)=b(l)=vq=πₖ(vh)
```
for some v∈M fixing T. Thus lgx=vhx by pinning, and vy∈L by persistence and vY=Y. This proves gx∈D and h[D]=L. Coextension and rigidity give hX=Y. At root automorphisms lifting follows by inversion.

Together these lifts and persistence of rigid part membership give exact images of the power at every point for each rigid bound. Hence necessary Rigid Power holds, and since weak and full rigidity coincide everywhere so does necessary Weakly Rigid Power.

## 5. Joins and the missed extension

At A use the exact image of the current field of a family of relations. Taking the existential union over this image gives their join. Indeed its extension at each arrow is exactly the union of their extensions there. At K use the [amalgamation argument](symmetric-integer-paired-stages.html). For a family with current field E and pin T set
```
J_f = union of X_g over X∈E and g agreeing with f on T.
```
This is equivariant and pinned by T, and is an upper bound. For leastness let Z be any upper bound, U pin Z and V pin a contributing X, enlarging both by T. Find a permutation π fixing T and a map a∈M with a=f on U and aπ=g on V. Match each label of V outside T whose g-image is a nonmarked value in f[U] with its unique f-preimage in U. This preimage is outside T since the maps agree there. Move the rest of V outside T off U. Extend to a permutation. The two prescriptions now agree and their union has no collisions except over o, with finite fibre there, so extend it to a. All these data use just internal pins and maps. Since πX∈E, we obtain X_g=(πX)_a ⊆ Z_a=Z_f, proving leastness. Complementation gives all required meets at both points.

The scalar true just on root loops is a strong atom, since all root loops are symmetries and every transport to K makes this scalar bottom. At K any true scalar can be narrowed by requiring a fresh label outside its pin to avoid o. Both survival and collapse can be prescribed while fixing the pin, so Actuality fails there.

Finally the current field of false scalars is admitted at K by the formula λp.¬p. Were it the current extension of a weakly persistent F, choose a pin T of F and a label i outside T. The scalar with bit at f given by f(i)=o is equivariant and pinned, hence a present false member. Some f fixes T while sending i to o. This sends that scalar to top but fixes F, contrary to weak persistence. Thus even Weak Rigid Comprehension fails at K, at type tt.
