# Tame Rigidity without Rigid Power

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 1 January 2027.

Use the return of [the reduced-power construction](reduced-power-retraction.html), but instead of a sequence allow a forecast to consult finitely many ordered markers. Every finite list admits an earlier marker. This is the difference from the [single blue cut](proof-blue-cut-forecast-combined.html).

## An ordered collection of cuts

In the reflected ground of [the chain construction](proof-changing-universes.html) use a countable dense order without endpoints with two dense colours. At the red positions add mutually generic Cohen reals, using finite conditions. Take the symmetric universe M for colour-preserving order automorphisms with finite pointwise supports, of either colour. Use the ordinary symmetric forcing construction in the same bounded fragments as in the unlabelled cut construction. The ordered structure W of red reals with the distinguished blue cuts belongs to M. A blue position is the cut in the red order that it determines. Write B for the ordered set of these cuts. No enumerations of predecessors are needed.

We give two details about this universe. First, for any M relation on increasing n-tuples of B, its truth is constant on all tuples sufficiently far to the right. In fact this holds above the support of a name of the relation. A condition forcing one answer and a condition in the same generic forcing the opposite answer at another tuple agree wherever both specify bits below the bound. Move the first tuple onto the second, fixing the lower segment, and move all remaining red positions of the first condition above the bound away from those in the second. Blue points prescribe no bits. The conditions become compatible, impossible. This also applies with parameters, using a common bound on their supports. In particular if a parameter x varies over objects with names supported below one cut b, the same bound works simultaneously for all x, after including b.

Second, for each stock A used below there is in M an increasing family A_b exhausting A, with each element of A_b representable by a name supported below b. Use all hereditarily symmetric names up to a fixed sufficiently large ground rank for elements of A. Take the evaluations with supports placed below b and intersect with A. To see this family in M, either use the equivariant name for all such pairs of cuts and evaluations, or evaluate the ground descriptions from W as in the unlabelled cut construction. Concretely for each blue index i and each of the bounded names with a finite support below i put the pair of the cut at i and that name into a relation with trivial condition. The whole list is invariant and all component names are symmetric. The rank bound exists by taking the subnames of a name for A and closing the bound under the group. For the stock of reals a red real strictly above b is never in A_b. Move its position to a fresh position while fixing the support of a proposed lower name and preserving compatibility with a condition forcing equality. This would identify two different Cohen reals.

## The two readings

Take individuals ω, unchanged. At a relation type with lower tuple products D_R and D_S, in M put
```
R:  (E,b)     E ⊆ D_R,    b a forecast of a subset of D_S
S:  (T,a)     T ⊆ D_S,    a any whole R value of this type.
```
Thus R at this type is formed before S. Include empty tuples. A forecast is a finite list of distinct rational labels in increasing order, and a function on increasing lists of that length from B. Compare two by taking the ordered union of the labels and comparing the two values on their sublists for all sufficiently far right placements of that union. Identify equal forecasts. This is an equivalence since any extra finitely many positions can be filled, increasing the lower bound if necessary. Every test of equality, inclusion or application on finitely many representatives has a constant eventual answer by the first observation. These domains and their operations are M sets. The comparison uses all placements beyond some bound, with no required rate.

For a finite calculation write h(a) for the S value given by the forecast of a at the indicated placement, with tag a, and j for the tag projection. Thus jh is identity. All statements about h are eventual over the labels used. There is no need to select representatives for an entire M field.

Here are the C checks. At S use ordinary current application, with returned value given by application at R on the tags. At R evaluate the present section and use for its forecast the S section on entered arguments in the combined list. For an abstract take the two current extensions of the body on the respective **full** local tuple domains, the S one at entered parameters, and take as return tag of an S abstract the R abstract on the returned parameters. These are simultaneous recursions from proper subterms. In particular the function of placements giving the S extension is in M. Use empty or fixed definitions for constants. The R box of a scalar tests its current bit and the eventual bit, the S box tests its current bit and the R box of its tag. A boxed scalar with either answer is constant across continuations. Hence operations commute with return and eventually with entrance on each fixed tuple of parameters. These calculations give conversion and substitution.

Equivalently for the entrance take outside M an ultrafilter on order-preserving placements of the rational labels into B containing all tails on finitely many labels. Finite placements extend since the order is externally countable dense without endpoints. Enter the ordinary ultrapower of the S reading by the h maps and return pointwise, iterating as in the cited retraction. All comparisons in the base readings are M calculations. The ultrafilter agrees with them by eventual constancy. For each term the entered value is the pointwise S operation almost everywhere, including the entire S extension in the case of an abstract. Łoś on the two base structures with these operations therefore applies at each further stage. The two box tests suffice along every finite path because return after entrance is diagonal. Equality is detected by current and future extension, and different present objects are distinguished by singleton predicates. This gives the H-equivalence requirement as well. This external description uses no Choice in M.

We get ND at R by the diagonal and Pure B by return. Scalar orders are the four- and eight-element Boolean algebras at R and S, so Actuality and scalar Atomicity are necessary. Both have the usual natural individuals. For Gallin at R use the present E and the constant forecast testing jz∈E, so both decisions persist.

## Why every weakly rigid field is rigid

Let Y=(E,b) be weakly rigid at R. Choose a representative b with finite label list d. For a placement write G(d)=j[b(d)]. Weak persistence gives a∈G(d) eventually for each a∈E. Weak inextensibility gives G(d)⊆E eventually, by testing with the field full now and forecasting jz∈E.

Take a label c earlier than every label in d. Use a second test full now with forecast
```
jz ∈ (D_R)_c.
```
Here c on the right denotes the cut at the assigned position. It necessarily accepts each original tuple separately, since each has bounded support. Hence eventually, for all placements c<d, we have G(d)⊆(D_R)_c. Fix just one such c beyond the common bound. For **each** a∈E place d sufficiently far beyond this c to have a∈G(d). Thus E⊆(D_R)_c. If d is empty the same inclusion is immediate.

Now the eventual membership a∈G(d) is uniform on E by the first observation, using this fixed support bound and the support of the function G. Consequently G(d)=E eventually. This is the crucial surjectivity assertion, and does not assert b(d)=h[E].

For any S field with current extension T and tag Y satisfying j[T]=E, persistence toward the return follows from weak persistence of Y. An S tester necessarily covering T has a tag necessarily covering E, hence bounding Y by weak inextensibility of Y. Thus this S field is weakly rigid. Conversely, for any weakly rigid S field, weak persistence gives j[T]⊆E and the S tester full now with tag full except for the complement of j[T] on the R current row gives the reverse inclusion. Every R tester covering E necessarily can now be used as a tag with full S current row, proving weak inextensibility of Y. Weak persistence of Y follows by lifting each element of E to T. So weak rigidity is preserved on both steps, and iteration gives necessary Tame Rigidity.

## Why power fails

The individual field is rigid by the identity maps. At R consider the property of its rigid parts. Use the tester full now whose forecast at a single marker c accepts a predicate exactly when the **current trace of its return tag** lies in the bounded family of reals at c. It necessarily accepts each original part. Yet for each c choose a red real above c. The S predicate with that trace and with R tag of the same trace and constant forecast of that trace is a rigid part by exact images. It fails the tester. Thus the power is not even weakly inextensible. The two powers agree by necessary Tame Rigidity.

For failure of Atomicity at a relational type take a field empty now forecasting the predicates whose present traces are red reals above c. If an atom lies below it, each ordinary bit test on the trace decides one bit of the atom. The sequence of decisions is a real in M by Separation. On all sufficiently late placements of the atom's labels the forecast must consist only of predicates of that trace. Indeed if a different trace occurs on arbitrarily late placements, its first differing integer is an eventual constant: a function of a finite blue list into ω is eventually constant by the same support argument (fix one late tuple and its value). This contradicts the bit decisions. But a fixed trace cannot be a red real above arbitrarily late cuts. Thus there is no such atom.

## Making the marker available only in the middle

The new point is that the intermediate reading can make a distinction which the origin cannot make, **even though every object sent from the origin returns unchanged**.

Use the same M and a single blue marker at S.
Work with three readings R,S,V. All have individuals ω with identity maps. At relation types use, in this order,
```
R:    (E, F, H)           full current subsets on the R, S, V lower tuples
V:    (H, a)              V current subset, R tag
S:    (F, [c ↦ v(c)])     S current subset, germ of whole V values.
```
The last quotient is agreement for every sufficiently late blue c. All sets and functions here are internal to M. Enter x=(E,F,H) at S with current F and the **constant** germ (H,x). Enter V from S by the value at c and return to R by tag. As before only evaluation on a tail, or into an external ultrapower on that tail, is meant. Composite return on original parameters is diagonal.

Current sections and abstracts have the ordinary current extensions over the full local stocks. At R take the two other extensions of the matrix at entered parameters. In particular the **whole** V parameters from R are constant in c, so this is a single H in M. At V use the returned R operation on the tags. At S use the germ of the V operation on the representatives. These prescriptions commute on all three steps, using the R operation to check the returning tag. The R box tests three bits, the V box its current bit and the R box of the tag, the S box its bit and the eventual V box. These compute all finite paths by the same ultrapower calculation as above. Equality is detected since distinct germs differ eventually. Current singleton tests separate values. This gives C.

At R arbitrary current, intermediate and last subsets combine. This gives Boolean Completeness by rowwise unions, Atomicity by one-entry rows, and Intensional Choice by three individual singleton rows for a necessarily inhabited predicate. The singletons need not correspond. ND and Pure B follow by return. All three scalar orders are finite Boolean algebras by eventual constancy, and current-only bits are available. No such argument gives arbitrary singletons **inside a nonempty germ** at S. Indeed the last paragraph of the preceding section works at S with the forecast for the field of predicates interpreted at V and with bottom R tag. Thus relational Atomicity fails there.

The rigid individual field at R has the whole set of individuals at every reading. Its power at S fails weak inextensibility by exactly the one-marker test of the preceding section. Each of the individual subsets has an exact rigid spelling all around the cycle (use the same subset in all three rows). Thus Rigid Power fails at R. To check the remaining negative signs, at R give the field of all these exact spellings its direct images at S and V. This is the power field at R: any rigid part with the same extension agrees with the exact spelling by persistence and weak inextensibility. The same holds at S and V. In particular the field has a weakly rigid copy at R, since the two other extensions consist of precisely the images of its current members. At S it fails weak inextensibility by the marker test. By uniqueness even of weak copies this refutes Rigid Comprehension and Tame Rigidity at R. Its own weak power contains it at R but loses it at S, refuting Weakly Rigid Power by weak persistence.
