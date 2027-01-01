# One list suffices for renewable witnesses

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 1 January 2027.

**Result.** Even Logical Necessity and necessary Intensional Choice, Boolean Completeness and Weakly Rigid Power together allow failure of Weak Rigid Comprehension.

## Independent maps

Individuals are a countably infinite set A. The indices of sort d are all ordered lists of d distinct individuals, for each d ≥ 1. Identify singletons with individuals. Adjoin two fixed markers to sort 2. An arrow is any sort-preserving function on the indices fixing the markers. In particular the image of a list has **no prescribed relationship** to the images of its entries. The symmetries are the permutations of A acting entrywise on every sort. Write arrows on the left.

Use the one-object symmetric tables of [the underlying symmetric tables](renewable-pins.html). A relation has an extension on the entire local tuple domain at each arrow s. Require X(gs) = g[X(s)] for symmetries g, and X(s) to depend on s on just a finite set P of indices, its pin. Transport by s precomposes on the right. Every finite pin can include the markers. Agreement on P gives agreement of entire transports by composition, and s[P] pins the transport. Thus sections and abstracts on shifted parameters have the joint pin. Symmetries permute the local domains preserving application, so the row rule is equivariant also for binders. This gives C by the usual action argument. Any extension invariant under the pointwise stabilizer of a finite pin is admitted currently, using its translate at restrictions matching a symmetry and empty elsewhere.

For a finite set of individuals take as closed pin all lists using just those individuals, plus the markers. It is finite because the entries are distinct. Off a closed pin any finite collection of indices can be moved off any finite forbidden set by a symmetry fixing the pin.

**Intensional Choice.** A pinned table inhabited everywhere has just finitely many symmetry types of restrictions s on its pin P. Choose one witness per type at representative rows. Bound the number of individuals occurring in their pins by m. Let l be the sum of lengths of the list indices in P, omitting markers. Add one list of length greater than l + m + 2 to P. At every reading its image contains more than m individuals outside all entries in s[P]. Hence, fixing the entries in s[P], a symmetry can place the entire extra support of the translated witness inside this one list. That witness is fixed by the enlarged image stabilizer. Choose one such witness per enlarged orbit and extend equivariantly to give a singleton table.

**Boolean Completeness.** For a current family D with closed pin P, take at s the union of X(u) over X in D and u agreeing with s on P. This is a pinned equivariant upper bound. Given any other upper bound with pin Q, move the pin of X off Q by a symmetry g fixing P. One arrow v can agree with s on Q and satisfy vg=u on the pin of X, by independent prescription. Now X(u)=(gX)(v) and gX belongs to D. This proves leastness.

## A common lifting calculation

For a field E of tuples and any finite pin P including the markers put
$$
 B_P(E)(s)=\bigcup_{d|P=s|P}d[E].
$$
This table is equivariant by postcomposition and pinned by P. It has current extension E if E is closed under maps fixing P.

In fact it is always rigid. Persistence follows by composition. At the row s let a tester with pin Q necessarily accept every member there. For d agreeing with ts on P, factor d=vu so that u agrees with s on P and v agrees with t on Q. Off P send indices by u injectively outside Q and s[P], preserving sorts. Now prescribe v as required there. Thus d[E] passes the tester at t. This proves weak inextensibility after every shift. Conversely for any weakly rigid F with pin P and current extension E, persistence gives the inclusion of this union in each row. Testing against the union gives equality. In particular weak rigidity implies rigidity.

Fix F and a tester necessarily accepting each current rigid part of F. Enlarge P to pin both. At s let X be a rigid part of sF, with extension V and pin Q containing s[P]. Choose j agreeing with s on P and bijective from the complement of P onto the complement of s[P], separately in each sort. Then
$$
 F(s)=j[E].
$$
Indeed any d agreeing with j on P factors as ju with u fixing P. Let C consist of P together with the outside preimages of Q. Set D equal to the set of elements of E whose j images lie in V. For any u fixing C one has ju=vj for some v fixing Q. This follows because all collisions of j are inside P, which u fixes. Hence u[D] lies in D by persistence on E and V. The rigid table B_C(D) is thus a part of F with current extension D. At j its extension is exactly j[D]=V by the same factorization fixing C. The two rigid relations with that extension are identical by weak inextensibility and persistence. So the tester accepts X at j, hence at s. This proves weak inextensibility for the property of rigid parts. It persists and is therefore rigid by the characterization just proved. This gives both powers.

Yet the field of unequal pairs of individuals has no weakly persistent copy. Outside any proposed pin collapse two individual indices while leaving the pin unchanged. The image of that pair would have to be a member of the unchanged current field.

## Remaining signs of the one-class setting

For Inextensible Comprehension use the preceding union at injective restrictions, except that at restrictions agreeing with a symmetry use the translate of E itself. Use a closed pin P of the original relation and empty rows at noninjective restrictions. At a shift s injective on P, any later member comes from d agreeing with ts on P. Extend the restriction of s on P to a unit k, a symmetry in the exceptional case. The member is then the image under d times the inverse of k of a present member at s. To make that map agree with t on an arbitrary tester pin, move the present member's separate pin away first, fixing s[P]. In the exceptional case use a symmetry since s[P] is closed. In the union case any unit fixing s[P] preserves the field, so one can use independent permutations on the index sorts. Combine on the two pins as in the Boolean argument. This proves weak inextensibility at every shift.

The least finite support argument for Transversal in the cited one-class proof now uses just A. Every current field is supported by the individuals in its pin, and has a least such support by the transposition argument. Use its translates when the individual restriction on this least support is injective, and empty rows otherwise. These canonical representatives form an invariant field, one per current extension. Every nonzero scalar splits by sending a fresh ordinary pair index to either fixed marker. All the pure conclusions hold necessarily.

For Logical Necessity use the original finite-request argument. Start the finitely many individual constants at distinct individuals. For each request with a witnessing assignment, use a surjection having the requested individual images and sending a separate pair index to the second marker, the other request indices to the first. Independent maps permit a marker-preserving right inverse. On the indicated marker pattern use the relational witness transported by that right inverse. Use empty rows on other patterns. The finite pins and equivariance are preserved. The requested surjection then recovers the entire witness. Compactness as in the cited proof handles arbitrary signatures.
