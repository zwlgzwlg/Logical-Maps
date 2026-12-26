# Initial-segment arrows and Boolean Completeness

With an extra endpoint at the second object, countable lists can be merged in the order of their target images. This gives completeness for relational types and separates 5-necessity from two hats under necessary .3.

Work in ZFC. Take I as in [symmetric paired sites with dense cuts](dense-paired-cuts.html): countable strictly separated cuts (including one-sided cuts) are realized, and countable partial order isomorphisms extend to automorphisms. The construction of I there requires no additional set-theoretic hypothesis.

## Sites and arrows

Use two objects W and V with site orders I and I+{m}, respectively, where m is greatest. An arrow is a partial strictly increasing map whose domain is an initial segment, possibly empty or full. Compose partial maps ordinarily. These arrows compose because the inverse image of an initial segment under an increasing map is initial in its domain. Symmetries are all order automorphisms.

A countable prescription extends to an arrow provided the prescribed defined inputs precede the prescribed undefined inputs and the defined matches are strictly increasing. Indeed, take the downward closure of the prescribed defined inputs as domain. For ordinary-to-ordinary matches use homogeneity of I. If the last match involves an endpoint, handle it separately: extend the lower matches by an automorphism on I, adding an ordinary cut match above the lower matches and below the last match on both sides where applicable, and restrict the resulting map below that cut. Fill any remaining interval below the last input by an increasing embedding into the remaining target interval. More simply, for the endpoint case insert a fresh ordinary surrogate for each endpoint involved, above all the other prescribed positions on its side. Extend the ordinary matches including the surrogate match by homogeneity. If the source endpoint itself is prescribed defined, embed its entire ordinary predecessor order into the target segment below its prescribed image, respecting the lower matches: choose an ordinary source cut above all lower matches, match it to a target cut below that image, and embed the remaining source tail into the intervening target interval. For this last embedding one may take I to be interval-universal, as justified next.

In fact the extension argument only needs the following strengthening of the construction of I. Require an increasing embedding of I into every nonempty ordinary open interval. In the same ω₁-stage construction track, in addition to the partial automorphisms, an increasing embedding into each interval with endpoints already present. At each successor extend each tracked embedding to contain the preceding order in its domain, inserting fresh images in the required cuts inside its interval. This is exactly the forward half of the order extension construction, with the two interval endpoints as permanent bounds. There are at most continuum many tasks per stage. Unions give the required embeddings, without affecting the other requirements. This proves the prescription lemma, including the case of a greatest source input and bounded target image.

## Interpretation

Use one individual and the countably pinned equivariant tables of [symmetric paired sites with dense cuts](dense-paired-cuts.html) at every relational type, now on these arrows. Agreement on a pin includes agreement about undefinedness. Rows are subsets of the full target tuple domains, bits at arity zero. Transport is precomposition. The defined image of a pin pins the transport. Agreement on a pin implies equality of whole transports, by considering every continuation. Target symmetries act bijectively at every type. A current extension invariant under the pointwise stabilizer of a countable pin is admitted: on endomorphisms agreeing there with a symmetry use its translate of the extension, and elsewhere use empty rows.

The interpretation argument of the dense cut construction applies unchanged: abstractions evaluate on transported parameters and all local arguments, with the union of parameter pins sufficient. Equivariance follows by relabelling, including under quantifiers. Composition gives substitution and the conversions. Equality compares whole tables, and application uses current rows. Interpret relational names by top and individual names by the sole individual. Theoremhood equivalence gives identical abstract rows at all arrows and tuples, validating Logical Equivalence and hence C. Necessity tests every arrow and order is rowwise inclusion.

## The .3 axiom

Of arrows f,g from the same object suppose dom(g)⊆dom(f). On any countable pin, g can be matched by a postcomposite of f: prescribe the corresponding matches on defined f-images and deletion on the remaining defined images. Apply the prescription lemma. Consequently f cannot settle p while falsifying q if g settles q while falsifying p: match g on the pin of p. Domains are comparable, proving necessary .3.

## Boolean Completeness

Let E be the current extension of an admitted property of tables of any relational type. Enlarge its pin S to include m at V. Set J(f) equal to the union of x(k) over x∈E and arrows k with the same target agreeing with f on S. This is an equivariant S-pinned upper bound.

For an upper bound b pinned by P and a contributor x(k) with x pinned by L, enlarge P,L to include S. There is a source symmetry σ fixing S pointwise such that f on P and kσ⁻¹ on σ[L] extend together. To see this, merge their defined input lists in the order of their actual target images, identifying exactly equal images. This respects both input orders and the common defined S. Merge the undefined lists over their common S, keeping other positions distinct, and put this merged list after all defined inputs. The resulting countable order respects all common positions. At V the endpoint belongs to S, so no ordinary position is identified with it or placed above it. Realize the merged order keeping P fixed, by successive countable cut realization, and implement the placement of L by homogeneity. Apply the prescription lemma to obtain the joint arrow a.

Now σx∈E, and x(k)=(σx)(a)⊆b(a)=b(f). Crucially no target symmetry occurs. Thus J is least, for arbitrary argument types. Complementation gives the required GLBs at both objects.

## Weak inextensibility

For a current extension E pinned by N, including the endpoint if present, let Y(f) consist of ta for a∈E and arrows t agreeing with f on N and defined throughout some countable pin C of a containing N. This is equivariant and N-pinned. At identity the relevant restriction of t extends to a source symmetry fixing N, so the current extension is exactly E.

Suppose Z necessarily accepts every current member of Y, and pin Z by P⊇N. For ta∈Y(g) we need an endomorphism u fixing N and an arrow v agreeing with g on P such that vu agrees with t on C. Merge the defined positions of g on P with the positions of C in the order of their g- and t-images, identifying equal images. Append the undefined positions of P. Realize this order keeping P fixed, as above. At V, m∈N and t is defined there, so g(m)=t(m) bounds the entire merged defined list. Thus the placement of C extends to a symmetry u fixing N. The joint prescription gives v. Hence ua∈E and ta=v(ua)∈Z(v)=Z(g). This proves weak inextensibility at each object, not merely at W.

## Separation

At W define an empty-pinned property F accepting all propositions at W and exactly those admitting an ordinary-only pin at V. The V proposition testing definedness at m has no ordinary-only pin. Thus A=∀z Fz fails at the inclusion h:W→V.

For each z at W choose an ordinary point d above its pin. The true guard requiring definedness at d witnesses two-hat necessity of Fz: wherever that guard is distinctness-preservingly possible it is possible, hence d survives and all pin images are strictly below its image, thus ordinary. By the C results used in [symmetric paired sites with dense cuts](dense-paired-cuts.html) (two hats imply 5-necessity and 5-Barcan at t), A is 5-necessary.

At h every true W guard q is distinctness-preservingly possible. Given any true V test r, choose d above both ordinary pins. Return by f:V→W fixing those ordinary pins and sending m to d. Follow by g:W→V fixing the same pins and sending d to m. The prescription lemma applies. Then fh realizes q and gf realizes r, exactly the return test. Thus A is not two-hat necessary. Reflexivity also refutes the boxed comparison.

## Failure of necessary Inextensible Comprehension

If Y at W were an inextensible coextension of the universal property of propositions, pin it by N and take h the inclusion. At V let Z(v) consist of all transports of V propositions along arrows agreeing with v on {m}. This is an admitted endpoint-pinned table necessarily accepting every current proposition. Choose f:V→W fixing N and sending m to d above N. Then Y(fh) is universal, whereas every member of Z(f) has a pin bounded by d. The W test of definedness at a point above d has no such pin, contradicting hY≤Z. Thus Inextensible Comprehension fails at W and so cannot hold necessarily there.
