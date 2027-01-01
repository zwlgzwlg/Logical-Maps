# A complete algebra with finite erasures

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

Full current extensions, Boolean Completeness at every relational type and necessary BF at all types can hold while Vicinity possibly fails. In particular Relational Choice holds here. Completeness of the algebra at the entrance does not assert internal Boolean Completeness at a later reading.

## An auxiliary Boolean interpretation

Take any complete Boolean algebra B with an interior L preserving arbitrary meets, including the empty meet, and satisfying Lb ≤ b and LLb = Lb. Use the following typed domains A and B-valued equalities D. Individuals form a singleton with equality one. For a tuple take the meet of the component equalities. At a relation type on arguments of lower types take all functions X from the product of their A domains to B satisfying
$$
 D(u,v) \le (X(u)\leftrightarrow X(v)).
$$
For two such entities define
$$
 D(X,Y)=L\left(\bigwedge_u (X(u)\leftrightarrow Y(u))\right).
$$
Thus at t the domain is B, with equality L of the biconditional. At each type D is a Boolean-valued equivalence relation by induction and preservation of finite meets. Its values are fixed by L and equality of value one is literal equality.

Application is slicing. A slice satisfies the function condition. If a context of parameters agrees to degree d, the meet of their D-values, corresponding terms agree to degree at least d. Indeed d is L-fixed. At application the function condition and agreement of the operators yield pointwise agreement of the slices above d, hence D-agreement above d by taking the meet and L. For abstraction, agreement on the same body with different bound arguments gives the function condition. Agreement when just the parameters change gives pointwise agreement above d, hence again D-agreement. For constants, truth functions are the Boolean operations, quantification takes the meet over the indicated A-domain, and identity uses D. These are admitted by the same inequalities. In particular D-agreement of predicates implies agreement of their meets to that degree. If identity is defined by indiscernibility it gives exactly D, since all predicates respect D and the predicate D(x,–) attains the bound when comparing x with another argument.

These clauses give the usual Boolean soundness of H. Substitution and conversions are literal by the function clauses, classical laws have value one, quantifier rules use meets or their dual joins and identity elimination uses the agreement just checked. Abstracts of H-equivalent bodies are literally equal since the bodies agree on every assignment. In particular necessity as identity with top has value L. BF at every type has value one since L preserves all meets.

## The classical root

Use one individual. Recursively each relational value consists of an arbitrary current extension on the root argument tuples and an arbitrary A component at that same type. Every projection to A is onto. Compute terms in the first coordinate by ordinary current evaluation, and in the second by the auxiliary interpretation on projected parameters, using all A arguments for the corresponding binder. In particular projection commutes with terms, also with partial application, where both coordinates use their respective slices. Root identity is literal on these pairs, equally given by current indiscernibility since singletons are available. Its projection is D. The two sets of clauses give substitution, conversion and the classical current H laws. For Logical Equivalence use agreement of the bodies at every root argument for the current coordinate and Boolean soundness on **all** auxiliary arguments for the second. Thus this is a C model. Use the individual and top values for constants.

Necessity at the root means truth now and auxiliary value one. BF at the root follows immediately by projection onto every A-domain, and the auxiliary calculation makes it necessary. Entailment of relations at the root is inclusion on current extensions and pointwise order in the other coordinate. Arbitrary unions on the first coordinate and pointwise joins on the second are available. Indeed pointwise joins preserve the function condition by Boolean distributivity against a fixed D-value. This proves local Boolean Completeness at every type. Current fullness gives Relational Choice and well-orderings by ordinary set-theoretic choice.

## Losing every candidate vicinity

Let B be the algebra of regular open sets of binary Cantor space. For finite F of natural numbers write e_F for setting bits in F to zero and put
$$
 L b=\bigwedge_{F\text{ finite}}e_F^{-1}(b).
$$
Each inverse image is a complete Boolean homomorphism. On every clopen piece specifying F's bits the map is a homeomorphism onto the clopen piece specifying all zeros there, so inverse image commutes with regularization and complement in B. The empty erasure and composition by unions give both interior laws. Write M for the dual of L. For the bit-one cylinder p_n we have M p_n=p_n, since an erasure cannot create a one.

A candidate b for Vicinity has auxiliary success degree
$$
 d=b\land\bigwedge_{p\in B}(\neg p\lor L(b\to Mp)).
$$
If d is nonzero choose a basic cylinder c below it and an n outside the coordinates specifying c. Then c∧p_n is nonzero, yet there L(b→p_n) is required. Erasing n takes this whole subcylinder inside c ≤ b while making p_n false. This contradicts the single erasure factor in L. Thus the degree is zero for every b, so the existential has degree zero as well. Hence necessary Vicinity fails.
