# Two independent returns and a homogeneous tag

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

**Claim in ZFC.** At one evaluation R in C there are Functional Choice, Boolean Completeness at t and Countable Boolean Completeness at every relational type for every counting stock. The universal individual property has no weakly rigid coextension. Its family of individual singletons has no join.

Use two readings R and S with two independent returns. At the second reading S every object has both an ordinary R tag and a tag in a homogeneous elementary extension. The ordinary tag distinguishes different inputs even under all the symmetries used to build a selecting operation. The other tag lets the same symmetries move an entered point out of the entrance image. The two tags agree on entered data in the sense of elementary transfer, while fresh arguments at S can have arbitrary combinations of tags.

## 1. The auxiliary set structure

Put D = (V_{ω²}, ∈) and let h embed it elementarily in T, in the membership language. We require that finite tuples of the same complete type in T are taken to each other by automorphisms, also over any fixed finite tuple, and that T realizes countable finitely satisfiable types over finite tuples. Both are available in ZFC. Take a chain from D with each next model |previous|⁺-saturated and use its union over ω steps. For homogeneity, start at a stage containing the two tuples with the given partial elementary map. Into the next stage extend it to include the previous stage on both sides, by going back and forth using saturation. Continue up the chain and take the union. For a countable type over finite parameters use one step after the parameters appear. Saturated extensions here need no restriction on their own sizes, by the usual elementary-chain construction realizing all small types.

For U in D, write U* for the set of T-members of h(U). Ordinary finite products and functions on these sets use their transferred codes. We always distinguish U* from h[U]. A pin is a finite tuple in T. An old pin has the form h(a) componentwise. A set or object is supported by a pin if the pointwise stabilizer fixes it under the specified action. Finite tuples may be packed as single parameters. The natural numbers at standard positions are fixed by every symmetry.

We use this observation repeatedly. Let V = V_α for a fixed limit rank α = ω·k below ω², containing ω. For any pin b there is a parameter c in (V_{α+ω})* such that a symmetry fixing c agrees on any specified finite tuple u from V* with some symmetry fixing b. Moreover if b is old, c can be chosen old.

For each ordinary membership formula φ(x,y), x of the length of b, record the table of φ(b,u) on all tuples u from V* of the indicated length. Each such table exists internally in T, by elementarity of the corresponding separation assertion over V in D. Pack the countable list of tables in a function on the internal natural numbers using saturation for the demands at the standard positions. The rank bound above suffices for each finite collection by the ordinary coding of tuples, subsets and sequences. When b = h(a), compute the entire list for a externally over D, a set of rank below α+ω, and take its h-image. Each ordinary formula gives the correct table on **all** of V* by elementarity. Now if g fixes c, tuples u and gu agree on all formulas over b. Homogeneity proves the assertion.

In particular, if each point of a domain has some support from V*, a subset supported by b is supported by c. For each such point use the preceding assertion on its own support. One can require both symmetries to fix additional old parameters that specify the domain by adjoining those parameters to b and keeping them as mandatory pins.

## 2. Domains and sizes

The individual domain X at R is V_{ω+2}, of size greater than the continuum. At S use X × X*. The entrance is J(a) = (a,h(a)). Write z and v for the two projections. A symmetry acts only on the second coordinate.

For a relation type τ = σ₁…σ_d t, including d = 0, let A and B be the products of the already defined argument domains at R and S. The empty product is a singleton. On B use the componentwise action. Write

* L for all subsets of B supported by some old pin,
* M for all subsets of B supported by some pin in T.

Take at R the domain R_τ = P(A) × C_τ, where C_τ is a low set of codes in D in external bijection with L. Denote its decoded elements by r_x for x in R_τ, using the second coordinate of x. At S take

    S_τ = M × R_τ × (R_τ)*.

The first coordinate at each reading is the current extension. The last two coordinates at S are z and v. Put

    J(x) = (r_x, x, h(x)).

Symmetries act by direct image on the current extension, trivially on the ordinary R tag considered as a code, and by their T-action on the last tag. The external decoding of the R code is **not** applied to the ordinary tag in this action. M is stable since the pin can be moved. Every S object has a finite support, and every J(x) has an old support.

At each step take the subgroup fixing h(R_σ) as a set for all the finitely many lower sorts occurring recursively, including X as needed. For the action on S_τ also fix h(R_τ). This last old parameter need only be added after choosing the code set. Restricting an action further by finitely many old pins never changes L or M since these pins can be adjoined to any support. Thus products of different sorts and later term calculations use compatible actions. There is no assumption that G acts on L or on the entrance diagram.

Here are precise bounds verifying that this recursion is possible. Give e depth 0 and each relation depth one above the maximum argument depth with empty maximum 0. Write α_n = ω·(5+2n), λ_n = |V_{α_n}|. At depth at most n we maintain

1. all R domains belong to V_{α_n},
2. each S point has a finite support in (V_{α_n})*,
3. every fixed finite product of S domains has at most λ_n orbits under the stabilizer of any extra finite pin.

At depth zero these bounds follow from X and the countable language, since finite T tuples over fixed finite parameters have at most continuum many types and hence orbits. At depth n+1 the observation in §1 compresses supports of rows on B into (V_{α_n+ω})*, with old pins for members of L. There are at most |V_{α_n+ω}| old codes for these supports, finite tuples included. For each fixed support there are at most 2^{λ_n} invariant subsets by (3). Hence choose C_τ in V_{α_{n+1}} of that required size, for example a subset of V_{α_n+ω}. All factors of R_τ and their product fit well below α_{n+1}. This proves (1), and the row supports together with the transferred tag and shape pins prove (2).

For (3) at the new depth, take finite supports of the finitely many new current rows and append the T tags. Over the extra pin and mandatory pins there are at most continuum many orbits of this combined tuple. Move it to a representative. With this tuple fixed each new current row is a union of at most λ_n argument orbits, giving at most 2^{λ_n} choices per row. Lower-depth components have at most λ_n orbits under this enlarged stabilizer. Ordinary tags have at most λ_{n+1} choices, giving the desired bound. In particular the external size of the saturated T is irrelevant.

All finite-arity maps on any fixed list of R sorts with values in another such sort have graphs in D. The ranks leave the same margin for the charts, projections and compositions of any fixed finite term. C_τ names rows by **literal bijection**. We transfer only ordinary low graphs, never the external decoding map.

## 3. Calculus

For operations on parameters write f at R and g at S. They satisfy, on whole values,

    J f(p) = g(Jp),       z g(y) = f(zy),       v g(y) = h(f)(vy).

Here h(f) denotes the transferred graph, acting on the full T domains. We require g equivariant under a subgroup fixing finitely many old pins, with the shape pins understood. Projections satisfy these conditions, and composition preserves them by transfer of graph composition. Individuals need only projections and constants. Take a fixed individual at R and its image at S, and for relational constants use top and its image.

To prescribe an operation into τ give its current readings F and G, respectively subsets of the parameter product times the remaining argument product. The R reading is arbitrary and the S reading is supported by an old pin. At R set f(p) to have current extension F_p and forecast G_{Jp}. This last row belongs to L since Jp has an old support. At S set

    g(y) = (G_y, f(zy), h(f)(vy)).

The current row belongs to M since y has a finite support. These prescriptions satisfy all three equations. For equivariance of g add h(f) to the old pins, including shape parameters as needed. The ordinary tag is unaffected and the T graph is then equivariant. The equations and the two readings determine the operation uniquely, since the first equation fixes the R forecast and the last two fix both S tags. There is no coherence requirement between z and v on fresh arguments.

For application use this prescription on the current section at each reading. Its R forecast on x,a is exactly the section of r_x on Ja. At S the ordinary tag is the R application of the ordinary tags and the T tag is its transferred application. The S current section test is equivariant by direct image. For abstraction use the current readings of the body with the bound argument adjoined to the remaining arguments. On subsequent application both current readings recover those of the body, so uniqueness yields beta. Eta follows by the same section calculation. Composition and uniqueness give substitution, including for abstraction after substituting parameter operations.

Use ordinary current truth tables and quantification over the whole local domains at the two readings. Each S quantification test is invariant by bijectivity of the actions on the quantified domains. Equality is literal at both readings and agrees with predicative identity because arbitrary individual singleton tests on every sort are admitted locally, using the point's finite support at S. These clauses give the local H laws. In particular an H-equivalence gives equal current readings on every tuple at both readings, and hence identical abstracts by uniqueness. This proves the required Logical Equivalence with its theoremhood restriction. It does not require any H-equivalence to be assumed at just one reading.

For a proposition the two R components are bits. At S there is one current bit and the two independent tags, each a pair of bits. Identity with top at R tests both R bits, hence a formula with given parameters holds necessarily there exactly when it holds currently and at S with the entered parameters. Equality with top at S tests all its components. For relations at R, the Boolean order is inclusion on both whole rows, since pointwise Boolean operations act on the two current readings and the code map is injective.

## 4. Functional Choice

Choose any function f assigning an R object of a given relational type to each argument of the input type, using ordinary choice in a serial relation. The same proof works for finite input tuples. We prescribe an operation whose R application at each a gives f(a) as a whole object. Use its required current extension as the section on a. For the S row we need a single supported subset whose section at Ja is r_{f(a)}.

For each a pick an old support h(b_a) for r_{f(a)}, packing finite pins into one code. By §2 we may choose all b_a at one bounded rank below ω², so the whole map b assigning b_a to a belongs to D. Let H fix h(b) and the necessary shape parameters. Set the S section at k Ja, for k in H, equal to

    k r_{f(a)}.

This is well-defined. The ordinary tags recover a, since they are unchanged by every k. An element of H fixing Ja fixes h(a), hence h(b_a) by the graph h(b), and so it fixes r_{f(a)}. Give the empty section elsewhere. This S row is H-invariant, so belongs to L at the operation type. The R object with these two rows therefore exists. Application gives precisely f(a) by the section calculation. This proves Functional Choice. No choice of an R element from an arbitrary orbit of fresh S arguments occurs.

## 5. Completeness and the missing weak copy

The scalar algebra at R has four elements. For any externally countable family at R take the ordinary union of each row. For the forecasts, compress the old supports to the common bound of §2 and form their sequence in D. A symmetry fixing its h-image fixes each original support by evaluating at each standard position. Thus the union belongs to L. The two-row order proves leastness. Every internally countable family at R is externally at most countable. Indeed all current subsets are available at R, so the ordinary collection of the standard finite cardinalities at any counting type is an available inductive field. This proves all required Countable Boolean Completeness instances.

Finally suppose an R predicate of individuals necessarily contains each original individual separately. Its S row contains (a,h(a)) for every a in X and has some old finite support. Since |X| exceeds the continuum, two different a,b in X have h(a),h(b) of the same complete type over that support and the mandatory shape pins. A symmetry fixing those pins carries h(a) to h(b). The S row therefore contains (a,h(b)). This point is outside the entrance image, and its singleton is supported by the old parameter h(b). Delete just this point from the forecast. The resulting R predicate still necessarily contains every individual but is strictly smaller in the two-row order.

A weakly rigid copy of the universal field would necessarily contain each such individual by weak persistence. Weak inextensibility would make it below every other such predicate, contradicting deletion. Equivalently the family of individual singleton predicates has no join. Its current name is available at R. Thus the same interpretation separates both conclusions without any extra set-theoretic hypothesis.


In fact, the same failure occurs for the singletons of any uncountable set of individuals. In a least bound, the forecast over an ordinary tag a from that set can contain only (a,h(a)). Otherwise restrict just that fibre to (a,h(a)), using the old pin h(a). The finite support of a least bound would therefore fix all these h(a) individually. Only countably many elements can be fixed this way. Each element outside definable closure over the support has another realization of its type by countable saturation, and homogeneity moves it. Countable families have joins by the preceding argument.
