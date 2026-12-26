# Two Boolean coordinates with different CH

The two Boolean coordinates can both be atomless. The first adds sufficiently many Cohen reals to falsify CH; the second performs the same forcing followed by a collapse that adds no reals. Homogeneity of the common first stage gives agreement on every first-order analytical sentence. To obtain ordinary points of evaluation without introducing a Boolean atom, we use an elementary restriction and ultrafilters that realize the required quantifiers.

The [last section](#changing-analysis) gives two alternatives to the collapse. Both change which real sets exist. One retains atomlessness and the other gives a designated atom and intervals of every finite Boolean size.

## The two forcings

Work in ZFC. Put $\kappa=2^{\aleph_1}$ and let $P=\operatorname{Add}(\omega,\kappa)$, presented by finite partial functions from $\kappa\times\omega$ to $2$, ordered by extension. This forcing is ccc by the finite delta-system argument. It preserves cardinals and adds $\kappa$ distinct reals. Since $\kappa^{\aleph_0}=\kappa$, counting nice names gives

$$P\Vdash 2^{\aleph_0}=\check\kappa>\aleph_1.$$

In the $P$-extension let $Q$ consist of the countable partial functions from $\omega_1$ to $\kappa$, again ordered by extension. Importantly, these are the countable conditions of that extension. A descending countable sequence has its union as a lower bound. Deciding successive terms of a name for a countable sequence of ordinals and taking such a lower bound shows that $Q$ adds no countable sequences of ordinals. In particular it preserves $\omega_1$ and adds no reals. Density ensures that the generic union is a surjection onto $\kappa$. Thus $P*\dot Q$ forces CH.

Write

$$A_0=\mathrm{RO}(P),\qquad A_1=\mathrm{RO}(P*\dot Q),\qquad B=A_0\times A_1.$$

Both completions are atomless: every condition has incompatible refinements, using a fresh Cohen coordinate in the first forcing and a fresh collapse coordinate in the second. Consequently $B$ is atomless.

For each parameter-free sentence $A$ of second-order arithmetic, $P$ decides its truth in the ordinary structure of the natural numbers and all their subsets. Indeed, a permutation of Cohen coordinates can move the finite support of any condition off that of another. Such automorphisms preserve the assertion about the canonical number-and-set structure, so two conditions cannot force opposite answers. The subsequent forcing leaves that entire structure unchanged. Hence the two forcings give the same answer to each such $A$, although they give opposite answers to CH.

## The typed interpretation

Use the full Boolean-valued interpretation of *A Boolean-valued collapse which adds no reals*, with the following changes of algebra, individual domain and eventual designation. Take $D_e=\kappa$, $D_t=B$, and at every admitted arrow type take the full ground function space

$$D_{\sigma\to\tau}=(D_\tau)^{D_\sigma}.$$

Application is evaluation; abstraction forms the function given by evaluating the body at each possible argument. This belongs to the stated ground function space, also when arguments are themselves higher-order functions. Boolean connectives have their algebraic interpretations, quantifiers take meets and joins over the indicated ground domains, and identity at every type is the crisp test of literal equality. The value of $\Box p$ is $1_B$ if $p=1_B$ and $0_B$ otherwise.

In particular, equality of two predicates is not a test of their current coextension. Even the Leibniz test for identity separates different objects: the crisp characteristic function of a ground singleton is available at every argument type.

We first calculate values in this full interpretation. A representation by a site with ordinary witnessed quantifiers will then preserve the calculations.

## Real structures and their second-order properties

For each coordinate and each fixed ground tuple set $T$ of typed arguments, the available relations supply all names for subsets of $\check T$. In one direction a Boolean-valued function supplies the membership values of a name. In the other direction take the Boolean membership value of each tuple in a given name and use these values as the desired coordinate of a ground function, filling the other coordinate arbitrarily. Currying supplies the required typed relations.

This observation concerns relations applied to tuples, not a replacement of equality on the typed domains by equality of forced extensions. In particular, the objects serving as numbers and reals are ground labels with crisp identity, including when their type is itself relational. The induction and representation tests for a real structure range over all subsets of the relevant labelled carriers in the forcing interpretation. The subproperties and injection and bijection graphs in CH likewise range over all the required subsets and binary relations. Quantification over ground profiles suffices: Boolean joins allow a witness to vary with the forcing condition, and every named extension of a relation has a profile as above. These are precisely the nonmodal real-structure and cardinal comparisons used in the Boolean-valued collapse construction.

Every $D_\sigma$ has at least $\kappa$ elements. This holds by definition at $e$, at $t$ by the distinct Boolean values of the Cohen coordinate bits, and at arrow types by constant functions into the output domain. Choose disjoint ground labels for $\omega$ and $\kappa$ in each $D_\sigma$. In the first forcing there is a bijection from the latter index set to the reals. Its name also works in the iteration, since the second stage adds no reals. Use ordinary arithmetic on the number labels and the membership relation given by this enumeration on the real labels. The preceding profile calculation makes real structures available in both coordinates.

Conversely, any structure satisfying the native real-structure clauses in either forcing interpretation is isomorphic there to the ordinary number-and-set structure: induction has all subsets available, and the real labels represent exactly all subsets of the numbers, with uniqueness. Consequently all such structures agree on each first-order analytical sentence. By the common forcing decision proved above, for every $\sigma$ and every such $A$, one of the two universal verdicts about $A$ has value $1_B$. Its box therefore has value $1_B$. This proves the entire Necessity of Analysis schema.

For CH let $C_\sigma^+$ say that every real structure at $\sigma$ satisfies CH, and $C_\sigma^-$ that every such structure falsifies CH. Existence of the labelled structures rules out vacuity. The full availability of the comparison graphs and the opposite continuum calculations give

$$\lVert C_\sigma^+\rVert=(0,1),\qquad \lVert C_\sigma^-\rVert=(1,0).$$

Neither value is top. Thus $\Box C_\sigma^+\lor\Box C_\sigma^-$ has value zero, at every carrier type.

## Atomlessness, distinctness and infinity

Possibility is the crisp test of nonzero Boolean value, and propositional entailment is the crisp Boolean order. Every nonzero $p\in B$ has some $0<q<p$. The witness is literally different from $p$, and the universally quantified atomlessness sentence has value top. Its box does too.

Crisp identity gives necessary distinctness of distinct arguments at every type, and the universal sentence expressing this fact again has value top, hence is necessary.

For the individual infinity principles, all finite lists of distinct ground individuals remain distinct. More explicitly, let $n_k$ be the standard Frege numeral denotations counted at $e$. The crisp property of the ground set $\{n_k:k\in\omega\}$ is an admitted inductive property: it contains zero and is closed under the numeral successor operation. Thus the inductive finite-cardinality predicate admits no numbers outside this set, by the numeral argument of *A Boolean-valued collapse which adds no reals*.

On crisp ground properties, zero tests emptiness and the successor test removes one member and applies the preceding numeral. Induction on $k$ therefore gives value top for $n_k$ applied to a crisp $k$-element property and zero for $n_k$ applied to the universal individual property. The latter is infinite. These calculations prove both the negated finite-cardinality assertion and the assertion that every finite cardinality counted at $e$ can be instantiated, indeed already with a top-valued instance. Both universal principles have value top and hence so do their necessitations.

## A site with ordinary quantifiers

It remains to supply points without relying on an arbitrary ultrafilter to preserve infinite joins. Form the many-sorted first-order evaluation algebra of the preceding hierarchy, retaining the Boolean operations, application, modal operation and the evaluation maps of all pure typed terms on their finite lists of free arguments. Include the evaluation maps for abstraction and quantified formulas. This is a countable language. Take a countable elementary substructure, writing $D'_\sigma$ and $B'$ for the retained domains and Boolean algebra.

For every existential formula with retained parameters let $b$ denote its retained value and $b_a$ the value of its body at $a\in D'_\sigma$. In the full algebra every nonzero $d$ has a nonzero refinement below $\neg b$ or below some $b_a$. This is the join calculation expressed in the evaluation language, so elementarity gives the same refinement property with retained witnesses. Include also the dual requirements for universal formulas.

There are countably many requirements. Let $W$ consist of the ultrafilters on $B'$ meeting them all. Below any prescribed nonzero element, successively refine to meet the requirements and extend the resulting proper filter to an ultrafilter. Thus $W$ separates Boolean elements. At every $U\in W$ the existential value belongs to $U$ exactly when some retained instance belongs to $U$; the dual holds for universal quantification.

Give $W$ universal accessibility with a unique arrow between each ordered pair, including the identity arrows. All typed transports are identities. Interpret a retained proposition $b$ by $\{U\in W:b\in U\}$. Separation makes this representation injective and makes truth at every point equivalent to Boolean value top, exactly the specified modal operation.

At arrow types retained functions act on retained arguments. Distinct functions remain distinguishable: the existence of an argument with different outputs transfers by elementarity. Recursively these restrictions therefore represent literal typed identity faithfully. The evaluation equation for each abstraction transfers as well, giving its required function on every retained argument. Induction on terms and formulas, using the ultrafilter requirements at every quantified type, now verifies the typed interpretation and ordinary pointwise satisfaction. In particular, no external subsets of the restricted domains have been inserted as additional tests. Constants of a signature may be assigned retained denotations, since any formula using finitely many of them is covered by the corresponding parameter calculation.

All the top and zero values established above persist by elementarity and the representation. Designating any point of this single site gives all the positive principles simultaneously and the failure of Non-contingency of CH.

## Changing analysis

Use the same full hierarchy and elementary restriction. Work inside $L$, so $\kappa=2^{\aleph_1}=\aleph_2$. Keep $A_0$ as above. Change the second coordinate in either of two ways.

* Use the completion of the countable partial functions from $\omega_1$ to $2$, ordered by extension, with $D_e=\kappa$. This forcing splits every condition, preserves $\omega_1$ and adds no reals by countable closure. Both factors remain atomless, and the infinity argument for individuals still applies.
* Use $\mathcal P(\omega)$ with a single individual. Each principal atom evaluates the ground interpretation, and we designate the atom at zero.

The first factor forces failure of CH and adds a nonconstructible real. In the second factor CH holds and all reals are constructible, by [the constructibility test](ground-with-terminal-cohen-extensions.html#analysis-and-the-return-edges). In both versions $D_t$ has at least $\kappa$ labels from the first factor. These suffice for both sets of real structures, since in the second factor a subset of the labels suffices. Thus at $t$ the two boxed universal verdicts on constructibility both have value zero, as do those on CH. With $\kappa$ individuals the same holds at every carrier type. Crisp identity is unchanged.

In the isolated case first reason in the full hierarchy at the designated atom. Evaluation there preserves arbitrary meets and joins. Hence every current relation on the ground objects is available. For a serial relation with relational outputs, choose a function of the actual inputs and use that very function in the full domain. This gives Functional Choice.

For Mathematical Possibilism use the [singleton threshold argument](paired-stages-with-zero-arrows.html). In detail, the three tests for a well-order, a nonempty well-order and impossibility exhaust the inexact ordinal benchmark. On one individual the successor calculation is pointwise in the algebra. A rigid family at the designated atom containing only these tests there has crisp membership throughout, by boxed persistence. Thus its guarded intersection is again one of the tests. The predicate listing these three whole objects is available for induction. Any infinite current field contains a countable subfield larger than this benchmark, with all subsets and graphs available. Its strictly smaller subfields are finite, with finite powers coded on a finite part of the countable field by membership. Thus only finite Boolean algebras require representation. For one with $m$ atoms use the interval below the join of $m$ isolated atoms, including the empty join. The interval consists exactly of the subjoins, and its order is crisp.

Retain the designated atom when taking the elementary restriction. Every closed instance true there has a value above that atom, a relation preserved by elementarity. The ultrafilter generated by this atom realizes the quantifier requirements, since an atom has no nonzero proper refinement. This transfers both local conclusions without requiring the restricted hierarchy itself to contain arbitrary external functions.

Changing analysis in the two products is due to OpenAI Codex (New R-to-T), prompted by Daniel Kodsi, 25 December 2026. The joint treatment by elementary restriction is by OpenAI Codex, prompted by Daniel Kodsi, 26 December 2026.
