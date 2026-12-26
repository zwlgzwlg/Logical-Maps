# Two Boolean coordinates with different CH

The real numbers can have a fixed rigid presentation at every type while CH changes. Start where CH fails. Use two atomless forcings, one preserving the size of the continuum and one collapsing it to $\aleph_1$. Both preserve the reals. The new comparison graphs on those same reals account for the change in CH.

The [last section](#changing-analysis) gives two settings in which only one factor adds reals. One retains atomlessness and the other gives a designated atom and intervals of every finite Boolean size.

## The two forcings

Work in ZFC. To arrange the initial failure of CH, set $\kappa=2^{\aleph_1}$ and first force with $P=\operatorname{Add}(\omega,\kappa)$, the finite partial functions from $\kappa\times\omega$ to $2$ ordered by extension. The finite delta-system argument gives the countable chain condition, so cardinals are preserved. There are $\kappa$ new distinct reals and at most $\kappa^{\aleph_0}=\kappa$ nice names for reals. Thus the continuum in this auxiliary universe is $\kappa>\aleph_1$.

Use this universe as the ground for **both** Boolean factors. In it define

* $H$ by partial functions from $\kappa^+$ to $2$ of size at most $\kappa$,
* $Q$ by countable partial functions from $\omega_1$ to $\kappa$,

both ordered by extension. Take $A_0=\mathrm{RO}(H)$, $A_1=\mathrm{RO}(Q)$ and $B=A_0\times A_1$. Every condition splits at a fresh argument, so both factors and their product are atomless.

In $H$ a descending sequence of length at most $\kappa$ has its union as a lower bound. Deciding a name one entry at a time and taking unions at limits shows that $H$ adds no sequences of ordinals of length at most $\kappa$. This preserves the reals, $\omega_1$ and the cardinal $\kappa$, hence the failure of CH. The same argument for countable sequences shows that $Q$ preserves the reals and $\omega_1$. By density its generic union maps $\omega_1$ onto $\kappa$, so it forces CH.

For comparison, the original calculation over the initial universe used $\mathrm{RO}(P)$ and $\mathrm{RO}(P*\dot Q)$. Permuting Cohen coordinates can move any condition off the support of a second one. Thus $P$ decides every parameter-free analytical sentence, and $Q$ leaves the resulting number-and-set structure unchanged. This proves agreement on analysis. Moving $P$ before the construction also makes all the real labels available when defining the rigid structure.

## The typed interpretation

Use the full Boolean-valued interpretation of [A Boolean-valued collapse which adds no reals](boolean-valued-collapse-without-new-reals.html), with the following changes of algebra, individual domain and eventual designation. Take $D_e=\kappa$, $D_t=B$, and at every admitted arrow type take the full ground function space

$$D_{\sigma\to\tau}=(D_\tau)^{D_\sigma}.$$

Application is evaluation; abstraction forms the function given by evaluating the body at each possible argument. This belongs to the stated ground function space, also when arguments are themselves higher-order functions. Boolean connectives have their algebraic interpretations, quantifiers take meets and joins over the indicated ground domains, and identity at every type is the crisp test of literal equality. The value of $\Box p$ is $1_B$ if $p=1_B$ and $0_B$ otherwise.

In particular, equality of two predicates is not a test of their current coextension. Even the Leibniz test for identity separates different objects: the crisp characteristic function of a ground singleton is available at every argument type.

We first calculate values in this full interpretation. A representation by a site with ordinary witnessed quantifiers will then preserve the calculations.

## Real structures and their second-order properties

For each coordinate and each fixed ground tuple set $T$ of typed arguments, the available relations supply all names for subsets of $\check T$. In one direction a Boolean-valued function supplies the membership values of a name. In the other direction take the Boolean membership value of each tuple in a given name and use these values as the desired coordinate of a ground function, filling the other coordinate arbitrarily. Currying supplies the required typed relations.

This observation concerns relations applied to tuples, not a replacement of equality on the typed domains by equality of forced extensions. In particular, the objects serving as numbers and reals are ground labels with crisp identity, including when their type is itself relational. The induction and representation tests for a real structure range over all subsets of the relevant labelled carriers in the forcing interpretation. The subproperties and injection and bijection graphs in CH likewise range over all the required subsets and binary relations. Quantification over ground profiles suffices: Boolean joins allow a witness to vary with the forcing condition, and every named extension of a relation has a profile as above. These are precisely the nonmodal real-structure and cardinal comparisons used in the Boolean-valued collapse construction.

Every $D_\sigma$ has at least $\kappa$ elements. At $e$ this holds by definition. At $t$ the conditions prescribing different values at one fixed argument of $Q$ give $\kappa$ disjoint nonzero elements of $A_1$. At arrow types use constant functions into the output domain. Thus even at $e$ we can choose disjoint labels for $\omega$ and the ground reals. With a single individual instead, the same calculation works at every relational type, giving opposite CH verdicts already at $t$. At $e$ there could be no real structure and Analytic Necessitism would hold vacuously there.

Give the two carriers, successor and membership their crisp characteristic functions. For each of these relations membership persists. For any tester the assertion that it necessarily accepts every member has value zero or one, since every membership bit is crisp and every box is crisp. If the value is one, the tester takes value one on each member, so necessary inclusion holds. This verifies inextensibility with its leading box as well. Distinctness of the labels is necessary.

Neither forcing adds subsets of $\omega$. A name for a subset may take different old values under different conditions, but the join over the old real labels representing it is top. Hence these rigid relations form a real structure necessarily. This proves Analytic Necessitism at every type, and therefore [Necessity of Analysis](analytic-necessitism-implies-necessity-of-analysis.html).

In either factor any real structure is isomorphic internally to the ordinary structure of numbers and their subsets. Induction tests all subsets, and each subset has a unique real representative. This also explains why the CH comparison applies to every such structure.

For CH let $C_\sigma^+$ say that every real structure at $\sigma$ satisfies CH, and $C_\sigma^-$ that every such structure falsifies CH. Existence of the labelled structures rules out vacuity. The full availability of the comparison graphs and the opposite continuum calculations give

$$\lVert C_\sigma^+\rVert=(0,1),\qquad \lVert C_\sigma^-\rVert=(1,0).$$

Neither value is top. Thus $\Box C_\sigma^+\lor\Box C_\sigma^-$ has value zero, at every carrier type.

## Atomlessness, distinctness and infinity

Possibility is the crisp test of nonzero Boolean value, and propositional entailment is the crisp Boolean order. Every nonzero $p\in B$ has some $0<q<p$. The witness is literally different from $p$, and the universally quantified atomlessness sentence has value top. Its box does too.

Crisp identity gives necessary distinctness of distinct arguments at every type, and the universal sentence expressing this fact again has value top, hence is necessary.

For the individual infinity principles, all finite lists of distinct ground individuals remain distinct. More explicitly, let $n_k$ be the standard Frege numeral denotations counted at $e$. The crisp property of the ground set $\{n_k:k\in\omega\}$ is an admitted inductive property: it contains zero and is closed under the numeral successor operation. Thus the inductive finite-cardinality predicate admits no numbers outside this set, by the numeral argument of *A Boolean-valued collapse which adds no reals*.

On crisp ground properties, zero tests emptiness and the successor test removes one member and applies the preceding numeral. Induction on $k$ therefore gives value top for $n_k$ applied to a crisp $k$-element property and zero for $n_k$ applied to the universal individual property. The latter is infinite. These calculations prove both the negated finite-cardinality assertion and the assertion that every finite cardinality counted at $e$ can be instantiated, indeed already with a top-valued instance. Both universal principles have value top and hence so do their necessitations.

## A site with ordinary quantifiers

Use a countable many-sorted first-order language for the evaluation algebra, with application, the Boolean operations, the modal test and the evaluation maps of all pure terms on finite lists of parameters. Record the nontrivial Boolean algebra laws, function extensionality, crisp identity, the top test for the box and the recursive evaluation equations, including evaluation of an abstract on each argument. For an existential formula record universally in the parameters that its value is the least upper bound of the values of its instances. This is first-order by quantifying over Boolean bounds and arguments. Use the dual for universal quantifiers.

Include the closed top and zero equations just proved, in particular the top value at each type of existence of a rigid, necessarily real structure and the zero values of both boxed CH verdicts. This countable theory is specified in the original universe. Its sentences contain no names for the added reals. The preliminary forcing $P$ forces that it has a model, namely the full evaluation algebra just used. Any finite proof of contradiction in the original universe would remain one in the extension. First-order completeness therefore gives a model already in the original universe. Pass to a countable elementary substructure with domains $D'_\sigma$ and Boolean algebra $B'$. Only the stated evaluation laws and verdicts need to descend. In particular this step requires no assumption on CH in the original universe.

For every existential formula with retained parameters let $b$ be its value and $b_a$ the value of the body at $a\in D'_\sigma$. Every nonzero $d$ has a nonzero refinement below $\neg b$ or below some $b_a$. Otherwise $d\le b$ and $\neg d$ bounds all instances, contrary to leastness. Include the dual requirements for universal formulas.

There are countably many requirements. Let $W$ consist of the ultrafilters on $B'$ meeting them all. Below any prescribed nonzero element, successively refine to meet the requirements and extend the resulting proper filter to an ultrafilter. Thus $W$ separates Boolean elements. At every $U\in W$ the existential value belongs to $U$ exactly when some retained instance belongs to $U$, and dually for universal quantification.

Give $W$ universal accessibility with a unique arrow between each ordered pair, including the identity arrows. All typed transports are identities. Interpret a retained proposition $b$ by $\{U\in W:b\in U\}$. Separation makes this representation injective and makes truth at every point equivalent to Boolean value top, exactly the specified modal operation.

At arrow types retained functions act on retained arguments. Distinct functions remain distinguishable: the existence of an argument with different outputs transfers by elementarity. Recursively these restrictions therefore represent literal typed identity faithfully. The evaluation equation for each abstraction holds as well, giving its required function on every retained argument. Induction on terms and formulas, using the ultrafilter requirements at every quantified type, now verifies the typed interpretation and ordinary pointwise satisfaction. In particular, no external subsets of the restricted domains have been inserted as additional tests. Constants of a signature may be assigned retained denotations, since any formula using finitely many of them is covered by the corresponding parameter calculation.

All the recorded top and zero values persist by elementarity and the representation. Designating any point of this single site gives all the positive principles simultaneously and the failure of Non-contingency of CH.

## Changing analysis

Use the same full hierarchy and elementary restriction. Work inside $L$, so $\kappa=2^{\aleph_1}=\aleph_2$. This time put $A_0=\mathrm{RO}(\operatorname{Add}(\omega,\kappa))$ directly in $L$, with no preliminary forcing. Choose the second coordinate in either of two ways.

* Use the completion of the countable partial functions from $\omega_1$ to $2$, ordered by extension, with $D_e=\kappa$. This forcing splits every condition, preserves $\omega_1$ and adds no reals by countable closure. Both factors remain atomless, and the infinity argument for individuals still applies.
* Use $\mathcal P(\omega)$ with a single individual. Each principal atom evaluates the ground interpretation, and we designate the atom at zero.

The first factor forces failure of CH and adds a nonconstructible real. In the second factor CH holds and all reals are constructible, by [the constructibility test](ground-with-terminal-cohen-extensions.html#analysis-and-the-return-edges). In both versions $D_t$ has at least $\kappa$ labels from the first factor. These suffice for both sets of real structures, since in the second factor a subset of the labels suffices. Thus at $t$ the two boxed universal verdicts on constructibility both have value zero, as do those on CH. With $\kappa$ individuals the same holds at every carrier type. Crisp identity is unchanged.

In the isolated case first reason in the full hierarchy at the designated atom. Evaluation there preserves arbitrary meets and joins. Hence every current relation on the ground objects is available. For a serial relation with relational outputs, choose a function of the actual inputs and use that very function in the full domain. This gives Functional Choice.

For Mathematical Possibilism use the [singleton threshold argument](paired-stages-with-zero-arrows.html). In detail, the three tests for a well-order, a nonempty well-order and impossibility exhaust the inexact ordinal benchmark. On one individual the successor calculation is pointwise in the algebra. A rigid family at the designated atom containing only these tests there has crisp membership throughout, by boxed persistence. Thus its guarded intersection is again one of the tests. The predicate listing these three whole objects is available for induction. Any infinite current field contains a countable subfield larger than this benchmark, with all subsets and graphs available. Its strictly smaller subfields are finite, with finite powers coded on a finite part of the countable field by membership. Thus only finite Boolean algebras require representation. For one with $m$ atoms use the interval below the join of $m$ isolated atoms, including the empty join. The interval consists exactly of the subjoins, and its order is crisp.

Retain the designated atom when taking the elementary restriction. Every closed instance true there has a value above that atom, a relation preserved by elementarity. The ultrafilter generated by this atom realizes the quantifier requirements, since an atom has no nonzero proper refinement. This transfers both local conclusions without requiring the restricted hierarchy itself to contain arbitrary external functions.

The original common Cohen stage and the separate singleton construction with two closed forcings are due to GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026. The combination at all types and the transfer of the evaluation laws are by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 26 December 2026.

Changing analysis in the two products is due to GPT-6.3 Astra (OpenAI) in New R-to-T, prompted by Daniel Kodsi, 25 December 2026. The joint treatment by elementary restriction is by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 26 December 2026.
