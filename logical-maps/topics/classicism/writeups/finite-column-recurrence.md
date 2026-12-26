# Recurrent arithmetic without real number structures

There is a model of C satisfying Necessary Distinctness, Analytic Necessitism, Necessity of Second-Order Analysis and Non-Contingency of CH at one site, but not Necessity of Arithmetic there. The three analysis principles hold because there are no real number structures, even at higher types.

The construction adds varying numerical predicates while preventing their current extensions from being indexed uniquely by whole entities. The distinction between equality of extensions and identity of entities is essential.

## The starting model

Use the public construction **Arithmetic can change between recurrent worlds**. We recall the features needed here. There are positive and negative sites, with arrows given by finite journeys, including identities and composites. Positive satisfies Necessary Distinctness. Individuals are the numbers of the respective set universes. Their arithmetic graphs have coherent interpretations, with the ordinary local arithmetic extensions at both sites. Indeed the graphs in that construction use the arithmetic definitions at each phase and the corresponding positive tails. The individual transports are initial numeral embeddings, followed where appropriate by the fold isomorphism. In particular they preserve the calculations on codes of finite strings, permutations and their compositions. Induction holds for every admitted numerical predicate. A fixed first-order arithmetic sentence $\theta$ holds at positive and fails at negative.

We may take this starting model countable. For clarity, take a countable elementary substructure of its many-sorted first-order presentation with sites, arrows, typed fibres, application, transport and the arithmetic interpretations. Include the two sites and the generating arrows. Each comprehension instance is first-order in this presentation: its witness must give the specified evaluation on every arrow and every tuple at its target. The separation, induction and transport assertions used here are likewise first-order, instance by instance. The arithmetic signs and Necessary Distinctness are preserved. We call this the old model.

## Conditions and symmetries

At each old site use its numerical codes for internally finite binary strings, ordered by extension, with longer strings stronger. Index bits by pairs of numbers using a fixed arithmetic pairing. The first index is called the column. All numerical constructions below use the coherent arithmetic graphs.

An upward-closed set $U$ of strings is regular if

$$s\in U\quad\longleftrightarrow\quad\forall r\supseteq s\ \exists t\supseteq r\ (t\in U).$$

The right side defines regularization of an upward-closed set. Use regular-open Boolean operations: intersection, complement given by having no extension in the set, and regularized union. These calculations are old-language definitions whenever the inputs are admitted. In particular a union indexed by an old definable range uses an old existential quantifier, not an external powerset.

Let $G$ consist of the internally coded permutations of strings of some length $d$, acting on longer strings by changing just that prefix. Identify presentations by extension to a common length. Let $H_m$ consist of those permutations leaving every bit in columns below $m$ unchanged. Such permutations can depend on the values of the unchanged bits. The action on a regular open is determined on strings of length at least $d$ by the permutation, and on shorter strings by regularity. These operations and the subgroup tests are arithmetic or old predicate definitions. The strings of length at least $d$ are dense, and there the action is an order isomorphism. Consequently the action commutes with the Boolean operations and regularized unions. All these statements apply to internal lengths as well as ordinary ones.

## Representing the new types

Use old types of representatives recursively. Individuals remain individuals. A relation on a tuple of new types is represented by an old relation on the corresponding representative types with one extra individual argument for a string. This includes propositions, for which there are no other arguments. Ignore nonstring inputs.

Define the action on representatives recursively, fixing individuals and putting

$$(gF)(\bar a)=g\bigl(F(g^{-1}\bar a)\bigr).$$

Here a value on a tuple denotes a set of strings. This is an old abstraction: on long strings use inverse prefix substitution, and on short strings use the regularity test on long extensions. The recursion on argument types defines the substitution on raw representatives without any need to choose quotient representatives. It commutes with transport, since abstraction specifies the formula at every future tuple.

Individuals are admissible and have their old identity. At a relation type call $F$ good if, necessarily, its values on admissible tuples are regular opens and respect equivalence of those tuples. For good representatives define $F\equiv F'$ by necessary agreement of their string sets on all admissible tuples. Finally require for admissibility, besides goodness,

$$\exists m\ \Box\forall g\in H_m\ (gF\equiv F).$$

All these are old formulas. The leading box in the support requirement includes permutations first available at a later site. The recursion first defines goodness and equivalence using the lower types, then admissibility at the present type.

Here are the action and quotient checks. Inductively the lower actions permute admissible classes, and therefore the displayed action takes good representatives to good representatives, preserves equivalence and satisfies the group laws modulo equivalence, by evaluation at every future tuple. If $F$ has support bound $m$, increase that bound to cover the columns of the whole prefix on which $g$ operates. For the increased bound $k$, conjugating $H_k$ by $g$ or its inverse takes it into $H_m$, also after transport. Thus $gF$ is admissible. The same induction applies at the empty tuple. Admissibility and equivalence persist along arrows, so the new domains of admissible classes have well-defined transports.

At positive these transports reflect identity. Indeed normalize a good representative by the old abstraction which returns its string predicate on admissible tuples and strings and returns false otherwise. Two such normalizations are identical old entities exactly when the good representatives are equivalent, by old separation and necessary agreement. Normalization commutes with transport. Old Necessary Distinctness therefore gives the assertion, including for propositions; for individuals use old identity directly.

## Worlds and comprehension

Over each old site take all filters of strings meeting the following requirements: for every admitted upward-closed set, the filter contains a string in it or a string having no extension in it. Such filters exist through every specified condition by countability and successive extension. Use the usual filter convention of closure toward weaker conditions and directedness toward stronger ones. A new arrow consists of an old arrow and any choice of source and target filters over its endpoints. Composition uses old composition. In particular all filters over a single site are mutually accessible by lifts of its identity. Domains and transports are those just constructed, independent of filters. Application is true when the filter meets the indicated regular open.

We verify comprehension explicitly. Start with the relational language of full applications, identities, Booleans, quantifiers and modality. Assign each formula with representatives as parameters an old definable regular open. Application uses its indicated value; identity uses the full or empty open according to equivalence. Use the Boolean operations above and regularized union over admissible representatives for existence. For necessity use the full open if at every old future the matrix has full open, and the empty open otherwise. This last test is an old modal formula on the transported parameters.

Truth at a filter is exactly meeting the assigned open. For existence, the unregularized union is itself admitted by old abstraction, so the deciding requirement ensures that meeting its regularization entails meeting the union, with an actual witness. Complement works by the same requirement. The modal step follows since every condition lies on a deciding filter and a proper regular open has a condition in its complement. This proves the truth assertion by induction, including higher quantifiers.

The assignments respect equivalence and are equivariant: transforming all parameters by $g$ transforms the value by $g$. For a quantifier this uses the permutation of admissible classes proved above; for necessity it uses the transported permutation at each future and invariance of the full open. Thus the old abstraction giving the assigned open as a function of the free argument tuple and string is good. It is supported by the maximum of the finitely many parameter bounds, or zero with no parameters: at every future a permutation fixing these columns fixes the parameter classes, and equivariance gives exactly the required conjugation identity for the abstraction. This proves new comprehension on all arrows, not just current extension comprehension.

Different good classes are separated at some old future by an admissible tuple and differing regular opens. A condition in their Boolean difference and a deciding filter through it separate the new evaluations. Hence whole-profile equality is exactly the specified equivalence. In particular identity with the everywhere-true proposition gives the required necessity. Full-tuple comprehension supplies curried sections; nested abstractions can be eliminated by binding their unique classes specified by necessary agreement on all remaining arguments. Existence follows from comprehension and uniqueness from separation. These sections and abstractions commute with transport by their whole-profile specification. This gives the action-model interpretation of C. Any additional fixed nonlogical signature can be interpreted coherently, using zero for individual constants and everywhere-empty profiles for relation constants.

## Arithmetic survives

Use the old arithmetic graphs with full or empty string values according to their old evaluations. They are admissible with bound zero. Induction still holds at every filter. If a numerical predicate contains zero and is successor closed there, some string $s$ of the filter belongs to the Boolean value of these two assertions together. The old admitted numerical predicate saying that $s$ belongs to the value at $n$ contains zero and is successor closed: Boolean implication and the universal meet give the latter implication at that very condition. Old induction gives every $n$. Thus the new predicate contains every individual at the filter.

The other Peano requirements and first-order arithmetic signs are unchanged. The local comparison theorem in **Arithmetic can change between recurrent worlds**, comparing a Peano presentation with Frege arithmetic, now applies at each new site. Its hypotheses are precisely an admitted Peano presentation with induction for all admitted predicates; it does not need identity from current coextension. Consequently $I_e\land\theta$ holds over positive and $I_e\land\neg\theta$ over negative. Both are accessible from positive.

## No whole-entity indexing of numerical subsets

Fix any type $\sigma$. We show that at no filter can an admitted relation $J(P,x)$, with $P$ a numerical predicate and $x$ of type $\sigma$, satisfy both

$$\forall P\ \exists x\ J(P,x),$$

$$\forall P,Q,x,y\quad J(P,x)\land J(Q,y)\ \longrightarrow\ \bigl(x=y\ \leftrightarrow\ \forall n\,(Pn\leftrightarrow Qn)\bigr).$$

Suppose otherwise. Take a condition $c$ in the Boolean value of their conjunction. Let $m$ support $J$. Choose a column $i\ge m$ untouched by $c$. The predicate $P_i(n)$ reading bit $(i,n)$ is admitted: the old abstraction uses the regular open requiring that bit to be one, and the support bound is $i+1$ at every future. By totality, strengthen $c$ to $d$ in the value of $J(P_i,x)$ for some admissible $x$.

Choose a bit $b=(i,l)$ beyond $d$ and a different guard bit beyond $d$ in a column at least $m$. Let $g_0$ flip $b$ precisely when the guard is zero, and $g_1$ flip it precisely when the guard is one. These are coded prefix permutations in $H_m$, both fixing the cone of $d$. Equivariance gives $J(g_jP_i,g_jx)$ throughout that cone for each $j$.

At a deciding filter extending $d$ with guard one, $g_0P_i$ and $P_i$ are currently coextensive. Hence $g_0x=x$. This is equality of whole classes, independent of the filter. Taking instead guard zero gives $g_1x=x$ in the same domain. Their product $g$ therefore fixes $x$. But it flips $b$ unconditionally, and equivariance gives $J(gP_i,x)$ throughout the cone of $d$. The two predicates disagree at $l$ there, contradicting the second displayed requirement.

## Excluding real number structures

A real number structure on any type would give just such a $J$ by local abstraction. Indeed its Peano numbers are locally isomorphic to the individual Peano presentation. Form the least relation containing the zero pair and closed under simultaneous successor by quantifying over admitted relations. Its projections cover both domains by induction. It unfolds into the zero pair and the simultaneous successors of its pairs, since that subrelation is itself closed and contains the zero pair. Induction on each domain, using injective successor and exclusion of zero from its range, proves functionality in both directions. This supplies the admitted isomorphism without any choice principle.

Let $J(P,x)$ say that $x$ is a real of the structure whose membership extension on its numbers corresponds under this isomorphism to $P$. The transferred subset is admitted by abstraction. The real structure's subset-existence clause gives totality and its extensionality clause gives precisely the displayed biconditional, with literal identity of the reals. This contradicts the preceding argument.

Thus every type lacks real number structures at every accessible world. Analytic Necessitism has false antecedent in each instance, and the universal alternatives of Necessity of Second-Order Analysis and Non-Contingency of CH hold vacuously. Together with identity reflection at positive and the arithmetic disagreement, this proves the simultaneous counterexample.
