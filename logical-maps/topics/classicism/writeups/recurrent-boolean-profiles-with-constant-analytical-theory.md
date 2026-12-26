# Recurrent Boolean profiles with alternating collapses

This combines the two recurrent tree constructions of GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. Use the forcing products and stationary copies from the analytical construction and the two base types and forward images from the rigid comprehension construction. This gives Possibly Witnessed Possibility, Pure B, Barcan, Necessity of Analysis, necessary Rigid Comprehension and necessary Countable Boolean Completeness together, with changes of CH at **every** carrier type. In fact the Boolean joins in this interpretation need no countability restriction. The construction uses complete embeddings of Boolean algebras, with a different typed interpretation from the fixed-domain Boolean-valued collapse.

Section 5 changes only the products to make the analytical theory alternate too. A separate choice of interpretation extends B to the entire signature in place of the simultaneous witness requirement.

## 1. Alternating forcings

Work in ZFC. Put $\lambda_0=\omega_1$ and $\lambda_{n+1}=(2^{\lambda_n})^+$. Let $C_n$ add $\lambda_n$ Cohen reals by finite partial functions, and let $H_n$ consist of countable partial functions from $\omega_1$ to $2^{\lambda_n}$, ordered by extension. All these posets are defined in the ground universe. Form the finite products

$$
P_{2n}=C_n\times\prod_{i<n}H_i,
\qquad P_{2n+1}=C_n\times\prod_{i\le n}H_i.
$$

Write $B_j=\mathrm{RO}(P_j)$. The coordinate inclusions, including the initial-coordinate inclusions for Cohen forcing, give complete embeddings $B_j\to B_{j+1}$: each larger product factors as the smaller one times the remaining coordinates. Use their composites throughout.

Every odd stage forces CH, and every positive even stage forces its negation. Indeed, first force with the product of the $H_i$ present. It is countably closed, by taking coordinatewise unions, and hence preserves $\omega_1$ and adds no countable sequences of ground elements. Its generic functions map $\omega_1$ onto the indicated ground cardinals. The Cohen factor is still the finite-function Cohen poset and is ccc, by the finite-set delta-system argument. Its nice names for reals use only countably many conditions. Consequently all those names are ground names, numbering at most $2^{\lambda_n}$ in the ground. At an odd stage this bound has been collapsed to $\omega_1$. At stage $2n$ with $n>0$ the closed product has size at most $2^{\lambda_{n-1}}<\lambda_n$, so preserves the cardinal $\lambda_n$, which is still greater than $\omega_1$. The Cohen factor adds that many distinct reals and preserves cardinals.

All stages force the same first-order analytical theory. To see this, the nice-name observation shows that in the product extension the reals are exactly those of the extension by the Cohen coordinate alone. Thus the ordinary two-sorted structure of numbers and reals is unchanged by adjoining the other coordinates to that Cohen extension.

For uncountable Cohen index sets $I\subseteq J$, the corresponding number-and-real structures in the nested generic extensions are elementary one in the other. Here are details of the witness argument. Finitely many real parameters from the smaller extension have names supported on a countable subset $S$ of $I$. Whenever a condition in the larger forcing gives an existential assertion with these parameters, strengthen to obtain a witness name of countable support. The restriction to $I$ of the original condition already forces the existential assertion. Indeed, if some extension of that restriction forced the contrary, flip the finitely many bits outside $I$ on which the two conditions conflict. This fixes the parameters and gives compatible conditions forcing opposite answers. Below any strengthening of this restriction in the smaller forcing, take a witness in the larger forcing and permute its countable support into $I$, fixing the parameter supports and that strengthening. This gives a dense supply of smaller conditions forcing, in the larger forcing, witnesses named in the smaller one. The witness criterion for elementarity follows, also for number witnesses. Finally Cohen forcing is homogeneous for parameter-free sentences, since finite conditions can be moved to compatible ones. This establishes the asserted common theory without a ground CH assumption.

## 2. The tree and the types

Choose an infinite cardinal $\kappa$ greater than the signature size and all $2^{\lambda_n}$. Use the tree of finite sequences of pairs in $\kappa\times\{0,1\}$, starting at level label zero; the label $j(v)$ of a node is the sum of its second coordinates. At $v$ use $B_v=B_{j(v)}$. For a descendant $w\succeq v$ write $i_{vw}$ for the indicated complete embedding, the identity at equal labels. A successor of unchanged label is called stationary. Its cone is a copy of the entire cone at its parent, with identical algebra labels and embeddings.

For a Boolean profile $p$ on a cone define

$$
(\Box p)_v=\bigvee\{b\in B_v:\ \forall w\succeq v\quad i_{vw}b\le p_w\}.
$$

The displayed join itself meets the condition, by completeness of the embeddings. Negation and the other Boolean operations are coordinatewise; possibility is dual. In particular a nonzero part $b$ at $v$ meets $\Diamond p$ just when some descendant has $i_{vw}b\wedge p_w\ne0$.

We give the full type recursion, writing $E^\tau_v$ for Boolean identity and $a|w$ for restriction. Use a separate copy of the Boolean profiles at $e$, with the same identity as at $t$. Treat the copy as tagged. If arrows ending in $e$ are included, use the same recursion below for them, tagging the final bit. For a type $\tau=\sigma_1\cdots\sigma_m t$, an element of $D_\tau(v)$ is a family, for all $w\succeq v$, of maps

$$
f_w:\prod_kD_{\sigma_k}(w)\longrightarrow B_w
$$

respecting the already defined Boolean identities of their arguments: the meet of the argument identities is below the Boolean equivalence of the two outputs. For $m=0$ these are simply Boolean profiles. Restriction discards coordinates outside the smaller cone. Define $E^\tau_v(f,g)$ as the greatest $b\in B_v$ such that, for every $w\succeq v$ and every local argument tuple $a$,

$$
i_{vw}b\le(f_w(a)\leftrightarrow g_w(a)).
$$

This recursion uses only smaller argument types. Identity is reflexive, symmetric and transitive by the Boolean inequalities, and pushes forward under restriction. Every restriction is onto: extend by zero at omitted coordinates. More generally, sections on pairwise incomparable subcones can be combined by the same prescription. These assertions include arbitrary arrow depths.

Application to $x$ fixes the first argument at every descendant to $x|w$. Its output respects the remaining argument identities. Application respects identity in both places, by the defining inequalities. Moreover

$$
E^{\sigma\tau}_v(f,g)=\bigwedge_{x\in D_\sigma(v)}E^\tau_v(fx,gx),
$$

because every local argument lifts to $v$. In particular equality at $t$ is necessary equivalence, not current equivalence.

Quantifiers take the local meet or join over the indicated domain. For abstraction, the profile at $w$ is obtained by evaluating the body there with the restricted environment and the supplied local argument, and then applying any remaining arguments. Structural induction gives restriction of term values and preservation of Boolean identities of parameters. For application this was just verified; for Boolean operations and quantifiers it follows respectively from Boolean congruence and taking the same indexed meets or joins. For the box, an identity bound at $v$ pushes to every descendant, so the two boxed outputs agree on that bound. For abstraction the induction hypothesis at each descendant gives exactly the required profile inequalities and the identity bound on the resulting section. This proves closure, including abstraction of functional result type, and gives beta and eta by evaluation. For arrows ending in the tagged sort the same calculation applies to the underlying profiles.

Thus the classical typed operations, substitution of identicals and functional extensionality hold. Identity also agrees with indiscernibility by admitted tests: one inequality is preservation of identity, and the reverse uses the test of identity to the given parameter. The box is the test of identity to truth, preserves finite meets and top, and is reflexive and transitive by the cone definition. These verifications give the classical intensional interpretation before designation; in particular none of the profile spaces presupposes that current coextension is identity.

## 3. Local fullness and joins

At $v$, consider the ordinary Boolean-valued carrier obtained from the ground set $D_\sigma(v)$ by quotienting by $E^\sigma_v$ in the $B_v$ extension. Every relation on any finite product of these carriers is represented locally. Indeed take a name for it and assign each ground tuple the Boolean value of membership of its equivalence classes. This respects the argument identities and is an admitted coordinate map; fill the other coordinates by zero. Conversely every admitted coordinate gives such a relation. Ground representatives exhaust the quotient, so the meet and join quantifiers give precisely the corresponding satisfaction calculation for structures and their relations. In particular the higher quantifiers used for induction, representation of sets, injections and bijections are full in this calculation. This does not identify an arbitrary external ground subset with a necessary extension.

At $v$ take labels at both $t$ and $e$ supported separately at $\kappa$ distinct stationary children, with value one there. For any two labels their equality has Boolean value zero at $v$. At any higher type use profiles constant in the arguments with these same bits. Nonempty argument domains give the same distinction there. They suffice for number and real labels at every stage, by the ground bound on nice names. Thus at every carrier type real number structures exist with Boolean value one. In the local full interpretation any real number structure at any type is isomorphic to the ordinary number-and-set structure, by second-order induction and the representation clauses. The common analytical theory proved in Section 1 therefore gives every instance of Necessity of Analysis, including the vacuous cases. Both CH verdicts on real number structures at each type occur with value one arbitrarily far above every node. Neither universal verdict is necessary anywhere.

There is a useful stronger completeness calculation. Given $X\in D_{\tau t}(v)$ for relational $\tau$, define a section $y$ by

$$
y_w(a)=\bigvee_{f\in D_\tau(v)}
       \bigl(i_{vw}(X_v(f))\wedge f_w(a)\bigr).
$$

It respects local argument identities. The native order $f\le_\tau z$ tests pointwise implication over the entire cone, by the box definition and surjectivity of restrictions. Consequently, for each $b\in B_v$, the bound $b\le\|y\le_\tau z\|_v$ is equivalent to

$$
\forall f\in D_\tau(v)\qquad
 b\wedge X_v(f)\le\|f\le_\tau z\|_v.
$$

This is precisely the required LUB equivalence, at every Boolean part, for every $z$. No countability restriction entered. Replacing $X_v(f)$ and $f_w(a)$ in the summands by the factors of the implication $i_{vw}(X_v(f))\to f_w(a)$ and taking the meet over $f$ gives the dual GLB equivalence by the same calculation. Thus necessary Boolean Completeness holds, including the countable forms for all counting sorts. Likewise if $b$ is below every $\|\Box Xx\|_v$, then at every descendant $i_{vw}b$ is below $X_w(d)$ for every local $d$, since $d$ lifts. This proves all the stated Barcan instances.

### Rigid representatives at every node

For $X$ at $v$ define a relation on that cone, writing $E$ for the meet of tuple identities,
$$
Y_w(a)=\bigvee_{x\text{ at }v}
 i_{vw}(X_v(x))\wedge E_w(x|w,a).
$$
Each entry respects identities by transitivity and the present entry equals $X_v$ by reflexivity and respect for equality. For any $v\preceq u\preceq w$ the same formula starts anew at $u$:
$$
Y_w(a)=\bigvee_{z\text{ at }u}
 i_{uw}(Y_u(z))\wedge E_w(z|w,a).
$$
Indeed transported identities persist, giving one inclusion by transitivity. Taking $z=x|u$ for each original $x$ gives the reverse.

In particular the members persist. For weak inextensibility take a test $Z$ at $u$ and any Boolean part $b$ there below $\forall z\,(Yz\to\Box Zz)$. At each $w$ above it,
$$
 i_{uw}(b\wedge Y_u(z))\le Z_w(z|w).
$$
Intersect with $E_w(z|w,a)$ and join over $z$. By the formula and respect for identity, $i_{uw}(b)\wedge Y_w(a)\le Z_w(a)$, exactly the required necessary inclusion. Both checks work on every subcone, also with empty tuples. This proves rigidity of $Y$ and the comprehension instance at each node, hence its necessity.

## 4. Designation and witnesses

First ignore nonlogical constants. Truth of pure formulas with parameters is preserved by the canonical isomorphisms of equally labelled cones, by the type recursion. For any finite list $L$ of closed pure sentences one can find a node and a nonzero Boolean condition there validating every $P\to\Box\Diamond P$ in the list. Start in any cone with condition one. For the next $P$, if a nonzero part of the current condition lies below $\Box\Diamond P$, retain it. Otherwise pass to a descendant and a nonzero refinement of the transported condition below $\Box\neg P$, using the possibility criterion. Either decision persists under further passage and refinement, and either suffices for the implication by reflexivity. Iterate finitely.

Use separate stationary children of the root for the different finite lists, obtaining pairwise incomparable nodes $v_L$ and conditions $b_L$ as above. At each $v_L$ independently arrange the following interpretation of the constants.

For every pure formula $P(\bar x)$, matching distinct constant tuple $\bar c$, and descendant $w$ of $v_L$, reserve a different stationary child of $v_L$. There are enough, since the whole tree has size $\kappa$. Choose a tuple at $w$ realizing the Boolean value of $\exists\bar x\,P$ there. For clarity, such tuples exist by mixing: refine the join of witness values to a disjoint antichain subordinate to those values, complete the partition by its complement, and at each descendant mix the chosen profiles using the images of the partition pieces. The resulting sections agree in Boolean identity with the chosen ones on their respective pieces. Preservation of identity gives the claimed witness value. This includes the tagged copy at $e$.

Copy the cone at $v_L$ to the reserved child. At the image of $w$ prescribe the copied witness tuple as the restrictions of $\bar c$; extend to the reserved cone by zero where necessary. Distinctness of the constant symbols makes these prescriptions compatible within a tuple. Different demands use disjoint cones, as do different lists. Combine all prescriptions into root sections, filling unused coordinates arbitrarily.

At $v_L$ every Possibly Witnessed Possibility instance now has value one. Indeed any Boolean part meeting the possible existential has a descendant $w$ witnessing that meeting. The corresponding copied descendant has the same embedding from $v_L$ and the same witness value, now at the prescribed constants. Hence the part meets the possibility of the constant instance. This proves the Boolean implication, not merely its nonzero satisfiability.

Finally extend the filter of tails $\{L:L\supseteq L_0\}$ on finite lists to an ultrafilter $U$, and for each $L$ take an ultrafilter $U_L$ on $B_{v_L}$ containing $b_L$. Designate a root truth profile $p$ exactly when

$$
\{L:p_{v_L}\in U_L\}\in U.
$$

This is a Boolean ultrafilter. Existential designation also admits witnesses if required: mix at each selected node and combine the resulting sections on the incomparable cones. The finite-list decisions give every Pure B instance at designation. The simultaneous prescriptions give Possibly Witnessed Possibility there, hence Witnessed Possibility by reflexivity. All the previously proved everywhere-valid assertions survive designation, whereas both boxed CH verdicts at each type have value zero at every selected node. This establishes the simultaneous claims.

## 5. Collapsing the indices to a countable set

Keep the tree, the type domains defined from its Boolean labels and the designation method. Work in $L$. Choose regular cardinals starting at $\lambda_0=\omega_2$ with $\lambda_{n+1}>(2^{\lambda_n})^+$. Let $C_n$ add $\lambda_n$ Cohen reals and $D_n$ consist of finite partial functions from $\omega$ to $\lambda_n$, ordered by extension. Now take

$$
 P_{2n}=C_n\times\prod_{i<n}(C_i\times D_i),
 \qquad P_{2n+1}=P_{2n}\times D_n.
$$

The complete embeddings are again product inclusions. The same bound on the branching cardinal works, since nice names for reals at either stage can be coded by subsets of a ground set of size $\lambda_n$. We compare CH and the assertion that **some real $x$ has every real in $L[x]$**. This is first-order analytical by the [constructibility test](ground-with-terminal-cohen-extensions.html#analysis-and-the-return-edges) with $x$ as an additional predicate in the definability clauses. The same collapse of countable codes works with the predicate, and in $L[x]$ each of its reals occurs in a countable level by the same elementary substructure argument.

At an odd stage the collapse makes $\lambda_n$ countable, while its ground successor is preserved since the whole product has size $\lambda_n$. This successor becomes $\omega_1$. The name bound is $2^{\lambda_n}=\lambda_n^+$ in $L$, so CH holds. One real $x$ codes all the generic data. Use a copy of the well-order $\lambda_n$ on $\omega$, mark the earlier index segments, and record all the Cohen bits and all the collapse functions on these copies. Decoding in $L[x]$ recovers the actual ordinals by well-founded collapse and thus the whole finite generic over $L$. Every real belongs to $L[x]$.

At an even stage force last with $C_n$. The previous product has size and successor size below $\lambda_n$, so $\lambda_n$ is still a cardinal above $\omega_1$. The Cohen step preserves cardinals and gives failure of CH. Any real $x$ has a name over the preceding extension using countably many new Cohen coordinates. A remaining coordinate is generic over that subextension, hence outside $L[x]$, which is contained in the subextension since forcing preserves ordinals.

By Section 3 both verdicts on each sentence occur above every node, at every carrier type. In particular every corresponding universal box is zero everywhere. The joins, rigid images, Barcan argument and witness assignments in Sections 2–4 are unchanged. Alternatively assign every constant the zero profile, tagged at $e$. Restriction and stationary copying preserve these names. Use Section 4 with lists of **closed signature sentences**, leaving these profiles fixed instead of making witness prescriptions. This gives Signature B at designation together with the same two disagreements.

The additional argument is due to GPT-6.3 Astra (OpenAI) in New R-to-T, prompted by Daniel Kodsi, 25 December 2026.
