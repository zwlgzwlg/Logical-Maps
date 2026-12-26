# A witnessed strongly atomic cover with rigid represented powers

Six counterimplications to Necessary Inextensible Comprehension hold in a single model. We combine the exact observations of the public sequence-cover-reduced-retraction construction with a branching tree and a sufficiently complete ideal of small sets. The rigid structures used for analysis will have indexed entrance values, rather than a single fixed value at the entrance kind.

## Domains and transports

Put $\mathfrak c=2^{\aleph_0}$, $\kappa=(2^{\mathfrak c})^+$ and $I=\kappa$. Call a subset of $I$ generic if its complement has size less than $\kappa$. Write $=^*$ for generic equality. By regularity of $\kappa$, intersections of fewer than $\kappa$ generic sets are generic.

Use three base calculations $r,s,z$. Let $T=B^{<\omega}$, where $B$ is infinite and large enough to index all pure-formula and matching constant-tuple instances in the signature. Take individual domains $I,I,I^T$ respectively.

Inductively, at $\tau=\sigma_1\ldots\sigma_k t$, put $A_d=\prod_l D^d_{\sigma_l}$, using a singleton for the empty product. Suppressing the type index on the domains, set

$$D^r=\mathcal P(A_r)\times(\mathcal P(A_s)^I/{=^*}),\qquad D^s=\mathcal P(A_s)\times D^r,$$

$$D^z=\left(\mathcal P(A_z)\times\mathcal P(A_r)\times\mathcal P(A_s)^I\right)^T.$$

The current extension is the first coordinate at $r,s$, and the first coordinate of the empty-word entry at $z$. Thus every current subset is admitted at each base calculation.

Return from $s$ by $j(V,x)=x$. For $x=(E,[V_i])$ at $r$, select a representative of its forecast class, constant for constant classes, and put $h_i x=(V_i,x)$ using that representative. These virtual entrances satisfy $jh_i=1$. Both maps are the identity on individuals.

At $z$ take subtree restrictions $L_b$ along $u\mapsto bu$ on profiles of every type. For a relation $F$ with empty-word entry $(Q,E,(V_i))$, set

$$dF=(E,[V_i]),\qquad a_iF=(V_i,dF).$$

On individuals these exits read the empty-word entry. Thus $ja_i=d$. The same exits are available after any subtree restriction.

## Terms and genuine arrows

First calculate pure terms with parameters. Current application slices the current table, abstraction takes the whole current table of its body, truth functions use current truth, identity compares entire entities, and quantifiers range over the indicated domains.

For a compound relational term at $r$, take its current extension and the class of its current $s$-extensions on the $h_i$-images of the parameters. At $s$ take its current extension and the whole $r$-denotation on returned parameters. This is inductive: the current rules at both kinds use only proper subterms. Variables already have the prescribed coordinates.

Each term commutes with $j$ exactly and with $h_i$ generically for each assignment. For the latter comparison, the selected representative of the resulting forecast agrees generically with the computed sequence of whole extensions, and the return coordinate agrees exactly by $jh_i=1$.

At word $u$ of a $z$-denotation, use the current rule on the subtree parameters there, the current $r$-rule on their $d$-images, and the current $s$-rules on their $a_i$-images. This commutes with subtree restriction. On any finite parameter list, $a_i=h_i d$ generically, so the forecast class is exactly that of the computed $r$-denotation. This proves commutation with $d$ and, using the return coordinate, with every $a_i$, including exceptional indices.

Realize the virtual entrances by all ultrafilters $U$ extending the generic filter, with arrows $x\mapsto[h_i x]_U$ from $r$ to the corresponding ultrapower of $s$. Return by the ultrapower of $j$. More generally, from an ultraproduct of copies of $r$ indexed by $J$ modulo $W$, choose such an entrance ultrafilter $U_v$ at every $v\in J$. The next target is the ultraproduct of copies of $s$ modulo the sum ultrafilter on $J\times I$, testing $U_v$-largeness for $W$-almost every $v$. The maps use $h_i$ coordinatewise. Returns again use $j$ coordinatewise. Include all finite iterations, identities and composites. The term comparisons pass to these arrows by Łoś, using the many-sorted tables with the term operations included.

These arrows separate unequal relational entities. At $r$, unequal forecast classes differ on a set of size $\kappa$, which belongs to some ultrafilter extending the generic filter. At $s$ use the current extension or the return. In the iterates choose separating ultrafilters coordinatewise wherever forecasts differ, and choose distinguishing tuples in the resulting ultraproduct. At $z$ observe the tree entries by subtree restriction and the exits. Consequently identity is agreement of extensions throughout the future, not merely current coextension. In particular box is equality with top, so the term calculations and transfer apply to modal formulas as well.

Substitution follows by induction from the transport comparisons. At a binder the generic agreement needed concerns only the finitely many free parameters: the compared body tables already include all newly bound arguments. Beta follows by slicing, eta by reassembling sections at every observation, and current singleton tests distinguish unequal arguments. These give the typed action-model clauses for C. Unfolding into histories allows names to be interpreted by transport without imposing a common interpretation at different histories ending at the same base kind.

## Exact atomicity and well-ordering

At $r$ the Boolean order is current inclusion and generic forecast inclusion, by the separating-ultrafilter calculation. At $s$ it is the product order. At $z$ it is coordinatewise inclusion throughout the tree product: necessity tests every displayed extension, and these inclusions suffice by the two old order calculations.

Thus the root algebra at every relational type is a full powerset, giving Boolean Completeness even for externally specified families. Its singleton observations are strong atoms:

* A subtree restriction kills a singleton or keeps it a singleton. A current $z$-singleton dies at the exits.
* A sequence singleton at $i$ has bottom $d$-image and survives only at $a_i$, as a current $s$-singleton with bottom return. It dies on return.
* An $r$-current singleton gives $x=(\{v\},[\varnothing])$ at $d$ and $(\varnothing,x)$ at every $a_i$. These two forms alternate under entrances and returns, with the corresponding diagonal tuples in ultrapowers.

Each surviving form is an atom in its local order, also in the iterates by transfer. Every nonzero root entity contains such a singleton, necessarily bottom or an atom. This proves Strong Atomicity and hence Self-Atomicity at every relational type.

For Modal Well-Ordering choose a well-order on each base domain at the type in question. Use their graphs at the corresponding coordinates everywhere, constant across the $s$-sequence. The internal well-order assertions hold at the base kinds and transfer to all iterates, where they concern admitted tests.

## Scheduling names

A possible pure existential sentence holds at one of the three base calculations: subtree points have the same pure calculation as $z$, and the iterates satisfy the pure sentences of their base kinds. Both $d$ and each $a_i$ are onto at every type. For $d$ choose a representative of the desired class; for $a_i$ change that representative at the indicated index to prescribe its current extension. Individual surjectivity is immediate.

Reserve a distinct first-level subtree for each pure formula and distinct matching constant tuple whose existential closure is possible. Choose witnesses at the appropriate base calculation. In the reserved subtree prescribe the named profiles to be those witnesses for $z$, or lifts through $d$ or $a_0$ for the other calculations. The prescriptions are compatible because the subtrees are disjoint and the constants within each instance are distinct. Fill unused entries arbitrarily and transport this one interpretation along histories.

This proves Possibly Witnessed Possibility and therefore Witnessed Possibility. It also supplies independence: a root identity between terms in names persists, so replacing the distinct names by variables cannot give a possible counterinstance.

## Indexed families and rigid tables

An indexed family of a type consists of

$$(x_z,x_r,(x_{s,i})_{i\in I})$$

with $x_z$ invariant under subtree restrictions, $dx_z=x_r$, $a_ix_z=x_{s,i}$ and $jx_{s,i}=x_r$. In particular $h_i x_r=x_{s,i}$ generically, not necessarily everywhere. Call families pointwise distinct when their $z$-values, their $r$-values and their values at each fixed $s$-index are distinct.

There are $\kappa$ pairwise pointwise distinct individual families, using constant profiles. At $t$, partition $I$ into $\kappa$ disjoint sets $C_\alpha$ of size $\kappa$. For each $\alpha$ use the constant tree entry

$$(0,0,(\mathbf 1_{C_\alpha}(i))_{i\in I}),$$

identifying scalar extensions with bits. Take its indicated exit values for the rest of the family. The forecast classes are distinct, so the $r$-values differ, and the return coordinates distinguish the $s$-values even at indices where the current bits coincide.

For any set $H$ of fewer than $\kappa$ tuples of argument families, let $H_z,H_r,H_{s,i}$ be their respective local tuple sets. Form the table family with constant tree entry

$$(H_z,H_r,(H_{s,i})_{i\in I}),$$

$r$-value $(H_r,[H_{s,i}])$ and $s$-values $(H_{s,i},(H_r,[H_{s,i}]))$. This is an indexed family. At every positive-arity relational type, singleton tables on pointwise distinct argument tuples give $\kappa$ pointwise distinct families by type induction. The separate nullary construction supplies the induction base at $t$.

We prove that every such small table is rigid. At $r$, each listed tuple has its $h_i$-image in $H_{s,i}$ generically. At $s$ every listed tuple returns into $H_r$, and at $z$ the displayed tuple sets contain the appropriate images under every exit and restriction. These inclusions persist under iterations by transfer of the entrance and return comparisons, giving persistence.

For weak inextensibility at $r$, suppose a tester $(E,[V_i])$ necessarily accepts every tuple of $H_r$. Then $H_r\subseteq E$. For each listed tuple its $h_i$-image belongs to $V_i$ generically, since otherwise a separating entrance ultrafilter witnesses failure. The same image agrees generically with the listed $s$-tuple. Intersecting these generic sets for fewer than $\kappa$ listed tuples gives $H_{s,i}\subseteq V_i$ generically. This is precisely the remaining order comparison.

At each $s$-index a necessarily accepting tester contains the current table, and its return necessarily accepts every member of $H_r$, since $j[H_{s,i}]=H_r$. Apply the preceding comparison to the return. At $z$ necessary acceptance directly gives inclusion at every displayed observation.

These local assertions hold at $r$ and at every indexed $s$-value. At an entrance, the table parameter is represented by its indexed $s$-values generically; at return it is the corresponding $r$-value. Thus Łoś transfers the local assertions with these varying parameters through every iteration. This proves rigidity, including the required necessity of weak inextensibility.

## Represented analysis

At each required carrier type choose pointwise distinct families for a standard real structure, using its standard numbers and reals. Form the field and structure relations by the small-table construction. These tables have size at most $\mathfrak c$. They are rigid, and at $z,r$ and each indexed $s$-calculation their current extensions give the intended structure. Full current extensions there verify the real-structure assertion.

For each finite arity $k$, form a table family for each relation on the designated numbers and reals. Then form the unary table of all those relation families. The latter has at most $2^{\mathfrak c}<\kappa$ entries, so both levels are rigid. Pointwise distinctness ensures that at each base calculation, including each fixed entrance index, every current relation has its restriction to the designated domain represented by an instance of this power.

The real-structure and quantified representation assertions transfer with the structure and power parameters: for any fixed finite tuple of these parameters the selected entrance representatives agree simultaneously with their indexed values generically. At the indexed calculations the assertions already quantify over the whole local domains, so no intersection over arbitrary test relations is required. Returns restore the $r$-parameters. Transfer through the iterations therefore gives necessity of the assertions. This proves Second-Order Analytic Necessitism for every carrier type, including $t$, and every finite list of arities, without needing its antecedent.

## Failure of Inextensible Comprehension

At $r$ suppose an inextensible individual predicate $F=(I,[V_i])$ is currently universal. Its image must be weakly inextensible at every entrance ultrapower. Consequently $(V_i,F)$ is weakly inextensible at $s$ generically, using the selected representative: otherwise an entrance ultrafilter concentrates on the exceptions.

For each such $i$ test it at $s$ by the predicate with full current extension and return $(V_i,[I])$, where the forecast is constantly full. Every individual in $V_i$ necessarily passes, since the individual maps at the two base kinds are identities and the subsequent diagonal transports preserve these memberships. Weak inextensibility implies $I\subseteq V_i$ by comparison of the return's current coordinate. Thus the forecast of $F$ is generically full.

At $r$ now use the tester

$$(I,[I\setminus\{i\}]_{i\in I}).$$

Every fixed individual necessarily passes: its exceptional index is a singleton, and returns restore the corresponding diagonal memberships. But $F$ is not below this tester, contradicting weak inextensibility at $r$.

The exit $d$ reaches this failure from the root. Hence Necessary Inextensible Comprehension fails alongside all the simultaneous root principles established above.
