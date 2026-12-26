# Possibility+ with restricted rigidity and comprehension

Fix any set-sized signature $\Sigma$. We give two models of Possibility+ for $\Sigma$. In the first, weak rigidity implies rigidity but both power principles fail. In the second there is a true strong atom, yet the universal property of propositions has no inextensible coextension.

Use the [signature coalesced root](coalesced-definable-root-signature.html) as the designated point of an old action model $K$. Use its individual domain and its individual names at the new root in both constructions. It suffices to give the new root a path to the old point, or to its elementary image, carrying individuals and signature names to their old values or their images. Indeed, the distinctness conditions of any eligible instance still hold there. The possibility of the required formula at the old point, with its individual parameters, is then available from the new root. This includes sentences.

Write $A_W$ for the product of the argument domains at the indicated site $W$ for the relation type $\tau=\bar\sigma t$ under consideration. The empty tuple is allowed. We use a free ultrafilter on the positive integers. Ultrapowers include all typed term operations, the truth predicate and the indicated transports. For an old action model one can take the ultrapower of the whole structure with its objects, arrows and typed fibres. The interpretation and transport laws for each fixed term, and the existence of a distinguishing continuation and tuple for unequal relations, transfer by Łoś's theorem. In particular, a term evaluated on diagonal parameters has the whole diagonal value even when quantified arguments range over new entities.

## A finite image on one branch and a new subset on another

Put an ordinary entrance $A$ before $K$, with the old individuals and identity individual map. At each relation type use $\mathcal P(A_A)\times K_\tau$ with projection to $K$. Here and below $K_\tau$ denotes the domain at the old point. The two parts of an abstract are its current extension and the old abstract on projected parameters. Give names their prescribed projections. Take the simultaneous ultrapower of this entrance and the old model. Write $g:S\to J$ for the resulting entrance and $\Delta:K\to J$ for the diagonal. Thus at $S$ there is an **internal** current extension and an independent whole $J$ value. We use the [diagonal ultrapower argument](three-object-diagonal-ultrapower.html) with a further branch.

For this branch use the [Boolean terminals](boolean-completeness-and-tame-rigidity-imply-inextensible-comprehension.html). Recall the construction. Let $B$ be the regular open algebra of Cantor space. In the Boolean hierarchy $D$ take individuals to be $B$-partitions of unity indexed by the naturals, with equality value $\delta(a,c)=\bigvee_n(a_n\land c_n)$. At a relation type take all predicates with values in $B$ respecting Boolean equality of their arguments. Tuple equality is coordinatewise conjunction, and equality of predicates is the meet of the equivalences of all corresponding values. Use one terminal for every ultrafilter of $B$, quotienting by equality in that ultrafilter. Each terminal sees only itself. Mixing along a partition is possible at every type by mixing individual coordinates or predicate values. Hence the join of the values of any Boolean predicate is attained, by mixing witnesses on a disjoint refinement of the covering values. Quantification therefore descends to each quotient, as do the term operations. All ultrafilters together detect Boolean inequalities.

At the new root $R$ send individuals diagonally to $S$ and all to a single fixed individual of $D$. At a relation type use the independent coordinates
$$
 \mathcal P(A_R)\ \times\ \{s\in S_\tau:g(s)\in\Delta[K_\tau]\}\ \times\ D_\tau .
$$
Write $h,\pi$ for the projections to $S,D$, followed in the Boolean case by quotienting for each terminal arrow. For relational names use any current row, the diagonal entrance name at $S$ and top in $D$. Take the arrows to $S$ and the terminals and all their continuations.

For an abstract take its current extension and evaluate on the transported parameters at $S$ and in the Boolean hierarchy. Its $g$-image is diagonal by the term calculation above. The Boolean part uses all arguments in the terminal domains whether or not they come from the root. Application takes the corresponding sections, so these operations commute with transport and give substitution and the conversion laws. Different root entities are separated by arbitrary current predicates. Different relation coordinates are detected by a tuple here, by some observation at or after $S$, or by a Boolean quotient. Thus agreement on all reachable tuples gives identity. These are the action-model checks for C. Entailment is componentwise, using necessary inclusion at $S$ and pointwise Boolean order on $D$. The path through $S$ to $J$ gives signature Possibility+.

Let $F$ be weakly rigid at $R$, with current tuple set $E$. The current row $Y$ of $hF$ equals $h[E]$. Persistence gives one inclusion. For a missed tuple at $S$ use the tester full except for omitting just that tuple in the $S$ row, with top $J$ value. This is allowed since an internal singleton exists. It necessarily accepts every member of $E$, so weak inextensibility gives the reverse inclusion.

The internal set $g[Y]$ consists entirely of diagonal tuples and is externally finite. Otherwise choose distinct $b_1,b_2,\ldots$ with $\Delta b_k\in g[Y]$. In factor $i$ take the $b_k$ of largest index $k\le i$ present in the factor set, with any default if none is present. These indices tend to infinity modulo the ultrafilter. The resulting tuple belongs to $g[Y]$ and is not diagonal.

The whole $J$ value of $hF$ equals the finite disjunction of tuple identities for $g[Y]$. Persistence gives the lower bound. For the upper bound put that diagonal disjunction at $J$ with all earlier rows and the Boolean component full. This tester necessarily accepts every member of $E$. At $S$, any tester necessarily accepting all of $Y$ thus contains $hF$ both currently and throughout $J$. The finite disjunction stays rigid on every continuation, since it is always the disjunction of identities for the transported finite list. Hence $hF$ is rigid. Every Boolean terminal value is rigid there. This proves Tame Rigidity at $R$.

Persistence and the tester with top first two coordinates and Boolean value $j(E)$ give
$$
 \pi F=j(E),\qquad j(E)(z)=\bigvee_{x\in E}\delta(z,\pi x).
$$
This requires no surjectivity on individuals.

For each $n$ let $s_n\in D_{et}$ be the singleton of the constant individual naming $n$. Take root predicates $x_n$ on individuals with empty current extension, bottom $S$ value and Boolean value $s_n$. Put $E=\{x_n:n\in\mathbb N\}$. Take $F$ of type $(et)t$ with current set $E$, $S$ value the identity test for the bottom predicate, and Boolean value $j(E)$. This is weakly rigid. Each member persists. Any tester necessarily accepting the members contains $E$, necessarily accepts bottom at $S$ and contains $j(E)$ on the Boolean side. By Tame Rigidity $F$ is rigid.

Let $b_n$ be the clopen event that bit $n$ is one. Set
$$
 \gamma(z)=\bigvee_n (b_n\land\delta(z,s_n)).
$$
This lies below $j(E)$. But $\delta(\gamma,j(E'))=0$ for every $E'\subseteq E$. At each $s_n$ agreement would require the prescribed sign of $b_n$, and no nonempty open set fixes a whole real. Take a root tester full here and at $S$ with Boolean coordinate
$$
 u\longmapsto\bigvee_{E'\subseteq E}\delta(u,j(E')) .
$$
It necessarily accepts every current member of either power of $F$, by the Boolean calculation for weakly rigid relations. At every terminal the image of $\gamma$ belongs to both powers and fails this tester. Thus both power properties fail weak inextensibility.

## A return that detects infinite extensions

Here the branch to $K$ is direct. The other branch is a version of the [principal entrance with a generic return](principal-entrances-with-generic-returns.html) using a single fixed ultrafilter $U$. The two initial sites $R,S$ have the same individuals as $K$. For each relation type first form the root domain, then the site domain
$$
 R_\tau=\mathcal P(A_R)\times\mathcal P(A_S)\times K_\tau,
 \qquad S_\tau=\mathcal P(A_S)\times (R_\tau^{\mathbb N}/U).
$$
The tuple sets only use lower types. In addition to projection to $K$, take the arrows
$$
 h:R\longrightarrow S,\qquad (P,Q,a)\longmapsto(Q,[\operatorname{const}(P,Q,a)]),
$$
$$
 k:S\longrightarrow R^U,\qquad (V,[v_i])\longmapsto[v_i].
$$
On individuals $h$ and the projection to $K$ are identities and $k$ is diagonal. Continue by taking the successive ultrapowers of the same arrows and old branches, with all finite composites. In particular $kh$ is the diagonal at the root. Interpret relational names with their required $K$ value and arbitrary first two rows, then transport. This gives the direct path needed for Possibility+.

Here are details of the term interpretation. At $R$ form an abstract from its actual extension, the actual extension of its body at $S$ on the $h$-images of the parameters, and the $K$ abstract on their projections. At $S$ take its actual extension and as return tag the class of the sequence of whole $R$ abstracts on representatives of the parameter tags, using constant sequences for individuals. The $R$ operation just used has already been defined from the body at the two sites. There is no recursion on future visits. Application takes sections with the same transports. Representative changes agree on a large set for the finite parameter list, and $h$ commutes with term operations because its tags are constant. Evaluation after $k$ is the ultrapower calculation on these representatives. These clauses transfer to each subsequent pair of sites.

In particular a discrepancy in a root relation is seen currently, at $S$, or in the old branch. A discrepancy in a site return tag is seen at the next ultrapower root or on one of those continuations there, by transfer. Current predicates separate entities and these computations give abstraction on all fresh tuples, substitution and conversion, verifying the C clauses. Necessity at $R$ checks current truth, truth at $S$ and necessity at $K$. These conditions repeat after every completed return by elementarity. At $S$ it checks current truth and $U$-almost everywhere necessity of the $R$ tags. The corresponding inclusion tests apply to relations.

The scalar true just in the first root coordinate is a true strong atom. At $R$ it decides every scalar by the current bit. At $S$ its current bit is zero and its tag is constant at that root atom. For each scalar sequence the ultrafilter selects one of the two decisions beneath the root atom, so its $S$ image still decides every scalar. The old projection is zero and the decisions repeat after every completed return. This proves Strong Actuality.

Let $F$ be inextensible at $R$, with current extension $E$. The second row is contained in $h[E]$ by weak inextensibility against the tester with second row $h[E]$ and top elsewhere. It accepts each member of $E$ necessarily by the completed return calculation. If $E$ is infinite, take distinct tuples $x_i$ in it. At $S$ use the tester with full actual extension and return tag represented at $i$ by the root test omitting $x_i$ in its **first row only**, with full second row and top old projection. Each current member of $hF$ is $h(x)$ for some fixed $x\in E$. Its return is constant at $x$, so it passes this tester necessarily, since at most one index is exceptional. But the returned $F$ contains $[x_i]$ at the next root and the tester omits it. This contradicts weak inextensibility at $S$. Every inextensible root relation thus has finite extension.

There are infinitely many scalars at $K$. The mutually incompatible sentences specifying exactly $n$ individuals, for positive $n$, are each possible there by signature Possibility+. The root therefore also has infinitely many scalars, and their universal property has no inextensible coextension. This refutes Inextensible Comprehension.
