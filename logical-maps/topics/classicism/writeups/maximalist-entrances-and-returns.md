# Boolean terminals and returns to a Possibility+ model

A rigid relation can acquire a subset at every Boolean terminal that no
rigid subrelation at the root represents. The same test detects this failure
of Rigid Power in two models.

* With just the Boolean terminals we get necessary Boolean Completeness and
  necessary Weakly Rigid Weak Rigidity. Thus even these assumptions, sufficient
  for [Inextensible Comprehension](boolean-completeness-and-tame-rigidity-imply-inextensible-comprehension.html),
  leave room for the failure.
* With a diagonal return on a separate branch we get Tame Rigidity and
  Possibility+ for the signature. Both power principles still fail.

The final section uses a different return, without Boolean terminals, to
combine Possibility+ and Strong Actuality with failure of Inextensible
Comprehension.

The Boolean construction is due to GPT-6.3 Astra (OpenAI), prompted by Daniel
Kodsi, 24 December 2026. The two Possibility+ constructions are due to
GPT-6.3 Astra (OpenAI) in New R-to-T, prompted by Daniel Kodsi, 26 December 2026.

## Boolean terminals

Let $B$ be the complete Boolean algebra of regular open subsets of Cantor
space. Write $b_n$ for the clopen event that bit $n$ is one. For any
$S\subseteq\mathbb N$,
$$
 \bigwedge_{n\in S} b_n\ \land\ \bigwedge_{n\notin S}\neg b_n=0
$$
since no nonempty open set fixes every bit.

Use a hierarchy $D$ with Boolean equality $\delta$. Individuals are
$B$-partitions of unity indexed by $\mathbb N$, with
$\delta(a,c)=\bigvee_n(a_n\land c_n)$. Tuple equality is the conjunction
of the coordinate equalities. At each relation type $\bar\sigma t$ use
all maps $u$ from the product of the argument domains to $B$ respecting
equality, with
$$
 \delta(a,c)\le (u(a)\leftrightarrow u(c)),\qquad
 \delta(u,v)=\bigwedge_a(u(a)\leftrightarrow v(a)).
$$
In particular $D_t=B$, and equality value one means literal equality.

Every type admits mixing. Given objects $a_i$ and a Boolean partition
$(d_i)$, take $a$ with $d_i\le\delta(a,a_i)$ by mixing each individual
coordinate or each predicate value, taking the join of its intersections
with $d_i$. This preserves the partition and equality conditions.
Consequently any Boolean predicate attains the join of its values.
Refine the values into a disjoint partition of their join, mix the
corresponding witnesses and use any default on the complement.

For every ultrafilter $U$ of $B$ take one terminal site with domains
$D_\sigma$ modulo $\delta\in U$. Application descends by equality-respect.
The attained join gives the existential clause, and negation gives the
universal clause. Thus predicates in the quotient are identical exactly
when coextensive. Each terminal sees only itself, so every relation there
is rigid. All ultrafilters together detect the Boolean order.

### A shared test for both powers

At either root write $\pi x$ for the Boolean component of $x$.
Transport to the terminal for $U$ sends $x$ to $[\pi x]_U$. At each
relation type we can give a tester an arbitrary Boolean component and
full rows elsewhere.

For any weakly rigid root relation $X$ of current extension $E$,
$$
 \pi X=j(E),\qquad j(E)(z)=\bigvee_{x\in E}\delta(z,\pi x).
$$
Indeed, weak persistence gives the lower bound since every $\pi x$ for
$x\in E$ must be accepted at every terminal. The tester with Boolean
component $j(E)$ and full rows elsewhere gives the upper bound by weak
inextensibility. This uses no surjectivity of $\pi$.

Let $F$ be rigid with current extension $E=\{x_n:n\in\mathbb N\}$, where
$s_n=\pi x_n$ have $\delta(s_n,s_m)=0$ for $n\ne m$. The Boolean predicate
$$
 \gamma(z)=\bigvee_n(b_n\land\delta(z,s_n))
$$
lies below $j(E)$, but $\delta(\gamma,j(E'))=0$ for every $E'\subseteq E$.
Evaluation at each $s_n$ bounds that equality by $b_n$ if $x_n\in E'$
and by $\neg b_n$ otherwise. These bounds have meet zero.

Use the root tester with full rows elsewhere and Boolean component
$$
 u\longmapsto\bigvee_{E'\subseteq E}\delta(u,j(E')).
$$
Every current member of either power of $F$ is weakly rigid with
extension contained in $E$, so the tester necessarily accepts it.
Yet at every terminal the class of $\gamma$ belongs to both powers
and fails the tester. Each power therefore fails weak inextensibility.

## The root with Boolean terminals alone

Use $D_e$ as individuals, with $\pi$ the identity. At each relation
type $\tau$ use pairs $(E,u)$ of an arbitrary current extension and
$u\in D_\tau$, with $\pi(E,u)=u$. For propositions $E$ is one bit.
Interpret names at the root and transport them.

Application takes sections in both coordinates. Abstraction uses its
current extension and the Boolean interpretation of its body on the
projected parameters. Induction on terms gives equality-respect in
the latter coordinate, since Boolean operations and quantification
preserve it and terminal necessity is identity. The mixing argument
gives the quantifier clause in every quotient. Thus abstraction commutes
with transport, and evaluation gives substitution and conversion.
Current predicates separate root objects. Necessary coextension gives
equality of both coordinates by the joint detection of Boolean order
at terminals. These are the action-model checks for C.

Entailment is componentwise, with pointwise Boolean order on the
second component. Hence arbitrary meets exist at the root. At any
terminal the meet of a property $X$ is given by
$\lambda\bar x.\forall w\,(Xw\to w[\bar x])$.
This proves necessary Boolean Completeness at all relational types.

Here $(E,j(E))$ is rigid for every $E$. Each member persists and every
test necessarily accepting all of $E$ contains $(E,j(E))$ in both
coordinates. This gives weak rigidity, hence rigidity since every relation
at a terminal is rigid. The displayed characterization of weak rigidity
is therefore exact.

To prove Weakly Rigid Weak Rigidity, the property of weak rigidity has
current members precisely $(E,j(E))$ and Boolean component top. We must
show that for each $u$ the join of $\delta(u,j(E))$ over $E$ is one.
Write $b=\bigvee_a u(a)$ and choose $a_0$ attaining it. Put
$E=\pi^{-1}\{c:b\le u(c)\}$, using surjectivity on tuples in this model.
Then $j(E)$ agrees with $u$ on $b$. One inclusion follows by
equality-respect. For the other, mix $a$ on $u(a)$ with $a_0$ on the
complement. The result $c$ satisfies $b\le u(c)$ and agrees with $a$
on $u(a)$. On $\neg b$ use $j(\varnothing)$. This covers all types,
including propositions, and the same principle holds trivially at every
terminal, giving the necessary form.

Finally let $E$ consist of the constant partitions naming the natural
numbers. For the constants from $S\subseteq\mathbb N$ the corresponding
Boolean predicate is $a\mapsto\bigvee_{n\in S}a_n$. Thus $j(E)$ is top.
Take $F=(E,j(E))$. Distinct constant partitions have equality value zero,
so the shared test refutes both powers.

## Two ways of reaching Possibility+

Use the [signature coalesced root](coalesced-definable-root-signature.html) as the designated point of an old action model $K$. Use its individual domain and its individual names at the new root in both constructions. It suffices to give the new root a path to the old point, or to its elementary image, carrying individuals and signature names to their old values or their images. Indeed, the distinctness conditions of any eligible instance still hold there. The possibility of the required formula at the old point, with its individual parameters, is then available from the new root. This includes sentences.

Write $A_W$ for the product of the argument domains at the indicated site $W$ for the relation type $\tau=\bar\sigma t$ under consideration. The empty tuple is allowed. We use a free ultrafilter on the positive integers. Ultrapowers include all typed term operations, the truth predicate and the indicated transports. For an old action model one can take the ultrapower of the whole structure with its objects, arrows and typed fibres. The interpretation and transport laws for each fixed term, and the existence of a distinguishing continuation and tuple for unequal relations, transfer by Łoś's theorem. In particular, a term evaluated on diagonal parameters has the whole diagonal value even when quantified arguments range over new entities.

### A finite image on one branch and a new subset on another

Put an ordinary entrance $A$ before $K$, with the old individuals and identity individual map. At each relation type use $\mathcal P(A_A)\times K_\tau$ with projection to $K$. Here and below $K_\tau$ denotes the domain at the old point. The two parts of an abstract are its current extension and the old abstract on projected parameters. Give names their prescribed projections. Take the simultaneous ultrapower of this entrance and the old model. Write $g:S\to J$ for the resulting entrance and $\Delta:K\to J$ for the diagonal. Thus at $S$ there is an **internal** current extension and an independent whole $J$ value. We use the [diagonal ultrapower argument](three-object-diagonal-ultrapower.html) with a further branch.

Use the Boolean terminals above for the other branch. At the new root $R$ send individuals diagonally to $S$ and all to a single fixed individual of $D$. At a relation type use the independent coordinates
$$
 \mathcal P(A_R)\ \times\ \{s\in S_\tau:g(s)\in\Delta[K_\tau]\}\ \times\ D_\tau .
$$
Write $h,\pi$ for the projections to $S,D$. Transport along the terminal arrows uses the quotients as above. For relational names use any current row, the diagonal entrance name at $S$ and top in $D$. Take the arrows to $S$ and the terminals and all their continuations.

The projection $g$ preserves term evaluation by transfer from the ordinary entrance. Thus the [diagonal restriction](three-object-diagonal-ultrapower.html#the-diagonal-restriction) gives the first two coordinates of each root abstract, with an internal middle row. For the independent Boolean coordinate evaluate on all arguments in the terminal domains. Root predicates separate entities, and any differing coordinate is detected here, on the cone at $S$, or by a Boolean quotient. This gives C, with order by inclusion on the current and $S$ coordinates and Boolean comparison on $D$. The path through $S$ to $J$ gives signature Possibility+.

Let $F$ be weakly rigid at $R$, with current tuple set $E$. The current row $Y$ of $hF$ equals $h[E]$. Persistence gives one inclusion. For a missed tuple at $S$ use the tester full except for omitting just that tuple in the $S$ row, with top $J$ value. This is allowed since an internal singleton exists. It necessarily accepts every member of $E$, so weak inextensibility gives the reverse inclusion.

Since $Y$ and the projection $g$ are internal, $g[Y]$ is internal too. By $Y=h[E]$ its tuples are diagonal, so the [diagonal image argument](three-object-diagonal-ultrapower.html#finiteness-of-diagonal-images) makes it externally finite.

The whole $J$ value of $hF$ equals the finite disjunction of tuple identities for $g[Y]$. Persistence gives the lower bound. For the upper bound put that diagonal disjunction at $J$ with all earlier rows and the Boolean component full. This tester necessarily accepts every member of $E$. At $S$, any tester necessarily accepting all of $Y$ thus contains $hF$ both currently and throughout $J$. The finite disjunction stays rigid on every continuation, since it is always the disjunction of identities for the transported finite list. Hence $hF$ is rigid. Every Boolean terminal value is rigid there. This proves Tame Rigidity at $R$.

For each $n$ let $s_n\in D_{et}$ be the singleton of the constant individual naming $n$. Take root predicates $x_n$ on individuals with empty current extension, bottom $S$ value and Boolean value $s_n$. Put $E=\{x_n:n\in\mathbb N\}$. Take $F$ of type $(et)t$ with current set $E$, $S$ value the identity test for the bottom predicate, and Boolean value $j(E)$. This is weakly rigid. Each member persists. Any tester necessarily accepting the members contains $E$, necessarily accepts bottom at $S$ and contains $j(E)$ on the Boolean side. By Tame Rigidity $F$ is rigid.

For $n\ne m$ the predicates $s_n,s_m$ have Boolean equality zero,
as evaluation at the constant individual naming $n$ shows. The shared
test therefore applies to this $F$ and refutes both power principles.

### A return that detects infinite extensions

Here the branch to $K$ is direct. Append it to the [principal entrance with a single ultrafilter return](principal-entrances-with-an-ultrafilter-return.html). For the construction and the finite bound, $K$ can be any set-sized pointed action model with the indicated term operations, transports and separation of distinct values by reachable applications, using its individual domain at both new points. In particular we may instead attach the [limiting fan](rigidity-under-returns.html). Only the Possibility+ and infinitude arguments use the special choice of $K$. Write $U$ for the free ultrafilter on the positive integers. The two initial sites $R,S$ have the same individuals as $K$. For each relation type first form the root domain, then the site domain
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
On individuals $h$ and the projection to $K$ are identities and $k$ is diagonal. Continue by taking the successive ultrapowers of the same arrows and old branches, with all finite composites. In particular $kh$ is the diagonal at the root. Interpret relational names with their required $K$ value and arbitrary first two rows, then transport. For the signature coalesced root this gives the direct path needed for Possibility+.

Here are details of the term interpretation. At $R$ form an abstract from its actual extension, the actual extension of its body at $S$ on the $h$-images of the parameters, and the $K$ abstract on their projections. At $S$ take its actual extension and as return tag the class of the sequence of whole $R$ abstracts on representatives of the parameter tags, using constant sequences for individuals. The $R$ operation just used has already been defined from the body at the two sites. There is no recursion on future visits. Application takes sections with the same transports. Representative changes agree on a large set for the finite parameter list, and $h$ commutes with term operations because its tags are constant. Evaluation after $k$ is the ultrapower calculation on these representatives. These clauses transfer to each subsequent pair of sites.

In particular a discrepancy in a root relation is seen currently, at $S$, or in the old branch. A discrepancy in a site return tag is seen at the next ultrapower root or on one of those continuations there, by transfer. Current predicates separate entities and these computations give abstraction on all fresh tuples, substitution and conversion, verifying the C clauses. Necessity at $R$ checks current truth, truth at $S$ and necessity at $K$. These conditions repeat after every completed return by elementarity. At $S$ it checks current truth and $U$-almost everywhere necessity of the $R$ tags. The corresponding inclusion tests apply to relations.

The scalar true just in the first root coordinate is a true strong atom. At $R$ it decides every scalar by the current bit. At $S$ its current bit is zero and its tag is constant at that root atom. For each scalar sequence the ultrafilter selects one of the two decisions beneath the root atom, so its $S$ image still decides every scalar. The old projection is zero and the decisions repeat after every completed return. This proves Strong Actuality.

Let $F$ be inextensible at $R$, with current extension $E$. The second row is contained in $h[E]$ by weak inextensibility against the tester with second row $h[E]$ and top elsewhere. It accepts each member of $E$ necessarily by the completed return calculation. If $E$ is infinite, take distinct tuples $x_i$ in it. At $S$ use the tester with full actual extension and return tag represented at $i$ by the root test omitting $x_i$ in its **first row only**, with full second row and top old projection. Each current member of $hF$ is $h(x)$ for some fixed $x\in E$. Its return is constant at $x$, so it passes this tester necessarily, since at most one index is exceptional. But the returned $F$ contains $[x_i]$ at the next root and the tester omits it. This contradicts weak inextensibility at $S$. Every inextensible root relation thus has finite extension.

Now specialize to the signature coalesced root. There are infinitely many scalars at $K$. The mutually incompatible sentences specifying exactly $n$ individuals, for positive $n$, are each possible there by signature Possibility+. The root therefore also has infinitely many scalars, and their universal property has no inextensible coextension. This refutes Inextensible Comprehension.
