# Two finite-observation countermodels for necessary inextensible comprehension

## Finite observation and a common left inverse

We give two action models. The obstruction in both is that inextensibility, unlike weak inextensibility, can require the simultaneous transport of an entire infinite extension along a family of sections.

### Action-model conventions

We use the typed action semantics of *Classicism*, §§3.4–3.5. Write arrows in composition order $gf$, with $f$ traversed first. At a site $v$, a relational entity of type $\bar\sigma t$ has extension tables
$$
F_f\subseteq\prod_l D_{\sigma_l}(w)\qquad(f:v\to w).
$$
Transport along $f$ reindexes the tables by $g\mapsto gf$. The current extension is $F_1$. Equality is equality of entities, and the relational order is inclusion at every arrow. The empty tuple gives the propositional case. In particular, a table at $f$ is a test on **all** arguments at its target, not just arguments transported from $v$.

We specify the admissibility conditions on these tables below. For clarity, the corresponding construction at general function types uses natural applicative families: a function has values $F_f(x)$ at all arrows and target arguments, with $g(F_f(x))=F_{gf}(gx)$. Use the same restrictions on transported families as on relational entities. This gives the usual curried reading of the extension tables. We verify the closure conditions explicitly.

### The retraction cone

Let $C$ be a set of cardinality $2^{\aleph_0}$. Take two sites $r,s$, with individual domains
$$
D_e(r)=C\sqcup\mathbb N,\qquad D_e(s)=C\sqcup(\mathbb N\times C).
$$
There is a return $j:s\to r$ projecting the second summand, and an entrance $i_a:r\to s$ for each $a\in C^{\mathbb N}$, sending $m$ to $(m,a(m))$. All these arrows fix $C$. Impose $ji_a=1_r$. The remaining nonidentity arrows are $i_a j:s\to s$, with composition determined by this equation. In particular these are actual retractions on the carriers, not identifications of $1_s$ with $i_a j$.

At each relational type the two domains are, inductively,
$$
D(r)=\{(X,(U_a)_a): X\subseteq A_r,\ U_a\subseteq A_s,\ a\mapsto U_a\text{ has finite coordinate support}\},
\qquad D(s)=\mathcal P(A_s)\times D(r),
$$
where $A_v$ is the product of the argument domains at $v$. Finite coordinate support means that agreement on one finite subset of $\mathbb N$ suffices for equality of the entire tables. The transports are $j(V,F)=F$ and $i_aF=(U_a,F)$. Thus all the composite equations hold. At general function types require $a\mapsto i_a F$ to have finite coordinate support at $r$ and require the return family to be admitted at $s$.

The current extension $\mathbb N$ at $r$ is available with empty entrance rows. Use the section case of the [missing-marker lemma](one-new-individual-upper-point.html#missing-marker-lemma), as in [Sections and projection](finite-support-sections-and-projection.html). If $Y$ is an inextensible spelling, then at each entrance
$$
U_a=Y_{i_a}=i_a[\mathbb N].
$$
For the first tests omit $C$ throughout and, separately for each $m$, take a tester with current extension $\mathbb N$ permitting all pairs on entrance $b$ except $(m,z)$ with $z\ne b(m)$. It has support $\{m\}$. These tests accept all current members and bound $U_a$ by $i_a[\mathbb N]$. At $s$ use the tester with current extension $U_a$ and return entity with current extension $j[U_a]$ and full entrance rows. It accepts $U_a$ on all continuations. Since $ji_a=1_r$, the lemma gives equality. Varying $a$ at one unpinned coordinate changes this image, contrary to finite coordinate support. Thus Inextensible Comprehension fails at $r$.

## A tree with approximating entrances

Take the tree $\mathbb N^{<\omega}$, with a unique arrow from each node to each descendant. At every node $v$ attach a separate copy of the preceding cone, with an arrow $b_v:v\to r_v$ and arrows $d_{v,a,n}:v\to s_v$ for $n\in\mathbb N$, imposing
$$
j d_{v,a,n}=b_v.
$$
The arrows $i_a b_v$ are distinct from these additional arrows. All proper continuations of $d_{v,a,n}$ factor through its return. Take the indicated composites also from every ancestor, with no other arrows. At tree nodes use $D_e(r)$, identity transports down the tree and along $b_v$, and the individual map $i_a$ along $d_{v,a,n}$.

At a node admit arbitrary current tables at all descendant nodes, an arbitrary admitted $r_v$-entity at each exit $b_v$, and arbitrary current tables at the extra entrances subject to the following condition, separately for each $v,a$:
$$
d_{v,a,n}F=i_a b_vF\quad\text{for cofinitely many }n.
$$
Here and below the notation at a descendant includes the initial tree arrow. The return coordinate of every extra entrance is prescribed to be $b_vF$. Equivalently one can choose its current table freely subject to eventual agreement with the table at $i_a b_v$. The entire family is the entity; there is no quotient by eventual agreement. Use the displayed eventual equality of transported families at general function types too.

### Domain and term closure

The domain construction is by type complexity. In the cone, transported entities at $i_a$ depend on finitely many coordinates, including for individuals. Thus restriction of a table to a transported argument is admitted: take the union of the supports of the table and argument. The analogous assertion at an extra entrance follows by intersecting their cofinite agreement sets. At $s$ one checks the return coordinate, and at descendants one restricts to the corresponding subtree. This verifies currying and application of the displayed tables.

More generally, evaluate a term on transported parameters at every target, abstracting over the entire target domains. At an entrance $i_a$ the parameter tuple is identical whenever its finitely many supports agree, so the resulting entire family is identical. At an extra entrance it is identical to the ordinary entrance evaluation on a common cofinite set. These assertions include abstractions with arbitrary new arguments, not merely arguments obtained by transport. They apply also to equality, Boolean operations, modal evaluation and quantification, since identical parameters at the same target give identical evaluations. The natural-family equations are the reindexing equations for evaluation; at the return they give precisely the prescribed return coordinate. This proves closure under the typed operations, including abstraction into nonrelational function types. Constant functions supply nonemptiness at those types. Distinct relational profiles differ at an arrow and tuple, and natural families are identified exactly by their applicative data. These are the action-model clauses for C. Nonlogical names may be interpreted by transport on the rooted unfolding, so that parallel entrances need not assign the same value to a name. Pure evaluations are unchanged by this unfolding.

### The root principles

The proposition supported just at the root identity is an admitted true proposition entailing every truth; it is impossible at every proper continuation. This proves Vanishing Actuality.

For Self-Atomicity, any nonzero root proposition has a true observation of one of the following kinds:

* A tree-node observation. Its isolated singleton is admitted and becomes the current-only atom there.
* An $r_v$ observation. Use the proposition with just that current $r_v$ bit, empty ordinary entrance tables and zero extra entrance bits, and no other nonzero coordinates. Its only true images are the current-only atom at $r_v$, including after returns.
* An extra entrance observation. Its singleton has zero return and becomes the current-only atom at $s_v$.
* An ordinary entrance observation. Eventual agreement supplies a true extra entrance observation.

Each indicated proposition lies below the original one, by checking all the coordinates and their reindexings. In each case every true image entails every truth at its site. This proves the self-atom requirement without identifying a root atom with an atom at all its images.

For Witnessed Possibility, every child subtree with its exits is a copy of the entire rooted pure model. Enumerate the countably many schema instances with true pure existential antecedent, and reserve a different child for each. In its copy choose witnesses and prescribe them as the values of the matching names. This is possible simultaneously: a node relational entity can have independently prescribed restrictions on all the child subtrees, with arbitrary admissible data at the node's own exits. The pure substitution lemma gives the required possibilities. Additional children can realize two different values of each name with all the other names held fixed, ensuring Independence as well. This construction uses arbitrary relational names, not a restriction to propositional witnesses.

### Rigid structures and represented powers

At every type there is a continuum-sized family of root entities which remains pairwise distinct throughout, and whose ordinary entrance images, as a whole indexed family, depend on a single common finite set of coordinates. The extra entrance images can be chosen to agree exactly with the corresponding ordinary ones.

At $e$ use $C$. At $t$ use tags indexed by distinct subsets $B\subseteq C$, choosing continuum many of them: at each $r_v$ give the tag current bit zero and entrance bit $[a(0)\in B]$. At $s_v$ the return remembers the entire tag. At tree nodes use zero current bits and the stipulated cone data. Distinctness follows at nodes by looking at an exit, at $r_v$ by varying $a(0)$, and at $s_v$ by return. At function types lift the family at the result type by constant functions. Nonempty argument domains preserve distinctness, and transport preserves these constant functions.

For any fixed relation on the indices of such a family, form its table at each arrow by taking exactly the corresponding tuples of transported family members. These are admitted tables: the whole indexed family has common finite support at ordinary entrances and exact agreement at extra entrances. They are rigid. Indeed their extensions at every continuation are exactly the direct images of their current extensions. This implies persistence, and any tester necessarily accepting the current members must contain every one of those images, giving inextensibility at each site.

Use disjoint indices for the standard natural numbers and their full powerset, with the usual successor and membership tables. The copies remain distinct and the structures are real structures throughout: all subsets and relations on the distinguished copies are available by the same table construction. For each finite arity take all the rigid tables on the distinguished indices just constructed. Their indexed family again has common support, since the entire input family does, and has exact extra-entrance agreement. The property consisting of exactly their transported images is therefore itself an admitted rigid table. Every relation at any target agrees on the distinguished copies with one of these tables, by reading off its current extension there. This supplies the represented powers simultaneously for every required finite list of arities, proving Second-Order Analytic Necessitism and its first-order counterpart.

Each $b_v$ reaches the already established failure of Inextensible Comprehension. This completes the first model.

## Fixed entrances into a section monoid

For the second model take a single old site $u$. Its arrow monoid has generators $j,i_a$ for $a\in 2^L$, where $L$ is the set of finite binary words, and relations $ji_a=1$. Every arrow has a unique reduced form consisting of a string of sections followed by a power of $j$: reduction cancels adjacent $ji_a$, with no overlapping redexes. On individuals $L$ let $i_a(x)$ append the bit $a(x)$ and let $j$ delete the last bit, fixing the empty word.

For finite $K\subseteq L$ declare two reduced forms equivalent when their shapes coincide and their corresponding section labels agree on $K$. This is a monoid congruence: the cancellations at a concatenation boundary depend only on the shapes. For each shape require a finite $K$ such that arrows $h$ of that shape agreeing on $K$ give identical whole transported entities $hF$. The set $K$ may depend on the shape. At function types also require naturality.

This condition concerns the entire transported family, including everything needed to evaluate on subsequent arrows. It is preserved by reindexing by the same multiplication argument. Individuals satisfy it by following the finitely many possible successive binary choices for the fixed shape and fixed starting word. For abstraction the entire evaluation on transported parameters agrees on the union of their supports for that shape. Application, quantifiers and the other operations obey the identical argument. In particular this gives the strong, whole-family closure condition used in the first construction. Tables with one uniform finite support over all shapes are admitted by the congruence calculation.

The identity-only table with any prescribed current extension has empty uniform support. It witnesses Weakly Inextensible Comprehension at every relational type, since inclusion in a tester reduces to the current test. The identity-only truth also gives Vicinity.

Apply the [section argument](one-new-individual-upper-point.html#missing-marker-lemma) again, now with current extension $L$. For each $x$ use a tester excluding on every single-section row $i_a$ the word obtained by appending $1-a(x)$ to $x$, full elsewhere. Its uniform support is $\{x\}$. Another test excludes the empty word on that shape. These accepting tests bound $U_a=Y_{i_a}$ by $i_a[L]$ for any inextensible spelling $Y$. The second test is full except at $j$, with row $j[U_a]$ there. It has empty uniform support and accepts $U_a$. Thus $ji_a=1$ again forces $U_a=i_a[L]$, impossible since changing one bit off the single-section pin changes this image. Inextensible Comprehension fails.

Finally adjoin a root $o$ with countably many arrows $b_n:o\to u$ satisfying $h b_n=b_n$ for every old arrow $h$. To provide fixed individual images, enlarge the old individual carrier by one point $*$ fixed by all generators, and take the root individual carrier to be $\{*\}$. The preceding failure uses the extension $L$ rather than the enlarged universal extension; the tester excluding $*$ throughout and the same single-section and return tests give exactly the preceding argument. All support and closure checks are unchanged.

At $o$ allow an arbitrary current relational table and independently at each $b_n$ an arbitrary old entity fixed by every old arrow. At general function types use natural families with these fixed exit values. These prescriptions are closed under terms: evaluation on fixed parameters is fixed by naturality, and the current table of an abstraction is its evaluation on the full current domains. Current-only tables again prove weak inextensible comprehension and vicinity. Together with the old-site results these give both boxed schemas. A propositional name can be chosen outside the countably many pure closed denotations, since its exit bits are arbitrary.

Every transported root proposition at an exit is either old top or old bottom, by fixedness. Thus for every root proposition $p$ we have $\Box(\neg p\to\Box\neg p)$ whenever $p$ is currently true. This proves Grz using the identity possibility. At the root the identity-only truth guards ND-necessity of every current truth; at any proper continuation a true transported root proposition is top and can use top as guard. Hence $\forall p\,p\le\Box_{\ne}p$ holds. The old failure at any $b_n$ refutes necessary inextensible comprehension, as required.
