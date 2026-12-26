# Supported tables on a single cluster

The free orbit gives a constant-domain S5 model of C in which Relational Choice and Transversal Choice hold at every type at the designated world, but Transversal fails at every type at another world. The model also satisfies necessary Distinctness Necessary, necessary Rigid Rigidity, necessary Weakly Rigid Weak Rigidity and necessary Vicinity.

The useful distinction is between the symmetries used to restrict the domains and the arrows used to interpret necessity. The symmetries can have very different stabilisers at different worlds even when transport along every arrow is the identity.

## Worlds and domains

Let $A$ be a countably infinite set and $G=\operatorname{Sym}(A)$. Let $P$ be the set of partitions of $A$ into countably infinitely many infinite blocks. It is a single $G$-orbit under direct image. Put

$$W=G\sqcup P,$$

with left translation on the first summand and the partition action on the second. The designated world is $r=1_G$ in the first summand.

For finite $E\subseteq A$, write $G_{(E)}$ for its pointwise stabiliser. An object of a $G$-set is supported by $E$ if it is fixed by $G_{(E)}$. Write $B$ for the Boolean algebra of finitely supported subsets of $W$.

Take $D_e=A$ with its natural action. Recursively, at every relational type take

$$D_{\bar\sigma t}=\left\{F:\prod_iD_{\sigma_i}\longrightarrow B : F\text{ has finite support}\right\},$$

where

$$(gF)(\bar a)=g[F(g^{-1}\bar a)].$$

The empty argument list gives $D_t=B$. These are $G$-sets: translating an object supported by $E$ gives one supported by $gE$. All domains are nonempty. For a relation $F$, write $F^w$ for its current extension at $w$, so that $\bar a\in F^w$ means $w\in F(\bar a)$.

The action model has one arrow from each world to each world, with identity transport on the domains. At the arrow ending at $w$ a relation has extension $F^w$. In particular these profiles shift correctly along every arrow, including the arrows between summands. Distinct tables give distinct whole profiles at every source. The permutations in $G$ are external symmetries of this presentation, not the transport maps.

## Closure and interpretation of C

Boolean operations on truth sets are equivariant and preserve finite support. The same is true of application: a section of a table is supported by the union of supports of the table and the supplied arguments. The sections are therefore entities of the required lower relational types.

For quantification, if $F\in D_{\sigma t}$ is supported by $E$, its existential truth set is

$$\bigcup_{a\in D_\sigma}F(a).$$

Every permutation fixing $E$ permutes the indexing domain and carries the corresponding fibres to one another. Consequently the union is supported by $E$, irrespective of the supports of the individual fibres. Universal quantification follows by complementation. With additional arguments the same calculation applies after fixing those arguments; the resulting table is equivariant in them and supported by any support of the original relation.

Identity at every type is the diagonal, with truth values $W$ and $\varnothing$. It is equivariant. It agrees with Leibniz identity since the crisp singleton of any entity $a$ is supported by any support of $a$. Thus identity of relations tests their whole tables, not just their current extensions.

Interpret nonlogical individual constants by a fixed member of $A$ and nonlogical relational constants by the constantly top tables. The interpretation of any term is equivariant in its parameters, counting the interpretations of the finitely many nonlogical constants occurring in it as parameters. For abstraction, evaluating the body at every bound argument yields a table supported by the union of supports of the remaining parameters. Its fibres belong to $B$ by the preceding clauses. This proves closure inductively, including abstraction with a relational body by adjoining its remaining argument places. Substitution and both conversion rules follow by table evaluation. Logical Equivalence holds because agreement at every world on every assignment gives equality of the corresponding tables under abstraction.

This supplies the ordinary constant-domain action interpretation of C. In particular, a proposition is necessary exactly when its truth set is $W$. The construction does not require an arbitrary external union of elements of $B$ to belong to $B$; only the supported quantifier unions were used.

## Necessary principles

This calculation applies to every support convention in the group. The fixed domains give Barcan at every observation. The identity transport and diagonal equality give necessary Distinctness Necessary at every type. Every nonempty truth set is possible everywhere. Hence $\top$ witnesses Vicinity at every world.

For rigidity, in this universal frame with constant domains and identity transport, both the rigid and the weakly rigid relations are precisely the tables satisfying

$$\forall\bar a\quad F(\bar a)\in\{\varnothing,W\}.$$

For weak rigidity at a given world, weak persistence keeps every current tuple in the relation everywhere. If a tuple is missing, the constant relation excluding just that tuple has a support, namely the union of the tuple's supports. Its necessary extension contains every current member. Weak inextensibility therefore excludes the missing tuple everywhere. Conversely a constant extension has both properties, as well as full rigidity, since the tuples are the very same everywhere. This includes the empty tuple.

In particular the test on the displayed line is independent of the evaluation world. The property of passing it is itself a constant-fibre table, supported by the empty set since the test is invariant under $G$. This proves both necessary rigidity-of-rigidity principles, at all arities.

## Arbitrary extensions on the free orbit

In fact, for any argument types and **any external subset** $U\subseteq\prod_iD_{\sigma_i}$ there is an admitted relation whose extension at $r$ is $U$. Define

$$L_U(\bar a)=\{g\in G:g^{-1}\bar a\in U\}\subseteq W,$$

taking no points from the partition summand. For every $h\in G$,

$$L_U(h\bar a)=h[L_U(\bar a)].$$

Thus each fibre is supported by a finite support of its argument tuple, and the whole table is supported by the empty set. At the identity world its extension is exactly $U$. No support assumption on $U$ was needed.

Given a currently serial relation, use ordinary set-theoretic choice on its current extension and lift the graph of a selecting function by this construction. This proves Relational Choice at $r$. Likewise, choose one member of each cell of any current equivalence relation and lift the resulting subset. This proves Transversal Choice at $r$, including at individual type. Applying it to coextension gives current Transversal.

## No selection of block names

The argument works for both finite supports on a countable set and countable supports on a set of size $\aleph_1$. In either case use partitions with as many blocks as labels, each block of that same size. Fix $u\in P$. We first give the obstruction at individual type. For $a\in A$ define a property by

$$X_a(b)=\{v\in P:a\text{ and }b\text{ belong to the same block of }v\}.$$

Its fibres are supported by $\{a,b\}$ and the table is supported by $\{a\}$. At $u$ its extension is the block containing $a$.

Suppose $\Phi$ witnesses Transversal at $u$, and let $E$ be a support of $\Phi$. Choose a block $C$ of $u$ disjoint from $E$. Let $Y$ be the unique selected property whose extension at $u$ is $C$. Put

$$H=\{h\in G_{(E)}:hu=u,\ hC=C\}.$$

Every $h\in H$ fixes $Y$ as a whole entity: $hY$ is selected at $u$ and has the same extension $C$ there, so uniqueness applies.

To see that $E$ supports $Y$, take any support $T$ of $Y$ and fix $g\in G_{(E)}$. By permuting within each block while fixing $E$, take $h\in H$ with $h[T\setminus E]$ disjoint from both $T$ and $gT$. Each block has more points than these sets and $E$ together. As $hY=Y$, the set $hT$ also supports $Y$. Extend $g$ on $T\setminus E$ to a permutation fixing $E\cup hT$ pointwise. This is possible since the complements of the partial domain and range both have the full cardinality. That permutation fixes $Y$ and has the same action on it as $g$.

Now interchange $C$ with a different block disjoint from $E$, fixing all remaining blocks pointwise. This permutation fixes $E$ and $u$, hence fixes $Y$, but moves $Y^u=C$. This is impossible.

## Uniform failure at every type

For each type $\sigma$ there is an equivariant injection $i_\sigma:A\to D_\sigma$. Use the identity for individuals. For propositions, fix $a_0\in A$ and use

$$i_t(a)=\{g\in G:g(a_0)=a\}.$$

These distinct truth sets are supported by $\{a\}$ and transform equivariantly. At a positive-arity relational type use the constant table with value $i_t(a)$.

Replace $X_a$ above by the property of $\sigma$ whose extension at a partition $v$ is the image under $i_\sigma$ of the block of $a$ in $v$, and whose extension elsewhere is empty. Equivariance in $a$ gives support $\{a\}$ for the table and finite support for each fibre. The proof now goes through with $i_\sigma[C]$ in place of $C$: the same subgroup fixes the selected name, and a block interchange moves its extension by injectivity. Thus Transversal fails at $u$ simultaneously at every type.

Finally, the limits of the choice verdicts can be seen directly. Take the binary relation on individuals that is universal on the free orbit and at each partition relates an individual to the other members of its block. This is an equivariant, necessarily serial table. A functional subrelation at $u$ with support $E$ would have to assign to an individual in a block disjoint from $E$ another member of that block. A within-block permutation fixing the input and $E$ can move the output, contradicting functionality. Hence necessary Relational Choice and Modalized Relational Choice both fail at $r$.

The free-orbit argument therefore gives simultaneous current choices without imposing choices on the partition orbit. The obstruction there concerns literal uniqueness of a representative, not the existence of properties with the required current extensions.

## A partition with marker worlds

Use the second support convention above. Replace the free summand by a copy of the label set $A$, and take just one individual. Interpret relational symbols by top. The construction of the domains and the verification of C are unchanged, with countable in place of finite supports.

At the designated partition replace $i_t(a)$ by the singleton of the marker $a$. The block predicate at a partition $v$ has just the singletons indexed by the $v$-block of $a$ as members. At markers it is empty. Its support is $\{a\}$, so the block argument gives failure of Transversal on predicates of propositions.

Marker singletons are scalar atoms. A sequence of distinct such atoms supplies a Peano system with every subset and every graph on it admitted as a constant table. Indeed a countable list of objects of any type has a common countable support. In particular an externally infinite carrier has an admitted countably infinite part with an enumeration. A finite carrier is internally finite by adjunction. The following argument gives Mathematical Possibilism.

## Finite intervals at a single individual

This argument also applies to [finite terminal projections](two-stack-henkin-exits.html). Suppose there is necessarily just one individual. The inexact ordinal benchmark lies in the first three thresholds, for at least zero, one and two individuals. The third is bottom, and the successor test stays there. For limit closure, a rigid subfamily of this list agrees throughout with the union of the haecceities of its current members. Persistence gives one inclusion, weak inextensibility tested against this finite union gives the other. The guarded intersection therefore selects the largest threshold present, or the zero threshold for the empty family.

Suppose every nonfinite carrier has a countably infinite part $Y$ with an admitted enumeration. Then $Y$ exceeds the benchmark. It is power-closed since an infinite subset can be enumerated by taking successive indices, so every strictly smaller subset is finite. For a finite field, doubling the codes at each adjunction gives a finite table of subset codes, which fit in a proper finite part of $Y$. Comparison of membership on that field assigns the same code to every spelling of a subset. Thus only finite Boolean algebras can be small.

If arbitrarily many distinct scalar atoms are available, match the atoms of a finite Boolean algebra to that many scalar atoms. The join of the matched atoms bounds exactly the finite disjunctions of subfamilies, by distributivity and atomicity. This gives the required isomorphism, including the trivial algebra at bottom. All the finite constructions use induction on adjunction and so cover internal finite sizes.
