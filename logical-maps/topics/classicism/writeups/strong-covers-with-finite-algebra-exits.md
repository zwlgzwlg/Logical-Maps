# Strong covers and the separation of the two hats

The useful combination is a very liberal class of maps on labels and a single bit recording whether the strong images cover the target. The liberality gives amalgamation even with a prescribed argument at the target. The bit permits an extension to be transported only along maps on which all its members can be lifted.

## The two sites

Let $A$ have cardinality $\aleph_1$. The label sets at $W,V$ are respectively $A,A\cup\{s\}$, with $s$ special. Labels are auxiliary, not individuals. A map between any two sites is a total function on labels, with some of its ordinary-to-ordinary assignments marked strong. All other assignments are weak. Compose functions, marking a path strong exactly when both steps are strong. Identities mark all ordinary assignments strong. The symmetries are permutations of the ordinary labels with all ordinary assignments strong, fixing the special label where present.

Require the range of the strong part to be either countable or all of $A$. Write $d(f)=1$ in the latter case and $0$ otherwise. These maps compose: the strong range of $gf$ is the image of the strong range of $f$ under the partial function of strong assignments of $g$. In particular

$$d(gf)=d(g)d(f).$$

A pin at a source is a countable set of labels, always including $s$ if present. Agreement means same target, same bit, and the same assignments, including their marks, on the pin. Agreement persists under postcomposition. For a fixed first map $f$, agreement of subsequent maps on the image of a pin suffices for agreement of their composites on the original pin.

We use two alternatives for additional coordinates, specified below. In either case a core map leaves every additional coordinate unchanged.

## Tables and interpretation

The individual domain is common to the two sites, with identity transport. At a relational type take all tables having a row at each outgoing core map, on all argument tuples of the target domains already constructed by type induction. A propositional row is a bit. Require equivariance under target symmetries and equality of entire rows on maps agreeing on some pin. Include the independent additional coordinates of the appropriate type. Equality is equality of the whole data. Transport is by precomposition of the row index, retaining the extra coordinates. The two agreement observations prove closure under transport and equality of residual tables on agreeing maps. In particular every object is fixed by the pointwise stabilizer of a pin.

Here are the coordinate conventions.

* **Terminal version.** Use one individual and countably many full extensional singleton-individual hierarchies, each with just its identity map. The extra coordinates are arbitrary elements of these hierarchies. Projection to each is the unique exit to that hierarchy. Interpret names as in the first model statement.
* **Term version.** At each type use terms of the language of $C(\Sigma)$ with a reserve of free variables, modulo provable identity, allowing renaming of bound variables. Use these classes themselves for the common individual domain. The extra coordinate at a relational type is arbitrary in the corresponding term quotient. Individual names have their own classes; relational names have full core rows and their own term classes. This coordinate is substitution data, not an additional site with a purported two-valued truth assignment.

For clarity, the term coordinate of a term under an assignment is obtained by simultaneous capture-free substitution of representatives for its free variables, taking the resulting class. This is well-defined by substitutivity of provable identity, including in contexts with binders, with bound variables first made fresh. In particular one does not select a representative of a function on the term classes to interpret abstraction. One substitutes into the abstract itself. The composition law for substitution and both conversions hold in this coordinate.

At the core use the identity row for current application and truth. Evaluate terms by the row rule: at $f$ evaluate on the shifted parameters, taking sections for application, allowing arbitrary target arguments for abstraction and quantifying over the entire target domain for quantification. Use ordinary classical operations and literal equality. At terminals use the projected assignment; in the term version use the substitution rule just given. The union of the finitely many parameter pins suffices: agreeing maps give identical shifted parameters, not just coextensive ones. Symmetries transport the full domains bijectively, proving equivariance inductively, including for quantification. Composition gives commutation with shifting, and substitution and both conversions follow row by row and in the extra coordinates. For $\eta$ the rows include all target arguments, not merely transported arguments.

As in the table verification in **Ordered cuts with finite exceptions and countably many exits** (public ordered-defect-many), an $H$-theorem of equivalence holds on every shifted assignment with arbitrary fresh bound arguments. Its abstracts therefore agree on all core rows and at the terminals. In the term version the corresponding abstract identity is a $C(\Sigma)$-theorem and remains so after substitution, giving equality in the last coordinate as well. This verifies the additional rule of $C$. Literal equality can equally be tested by properties: every stabilizer-invariant current extension is available. Indeed, for a pin witnessing invariance, on maps to the same site agreeing on that pin with a symmetry use the image of the extension by that symmetry, and elsewhere use the empty row. This is well-defined, pinned and equivariant; the extra coordinates are unrestricted. In particular singletons are available.

Consequently necessity at a core site requires truth on every outgoing core row and top in every extra propositional coordinate. In the term version the last condition is provable identity to top, not current truth of a formula in a selected completion. Possibility follows from truth at even one core row, or from a coordinate of the negation different from top. For necessary inclusion in the terminal version the comparison is pointwise on all rows, including the exits.

## All relational joins in the terminal version

Work at either core site. Let $\mathcal F$ be the current extension of an admitted property of entities of a relational type. It is invariant under the stabilizer of a pin $S$. Define

$$J(f,\mathbf x)\quad\Longleftrightarrow\quad \exists P\in\mathcal F\ \exists k\sim_S f\ P(k,\mathbf x),$$

where $\sim_S$ is agreement as above. At each exit take the union of the projected extensions. The displayed rule is equivariant and pinned by $S$, and gives an upper bound.

Let $L$ be any upper bound with pin $T\supseteq S$. Given a witness $P,k$, take a pin $R\supseteq S$ of $P$. Choose a source symmetry $\pi$ fixing $S$ and moving $R\setminus S$ off $T$. This uses only countability of the pins; the special label is already in $S$. Construct $a$ agreeing with $f$ on $T$ and with $k\pi^{-1}$ on $\pi R$. The prescriptions coincide on the overlap. If the common bit is zero, make all remaining assignments weak. If it is one, use the uncountably many remaining ordinary inputs to cover $A$ strongly. No injectivity or disjointness of prescribed images is required. Thus

$$(\pi P)(a,\mathbf x)=P(a\pi,\mathbf x)=P(k,\mathbf x).$$

Since $\pi P\in\mathcal F$, this implies $L(a,\mathbf x)$ and hence $L(f,\mathbf x)$. The argument does not move $\mathbf x$. Leastness at the exits follows from ordinary union. Complementation gives the required meets, also for the empty family and for propositions. The terminal domains themselves have all meets. This proves necessary Boolean Completeness at every specified type.

## Weakly inextensible comprehension

In the terminal version let $E$ be any current extension at either core site, invariant under the stabilizer of $S$. Use the symmetry-image table described above, with empty exit rows, and call it $Y$. Its current extension is $E$.

Suppose $X$ necessarily accepts each tuple in $E$. Consider a nonempty row of $Y$ at $f$, agreeing on $S$ with a symmetry $\pi$. In particular $d(f)=1$. For $\pi\mathbf b$ in that row, $\mathbf b\in E$, choose a joint pin $R\supseteq S$ of its components. There is a symmetry $\rho$ fixing $S$ such that $f\rho$ agrees with $\pi$ on $R$: for each ordinary label outside $S$ in $R$ choose a strong preimage of its $\pi$-image. These preimages are distinct and outside $S$, and the partial permutation extends since its domain and range are countable. The special assignment already agrees. Thus $\rho\mathbf b\in E$ and its transport along $f$ is literally $\pi\mathbf b$. Necessary acceptance gives $X(f,\pi\mathbf b)$. This proves $Y\le X$. The argument includes empty tuples. At the terminal sites the law is extensional, so comprehension holds necessarily.

## The modalities in both versions

For a pin $S$ at $W$ use the true guard $u_S$ requiring target $W$, bit one and strong injectivity on $S$, with bottom in every extra coordinate. If $u_S$ is possible after $a$, then $d(a)=1$ and $a$ is strongly injective on $S$. Indeed failure of either condition persists under composition, and the remaining coordinates of the guard are bottom.

For any such $a:W\to B$ and any local truth $r$ at $B$, there are maps $b:B\to W$ and $c:W\to B$ of bit one such that $ba$ agrees on $S$ with a symmetry and $cb$ agrees on a pin of $r$ with the identity. To construct them, send the ordinary labels of that pin and $a[S]$ strongly and injectively to ordinary labels under $b$. If present send $s$ weakly to a fresh ordinary label. Reverse the prescribed assignments under $c$, returning that last label to $s$. Complete both maps to strong covers on the remaining ordinary inputs. In particular all prescriptions use only countably many inputs.

If $q$ is true at $W$ with pin $S$, this gives $q(ba)$ and $r(cb)$. Thus at $a$ every local truth $r$ can still be possible on making $q$ true: exactly $\Diamond_{\ne}q$ by dualizing the definition. If $q$ witnesses two-hat necessity of $p$, it follows that $u_S$ witnesses $\Box_{\ne}p$. The required implication is top in the additional coordinates because the guard is bottom there. In the term quotient this uses the $C$-identity of $\Diamond\bot$ with bottom and the classical identities for implication. This proves the local two-hat implication.

For the separation use the two general modal facts used in **Ordered cuts with finite exceptions and countably many exits**, section *5 exceeds two hats*: ND-necessity implies 5-necessity, and the Barcan theorem for 5 at type $t$, $\forall z^t\,\Box_5 Fz\to\Box_5\forall z^t\,Fz$.

Take $Y^{tt}$ with target-only rows accepting everything at $W$ and at $V$ accepting just propositions having a table determined by target, bit and assignments on a countable set of **ordinary** source labels alone. Give $Y$ top additional coordinates. These rows are equivariant. At $V$ the scalar testing whether $s$ goes to $s$ does not satisfy this condition: change only the assignment of $s$ in the identity map. Thus $P=\forall z^t\,Yz$ fails at the ordinary strong inclusion $h:W\to V$.

For each current $z$ at $W$ with pin $S$, wherever $u_S$ is still possible, the transported $z$ has a table determined by the ordinary inputs $a[S]$, the bit and the target, by composition. Hence $u_S$ witnesses ND-necessity of $Yz$. The two modal facts give $\Box_5P$. But $h$ satisfies the hypotheses of the return construction for every $S$. At $h$ every current truth $q$ of $W$ is therefore ND-possible, whereas $P$ fails. No two-hat guard for $P$ exists.

## The finite-algebra exits

At $W$ in the terminal version apply the singleton-individual ordinal calculation in **Ordered cuts with finite exceptions and countably many exits**, section *Exits*. Its bound of three closed thresholds for the inexact individual ordinal uses only the singleton individual throughout, closure of the thresholds under successor, the fact that a rigid subfamily of these thresholds gives its original finite disjunction throughout, and availability of the finite induction predicate. These conditions are unchanged here: the individual and its transport are unique, the thresholds are closed terms, and the finite predicate is available by the extension construction. In particular the benchmark is finite.

Every infinite current carrier contains a countably infinite field $D$. Its members have a common countable pin, so all subsets and graphs on this field are admitted. In particular $H<D$, and any admitted $K\subseteq D$ strictly smaller than $D$ is externally finite, since otherwise a bijection would be admitted. Choose $2^{|K|}$ elements of $D$ as codes for the subsets of $K$. The relation assigning each subcollection its code by its current extension is admitted by the same stabilizer argument, adjoining pins of the finite data if necessary. This codes nonrigid subcollections too and identifies codes exactly by coextension. Thus $D$ is power-closed and a small carrier must be finite. For a finite Boolean algebra with $m$ atoms use a proposition supported on precisely $m$ terminal coordinates and nowhere in the core. Its entailment interval is the full $m$-atom algebra, including the trivial case $m=0$. The isomorphism is an admitted finite graph. This proves Forcing Possibilism at every admitted carrier type.

## The syntactic coordinate

In the term version the additional coordinate of every closed term is its own class. A closed identity unprovable in $C(\Sigma)$ therefore fails literally at $W$, irrespective of agreement of current extensions. The pure case follows as well, since a proof of a pure identity using extra uninterpreted names can replace those names by fresh variables.

Finally individual terms in the relational language are individual variables or names. Distinct individual classes can accordingly be represented by distinct such symbols. Suppose $P$ is a pure consistent instance of Possibility Plus and substitute representatives of a pairwise distinct tuple. If its negation had top term coordinate, the resulting instance would be refutable in $C(\Sigma)$. Uniformly replacing the distinct symbols by the displayed variables, renaming other variables to avoid capture, would refute $P$ in $C$. This contradicts consistency. The same argument with no substitutions covers the empty tuple. Hence the negation is not necessarily true at $W$, proving the whole schema. No simultaneous truth assignment to the mutually incompatible possible formulas is needed.
