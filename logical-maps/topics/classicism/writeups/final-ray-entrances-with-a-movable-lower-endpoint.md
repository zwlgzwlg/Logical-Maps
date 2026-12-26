# Two action models separating necessary self-atomicity

We use the action semantics of *Classicism*, Definition 3.19. In particular, an extension at an arrow is an extension on the entire target domain. Write $aF$ for transport and $F[a]$ for the extension at $a$. Thus $(aF)[b]=F[ba]$. For propositions these extensions are truth values. At a relational type, entailment is inclusion of extensions at every outgoing arrow, with all target arguments allowed.

Both constructions have singleton individual domains, with the unique individual maps. Relational domains are defined recursively on types, so the argument domains are already available when specifying a profile. We take relational constants to be bottom and individual constants to denote the sole individual. These choices also give coherent interpretations if constants are required at all objects.

## 1. Final-ray entrances

Put $D=\mathbb Q$ and $H=\mathbb Q_{\geq0}$. These are auxiliary index orders, not individual domains. There are objects $R,B$. The only endomorphism of $R$ is its identity, and there are no arrows back from $B$. An endomorphism of $B$ is any increasing bijection

$$[c,\infty)_H\longrightarrow[d,\infty)_H.$$

An entrance $R\to B$ is any increasing bijection $[c,\infty)_D\to[d,\infty)_H$. Composition is composition of partial maps. Intersecting two closed final rays gives a closed final ray, and taking its inverse image under a ray isomorphism does likewise when restricted to the image. Thus these arrows compose as stipulated. The identity maps are identities. The units at $B$ are the order automorphisms of $H$.

### Domains and closure

At $B$ admit all relational profiles satisfying the following two conditions:

1. Their extensions agree at arrows agreeing as partial maps on some fixed finite subset of $H$, where agreement includes being undefined.
2. For a unit $v$ at $B$, $F[va]=v(F[a])$, with the direct image on argument tuples. For propositions this is invariance of truth value.

At $R$ allow an arbitrary extension at the identity, and impose the same two conditions on entrances, using a finite subset of $D$ for the pin. The direct-image convention makes sense recursively: units act bijectively, with inverse given by transport along the inverse unit.

Transport along $a$ preserves admission. If $S$ pins a profile, the images under $a$ of the live members of $S$ pin the transported profile; the lost members stay lost. Equivariance follows by associativity. In fact arrows agreeing on a pin give **identical transported profiles**, since every further postcomposition preserves their agreement on the pin.

For clarity, the usual term-closure verification works even though not every external subset is a permitted test at $B$. Transport commutes with evaluation of terms with transported parameters, by the profile clauses for application and abstraction. At a unit the extension of an abstraction is the direct image of its original extension: satisfaction is invariant under transport of the entire assignment by the unit. This follows inductively, using bijectivity on each quantified domain and the bijection on outgoing arrows given by precomposition with the unit for the modal clause. Application uses equivariance of the applied profile. At arrows agreeing on the union of the finitely many parameter pins, the transported parameters are literally equal, so evaluation at their common target gives equal extensions, also for abstractions with arbitrary newly bound arguments. This verifies both admission conditions inductively for term denotations. The identity test for an entity $y$ has singleton extensions $\{ay\}$ at $a$; it is pinned by a pin for $y$ and is equivariant. Thus there is no identification of entities merely because their present extensions agree.

### Necessary .3

At either object, any two outgoing arrows are comparable by postcomposition. Indeed, for ray maps $a,b$ with the source cutoff of $b$ at least that of $a$, the map $ba^{-1}$ restricted to $a(\operatorname{dom}b)$ is an allowed endomorphism of $B$, and its composite with $a$ is $b$. At the root its identity is also comparable with every entrance.

If both disjuncts of .3 failed, there would be arrows $a,b$ witnessing respectively $\Box p\land\neg q$ and $\Box q\land\neg p$. Either factorization contradicts the corresponding necessity. This proves .3 for the full local proposition domain at each object, hence also necessarily at $R$.

### Barcan at every type at the root

First, given an entrance $a$ and a finite pin $S\subset D$, there is an entrance $a'$ onto all of $H$ agreeing with $a$ on $S$. If $a$ is already onto, take $a'=a$. Otherwise all prescribed live values are strictly positive. Choose a rational cutoff strictly above every prescribed lost point and strictly below every prescribed live point, respecting the analogous one-sided conditions if either list is empty. Send the new cutoff to zero and interpolate the finitely many prescribed live pairs by an increasing ray isomorphism. For example, rational piecewise linear interpolation with a positive rational slope on the last ray suffices.

Second, transport along any onto entrance $e$ is surjective at every type. This is immediate for individuals. For a target relation $y$ pinned by a finite $T\subset H$, let $L=e^{-1}(T)$. On an entrance $a$ define the lifting profile's extension to be $y[u]$ if there is an endomorphism $u$ of $B$ with $a|L=(ue)|L$, and empty otherwise. This is unambiguous because such $u$ agree on $T$. The definition is pinned by $L$ and equivariant: postcomposition by a unit preserves and reflects the existence condition and transports the selected extension. Give the profile empty present extension at $R$. Its transport along $e$ is exactly $y$, at every further arrow. The same construction applies to truth values.

Now suppose a property $F$ of any type has a possible instance. An instance at the identity already supplies a witness. For an instance $y$ at $a$, replace $a$ by an onto entrance $e$ agreeing on a pin for $F$. Then $F[e]=F[a]$, and $y=ex$ for some root entity $x$. Thus $Fx$ is possible. This is the dual Barcan formulation, for arbitrary admitted properties; complementation gives the displayed Barcan formula.

### A non-self atom at the successor

At $B$ let $p$ consist of the arrows defined at zero and sending zero to a strictly positive value. This proposition is pinned by zero and invariant under units. Its arrows form a single orbit under postcomposition by units: the isomorphism between their image rays extends to an automorphism of $H$ by interpolating between zero and their positive lower endpoints. Consequently every admitted proposition either contains this orbit or misses it. Thus $p$ is an atom.

Take $a(x)=x+1$. The transport $ap$ is true and contains both the identity and $a$. The proposition of being defined at zero and sending it to zero is admitted and distinguishes those arrows. Intersecting with it gives a proper nonempty part of $ap$. Hence $p$ is not a self-atom. Since $B$ is reached from $R$, necessary self-atomicity fails at $R$.

## 2. Countably pinned translations and absorbing exits

Let $I=\omega_1$ and $G=2^I$ with coordinatewise addition modulo two. The objects are $R,B$. Root loops are $G$, and the endomorphisms of $B$ are $A=\{1,k\}$ with $k^2=k$. The entrances are $(s,a)$ for $s\in G$, $a\in A$, with

$$(s,a)g=(s,a),\qquad b(s,a)=(s,ba).$$

There are no return arrows. These equations are associative and respect the two identities.

Use full domains at $B$. At $R$ admit every relational profile for which there is a countable $J\subset I$ such that the loop extension depends only on $g|J$, and the entrance extension depends only on $(s|J,a)$. There is no equivariance requirement. Translation preserves pins, leaves entrance profiles unchanged, and has inverse translation. Entrance transports land in full domains. Agreement on the relevant coordinates gives identical transported entities, by the composition equations. Consequently the union of the parameter pins pins the denotation of each abstraction: its extension is computed at the common target from identical transported parameters, ranging over that target's entire argument domains. Application, the logical operations and quantification obey the same verification. Singleton identity tests are admitted by the pins of their parameters. This establishes term closure and literal identity at every type.

### Countable completeness

At either object **every external subset of a present argument domain** is available as a present extension: at the root use the same extension at all loops and empty entrance extensions, and at $B$ use fullness. This observation also applies to higher types and to tuple domains. In particular the standard Frege numerals form an admitted present inductive set at each type. The zero numeral belongs to it and the successor operation takes each standard numeral to the next. The inductive definition of the finite cardinalities therefore admits no nonstandard finite cardinalities here. Equivalently, the usual external iteration from zero supplies the countable inductive set bounding the internal finite cardinalities. Hence an internal injection into the finite cardinalities, for any reference type, makes the present extension of the injected property externally at most countable.

For such a property $X$ of relations, form a profile by taking, at every outgoing arrow, the union of the extensions there of the **present members** of $X$. At $R$ this is pinned by the countable union of their countable pins; at $B$ it is admitted by fullness. Empty unions are allowed. Pointwise inclusion shows that this profile is below precisely the common upper bounds of those members, giving the required LUB. This argument works at every relational type and both objects, establishing the necessary schema.

### Atomlessness and failure of necessary self-atomicity

A possible root proposition has a nonempty loop part or a nonempty entrance part. Choose a coordinate outside its countable pin. In the occupied part, intersect with the test that this coordinate is one, taking the other part empty. This test is admitted, and changing the fresh coordinate preserves membership in the original proposition. The intersection is therefore nonempty and strictly smaller. This proves atomlessness at the root.

At $B$ the singleton $\{k\}$ is an atom. Its transport along $k$ is the whole two-arrow set, since both arrows postcomposed with $k$ give $k$. That transport is true and is split by the admitted singleton $\{k\}$. Thus the atom is not a self-atom, as in the full idempotent monoid calculation. Every entrance reaches this object, so necessary self-atomicity fails at the root.
