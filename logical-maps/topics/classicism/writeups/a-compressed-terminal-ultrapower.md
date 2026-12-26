# Ultrapower countermodels for Arithmetic Necessitism

The common mechanism is that a numerical predicate can acquire all the internal numbers of an elementary successor although its old instances transport only to diagonal numbers. The constructions differ in how much freedom they give to tests of this discrepancy.

## Conventions

Fix a nonprincipal ultrafilter $U$ on $\omega$. Start with $M=H_\theta$ for a sufficiently large regular successor cardinal $\theta$, above the bounds obtained by iterating powersets and the required record constructions through the finite types, including the signature and indexing sets. All constructions in elementary successors are internal, with the distinguished data carried along by the embeddings. This requires no external well-foundedness of ultrapowers.

Write $A_\tau$ for the product of the argument domains of a relational type $\tau$, with the singleton empty-tuple domain for $t$. Construct domains in increasing type order. Application reads the current extension, identity is equality of whole values, and quantifiers range over the specified local domains. We use the action interpretation of C: abstraction must commute with all transports, and unequal relational values must be distinguished by an application somewhere in the cone. Consequently the whole order compares extensions throughout the cone. Where necessary take points to be finite histories, so that constants at descendants are the transported initial constants.

## Terminal compression, with and without substitutions

We give two versions simultaneously. In the plain version the substitution monoid and permutation group are trivial. In the atomless version let $I$ be countably infinite, partitioned into two infinite colours, let $D=I^I$ under composition, and let $G$ be the group of colour-preserving permutations. Use the corresponding internal objects at elementary successors.

A local table $F$ assigns a tuple set $F(m)$ to each $m\in D$. Require dependence only on $m|S$ for some finite $S\subseteq I$, and require

$$F(pm)=p[F(m)]\qquad(p\in G),$$

where the action on tuples is the already constructed action on arguments. The current entry is at the identity. Substitution by $m$ acts by $(R_m F)(n)=F(nm)$. This preserves both table conditions, with support $m[S]$. Individuals are natural numbers with trivial substitution action. In the plain version these tables are just arbitrary internal tuple sets.

Let $D^0_\tau$ be the hierarchy of local tables alone in $M$. Put $N=\operatorname{Ult}(M,U)$, with embedding $j$. At $c$ use this hierarchy in $N$, with individuals $\omega^N$. At $b$, in $M$, use pairs $(F,B)$ of a local table on the middle argument domains and an internal ultrapower value $B$ of the terminal type. In the substitution version require $B$ to have a support contained in $jS$ for some finite ground $S$. This is an internal restriction on representatives by Łoś. Act on the tag by $R_{j(m)}$.

At $a$ use triples $(Q,V,W)$ of an initial local table, a middle local table and a ground terminal value in $D^0_\tau$, acting componentwise. The entrances are

$$h(Q,V,W)=(V,jW),\qquad \ell(F,B)=B.$$

On individuals $h$ is identity and $\ell$ is diagonal. Include all substitutions, entrances and composites. The entrance maps intertwine substitutions, with $j$ applied to the substitution at the terminal entrance. In particular every path has the interpretation given by these maps; terminal post-substitutions need not be diagonal. Individual constants are zero and relational constants are top.

For abstraction, form the local table of extensions obtained by evaluating on the substituted parameters at each $m$. Finite dependence follows from the union of parameter supports, including the ground supports for middle tags. Equivariance follows because a colour-preserving permutation is invertible, preserves current applications under simultaneous transport, and leaves the accessible cone unchanged up to precomposition. This proves the table conditions by induction, including for quantified and modal formulas.

At $b$ the abstraction tag is the terminal abstraction on the returned parameters, computed on representatives by Łoś. Its support is contained in the union of their terminal supports. At $a$ use the initial table, the middle table computed on the entrance parameters, and the terminal abstraction in $M$ on the ground terminal parameters. Elementarity identifies the image of the latter with the entire required terminal abstraction, including its values on new arguments. These are internal evaluators: boxes quantify over the substitution monoids at the relevant stages, using Łoś for terminal truth. The table shift law and entrance prescriptions prove transport of whole abstractions, also for partial application. Disagreements are observed at the appropriate stage and substitution, using injectivity of $j$ on ground terminal values. This verifies C.

### Initial completeness

At $a$ the order is coordinatewise table inclusion, by separation and elementarity. In the plain version take coordinatewise intersections of the admitted family. In the substitution version let $X$ be its defining predicate, with finite support $S$. Its actual family $E$ is invariant under $G$ fixing $S$ pointwise. For each of the three coordinates write $F_x$ for that table of $x$. Define the candidate meet table by

$$Y(m)=\bigcap_{x\in E}\ \bigcap_{m'|S=m|S}F_x(m').$$

It has support $S$ and target equivariance, and is a lower bound. To prove greatestness, let $z$ be any lower bound, with coordinate table $Z$ supported by $C$. Fix $x\in E$ with coordinate support $B$, and $m'$ agreeing with $m$ on $S$. Choose $p\in G$ fixing $S$ and moving $B\setminus S$ off $C\cup S$. Then $R_p x\in E$. Choose $n$ agreeing with $m$ on $C$ and satisfying $np|B=m'|B$; the prescriptions agree on overlaps. Thus

$$Z(m)=Z(n)\subseteq F_x(np)=F_x(m').$$

All families and operations here are internal to $M$. Applying this argument in each coordinate gives Boolean Completeness at every relational type.

### The two modal verdicts

In the plain version the middle order is the product of a powerset and the internal terminal powerset, and the terminal order is itself a powerset internally. A singleton in a nonempty coordinate, with bottom elsewhere, witnesses atomicity at every stage. Grz holds throughout by taking the last point of the remaining finite chain where the proposition is true.

In the substitution version consider a nonzero scalar coordinate. Its truth table is nonempty and depends on finitely many source indices. Intersect it with the test that a fresh index is sent into the first colour. Both this part and the complementary part are nonempty by changing the fresh image alone. The test satisfies target equivariance. For a middle terminal tag choose a fresh diagonal index outside its ground support bound; the split still satisfies the tag restriction. Use bottom in other coordinates. This gives a proper nonzero part at every stage, proving necessary Atomlessness.

## Free-word loops and stationary germs

Let $L$ be the free monoid on an infinite alphabet large enough to index all the signature instances below. At each set structure $K$ take singleton individuals and relational records

$$ (A,B)\in\mathcal P(A_\tau)^L\times\big(\mathcal P(A_\tau)^\omega/U\big)^L.$$

The current extension is $A(1)$. A loop $v$ takes both tables to their residuals at $v$, using entries at $vw$ for argument $w$. There is a strict entrance to $K'=\operatorname{Ult}(K,U)$; write $j$ for its embedding. If $B(1)=[f]_U$, its image record has constant first table with entry $[f]_U$ interpreted as a tuple set in $K'$, and constant second table with entry $j(B(1))$. Include all composites. Subsequent loops fix a strict image, and subsequent strict entrances evaluate the unchanged transported germ at a fresh index.

Here are details ensuring closure even for iterated entrances. In $K$, specialize a parameter at word $v$ and index $i$ to the record with constant tables $f_v(i)$ and $B(v)$, where $[f_v]=B(v)$. A box requires truth at every loop and, for every $v$, truth on the specialized parameters for $U$-many $i$. For abstraction use the full extensions at the loops and the germs of the extensions on the specialized parameters. These are uniform internal definitions by syntactic recursion. Representative choices agree on a large set. Specializing already specialized parameters at any word and index $k$ simply specializes the original selected germs at $k$, independently of $i$. Thus the abstraction germ on specialized parameters is precisely the constant table of the original selected abstraction germ. Łoś proves transport of both coordinates, including on all new tuples. The same specialization identity shows that the box clause persists after a strict entrance; loop persistence follows by concatenation. Hence the clause covers all composites as well as the present point. Unequal tables are separated at a loop or a loop followed by an entrance.

The whole order is coordinatewise. Each scalar germ is just a bit, so the scalar algebra is internally the powerset of two copies of $L$. Every admitted family has its meet and join, necessarily. In particular every instance of necessary Countable Boolean Completeness holds. A nonzero relational entry has a singleton part, using internal ultrapower singletons in germ entries, giving necessary Atomicity.

For each pure formula and matching tuple of distinct signature constants for which the universal closure is false in $M$, choose a falsifying tuple and reserve a separate first letter. On that letter's cone give each indicated constant the two tables of its chosen witness, by prefix splicing. Fill unused entries arbitrarily. This is a simultaneous internal specification, since the signature and all choices fit in $M$. At the reserved loop the transported tuple literally equals the witness tuple. Conversely a true pure universal closure remains true at every stage by uniformity of the evaluator and elementarity, hence holds on the transported constants. This proves Logical Necessity. For disjoint tuples, individually possible pure substitutions have individually satisfiable open formulas in $M$ by the same equivalence. Combine their witnesses and apply the equivalence to the joint formula. This gives Modal Freedom.

## Surjective stopping-tree transport

Use singleton individuals and top relational constants. A stopping tree $T$ is an internal well-founded tree of finite sequences of naturals, with all natural-number children at each nonleaf. Include the one-leaf tree. Its leaves carry the ultrafilter $U_T$ obtained by iterating $U$ up the tree. Grafting trees $T_s$ at its leaves gives the ultrafilter sum of their filters over $U_T$, by well-founded recursion.

Use raw records $f:\omega^{<\omega}\to\mathcal P(A_\tau)$, identifying two records when their entries agree on $U_T$-many leaves for every stopping tree $T$. Read the empty entry currently and put $f_s(v)=f(s^\frown v)$. For every $T$ admit the arrow to $K_T=\operatorname{Ult}(K,U_T)$ taking the record class to

$$[s\mapsto [f_s]]_{U_T}.$$

If residual classes disagreed on a large set of leaves, internal choice of witnessing trees and grafting would contradict original agreement. Conversely choose representatives of a target family and splice them into the disjoint leaf cones. This proves surjectivity at every type. Include all finite composites.

Internally evaluate a box by requiring the smaller formula on residual parameters at almost all leaves of every $T$. Form an abstraction's raw entry at $s$ by evaluating on residual parameters and all local tuples. Residual agreement proves independence of representatives. Concatenation identifies the residual of an abstraction with the abstraction on residuals; Łoś gives whole-value transport. A further target tree is represented by a family of trees on the previous leaves, so the ultrafilter sum formula reduces any composite box failure to a grafted-tree failure. The one-leaf case includes present truth. Unequal classes have a witnessing tree and a separating tuple at its target. These arguments verify the action interpretation with full internal higher quantifiers.

Surjectivity of every composite proves Barcan for every type. Truth of each fixed closed signature sentence is a uniform first-order assertion in the set structure with its distinguished data. The constants are preserved and elementary embeddings preserve these assertions. Thus closed sentences have invariant truth, proving signature B and Modal Freedom.

## Numbers and the failure of rigidity

Use counting sort $e$ in both terminal constructions and $t$ in the other two. Each chosen sort is internally infinite throughout. For stopping trees the scalar records supported on distinct fixed lengths give infinitely many distinct nonzero values, witnessed by constant-height trees. For free words use the loop entries. Every internal finite size is realized by a current extension: ordinary arbitrary current tables suffice in the latter constructions, and in the substitution construction individuals have trivial action.

For each internal $n$ form the number $d_n$ testing current size $n$ of a property. In the terminal constructions use the size test in every table, with its diagonal terminal tag where appropriate. These tests require empty substitution support. For free words use constant loop tables and the germ of the same size test. For stopping trees use the constant raw record. Transport gives the corresponding test for the elementary image of $n$. The native zero and deletion definitions give $d_0$ and successor $d_n\mapsto d_{n+1}$ in every coordinate: deletion of one member reduces exactly that size by one. Separation gives literal identity. Distinct sizes are distinguished currently.

The internal orbit is an admitted current extension, using its substitution invariance where required. It is inductive, and internal induction puts it inside every admitted inductive extension. Thus it is exactly the canonical numerical extension. This proves the boxed Peano antecedent in each construction.

In the terminal constructions take at $b$ a tester with full local table and terminal tag excluding just $d_{[i\mapsto i]_U}$ at every substitution. This tag has empty support. All old numbers necessarily pass, but the transported numerical predicate contains the omitted terminal number. Weak inextensibility fails at $b$, refuting rigidity at $a$ because of its leading box.

For free words take a tester full at every loop, with at each word the germ of the extension excluding $d_i$ at index $i$. Every old number passes at every loop and almost every specialization, hence necessarily by the box calculation. The first strict entrance omits the new number of index $[i\mapsto i]_U$.

Finally, for stopping trees take the raw tester full except at one-letter nodes $(i)$, where it excludes $d_i$. For each old $d_n$ the only possible bad leaf is $(n)$, which is null whenever present. Yet the height-one entrance omits the number of index $[i\mapsto i]_U$. Surjectivity does not repair this: a preimage of that number need not be a current number. In both cases weak inextensibility already fails initially, completing the arithmetic counterexamples.
