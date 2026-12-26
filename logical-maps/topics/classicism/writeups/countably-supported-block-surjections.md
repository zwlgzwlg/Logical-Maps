# Small algebras, support and modal separation

We give three constructions. All cardinal calculations are in ZFC. The labels used to control transport in the first construction are not individuals.

## 1. Countably supported block surjections

Let $L$ be a disjoint union of $\aleph_1$ blocks of each positive finite size. At the principal object take as endomorphisms all surjections $h:L\to L$ sending each block into a block. Take as symmetries the block automorphisms, and as pins the countable unions of blocks. Any countable partial prescription respecting blocks extends to an endomorphism: complete the prescribed source blocks and use spare singleton blocks to cover the target. There are also countably many separate full one-world exits, with one arrow to each exit and no arrows back. Composition with an endomorphism leaves an exit arrow unchanged.

Individuals form a constant singleton. At relational type, take profiles of extensions on the principal arrows, together with arbitrary whole entities at the exits. A principal profile $F$ must satisfy

$$F_{\pi h}=\pi[F_h],\qquad F_h=F_k\quad\text{if }h|S=k|S$$

for every symmetry $\pi$ and some pin $S$. Transport is by precomposition, $(hF)_g=F_{gh}$, leaving exit coordinates unchanged; exit transport is projection. The action on tuples is componentwise. These clauses are recursive on argument types. A transported pin is contained in the block closure of its image.

Here and below, profiles are for fully applied relations, with the empty argument tuple allowed. Abstraction at an arrow takes the body extension on **all** tuples there, using the transported parameters. Equivariance follows by changing variables by the target automorphism, and the union of the parameter pins pins the result. Application takes the corresponding slice. These operations commute with transport, including projection to exits, giving substitution and the lambda identities. Current extensions invariant under the pointwise stabilizer of a pin $S$ are available: at $h$ use $\pi[D]$ if $h|S=\pi|S$ for an automorphism $\pi$, and the empty extension otherwise. This is well defined by invariance. In particular singletons separate unequal entities. Quantifiers are classical at each object. Thus the higher-order rules hold, and logical equivalences give identical abstracts by agreement at every arrow and tuple, verifying C. Names have the interpretations specified above.

### Barcan and Boolean Completeness

Transport along $h$ is onto at every type. For a target profile pinned by $T$, choose a section $s$ of $h$ on $T$. At a source arrow $k$ use the target profile's row at any endomorphism extending $ks|T$, or the empty row if none exists. This is independent of the extension, equivariant, and pinned by the block closure of $s[T]$. Copy the exit coordinates. At $k=gh$ it gives exactly the row at $g$. Exit projections are onto as well. This proves necessary relational Barcan.

We give the hull argument for completeness explicitly. For the current extension $D$ of a property of relations, choose a pin $M$ of that property. Then $D$ is invariant under symmetries fixing $M$. Put $U_h=\bigcup_{F\in D}F_h$. Define the proposed join by

$$J_h=\bigcup_{k|M=h|M}U_k,$$

and take the pointwise union at each exit. This is equivariant and pinned by $M$. Suppose $G$ is any upper bound, pinned by $N\supseteq M$. If $x\in U_k$ with $k|M=h|M$, choose $F\in D$ witnessing this and a pin $P$ of $F$. Move $P\setminus M$ off $N$ by a block automorphism $\pi$ fixing $M$. Prescribe $j=h$ on $N$ and $j\pi=k$ on $P$. The prescriptions respect blocks and agree on the overlap. Then $\pi F\in D$, and

$$x\in(\pi F)_j=F_{j\pi}\subseteq G_j=G_h.$$

Thus $J$ is the least upper bound. Complements give greatest lower bounds, including at the empty family. The same argument applies at the recurrent object after every move, and the exits are full and finite at each type. This proves necessary Boolean Completeness at every relational type.

### The smallness calculation

We use the singleton ordinal bound from *Priority profiles with finite terminals*, spelling out its applicability. At type $\rho=(eet)(et)t$ consider the finite set of uniform truth tables on the two current bits for the order and field on the singleton. Use the same table at every arrow. These entities exist by the profile clauses. Zero and successor preserve these tables: well-orderhood and restriction to a strict initial segment use only the two bits, with both subsets of the singleton available. A rigid family currently contained in this finite set is exactly the finite disjunction of the haecceities of its current members. Persistence gives one inclusion and weak inextensibility, testing against that disjunction, gives the other. Consequently the limit constructor also uses a uniform table. The set of tables is invariant, so an admitted inductive predicate bounds $H$ by a finite set.

Every countable set of entities has a common pin. Consequently every subset of such a set is an available current extension, as is every graph on countably many such parameters. In particular an infinite carrier contains an admitted countably infinite $Y$, strictly above $H$. Any admitted $A\subseteq Y$ strictly smaller than $Y$ is finite, since a bijection in the infinite case would have a common pin. Code its power on a finite subset of $Y$ by the membership graph. Equivalently, the graph assigning presentations to their codes is invariant under the stabilizer of the finitely many members and codes: the assignment depends only on current extension on $A$. This covers nonrigid presentations too. Thus $Y$ is power-closed.

Every qualifying algebra is therefore finite. For $k$ atoms take the proposition with empty principal profile and exactly $k$ true exit bits. Its interval is exactly the powerset of those exits. The finite order-isomorphism graph is available, also for the trivial algebra using bottom. This proves Mathematical Possibilism.

### Vicinity and the two hats

For a true proposition pinned by $S$, collapse two distinct labels in a block outside $S$ while fixing $S$. The true proposition testing that these two labels have distinct images, with false exit bits, becomes bottom. Thus Vicinity fails.

Fix a singleton block $\{a\}$. Let $q$ test that the block of $h(a)$ has size one, with false exit bits. Let $p$ have the same principal test but true exit bits. Both are true. If $p$ fails at $h$, let $B$ be the nonsingleton block containing $h(a)$. At that object use a fresh true proposition $v$ testing injectivity on $B$, with false exit bits. Whenever $q$ holds at $gh$, the map $g$ collapses $B$, so $gv$ is bottom. Hence $\Box(\Diamond v\to\neg hq)$ holds, including at exits. This proves $\Box_{\ne}\neg hq$. We have proved $\Box(\Diamond_{\ne}q\to p)$, so $p$ is two-hat necessary.

For any true $x$, enlarge its pin $S$ to contain $a$. Map $a$ into a fresh larger block, fixing the other points of $S$, and extend to $h$. There is an endomorphism $g$ with $gh$ fixing $S$: prescribe the fresh block back into $\{a\}$ and fix the remaining prescribed blocks. Thus $hx$ is possible whereas $p$ fails at $h$. No $x$ witnesses ND-necessity of $p$.

## 2. Erasure profiles with Boolean coordinates

Put $\kappa=\beth_\omega$. Take one representative of each isomorphism class of nontrivial complete Boolean algebras of size at most $\kappa$. This is a set. Individuals are constantly $\mathbb N$.

For each representative $A$ use a Boolean coordinate with propositional domain $A$ and, recursively, all functions from the product of argument domains into $A$ at relational types. Logical operations are Boolean operations, quantifiers are meets and joins, and abstraction is ordinary function formation. Leibniz equality is crisp literal equality, since characteristic functions distinguish different arguments. These coordinates validate the higher-order rules: substitution and the lambda identities are functional, and the quantifier rules use distribution of finite meets over arbitrary joins and its dual. Logical equivalence gives equality of functions. In particular a box, defined by equality to top, is crisp there. We use whole Boolean denotations, not truth at a selected ultrafilter.

### The root and term interpretation

Use words on letters $C_i,H_n$ for natural $i,n$. A raw profile gives a subset of the root argument product at each word. Write $f_w(u)=f(wu)$. Require at each residual $f_w$ that $(f_w)_{C_i}=f_w$ for all sufficiently large $i$. Identify profiles agreeing on a prefix-closed tree containing the empty word and retaining at each node every $C_i$ and cofinitely many $H_n$. An entity consists of this class and an arbitrary whole denotation in each Boolean coordinate. Read the current extension at the empty word. Constant profiles give every current extension.

For clarity, shifts here are on raw representatives, not maps asserted to be well defined on classes. At a word evaluate the current rule of a term on the shifted parameter classes, with their Boolean coordinates unchanged. Abstraction takes the body extension on all root arguments there. At a residual, the finitely many parameter cutoffs have a common maximum, so the resulting profile obeys the raw law. Equivalent parameters have identical shifted classes on a common retained tree, by finite intersection and continuation; this works simultaneously for all arguments of an abstraction. In the extra coordinates evaluate independently in the indicated Boolean structures. Concatenation verifies substitution on raw environments and hence on classes, and application and abstraction give the lambda identities. Classical current quantification and singleton tests give the higher-order rules at the root. Logical equivalence gives agreement at every shifted assignment and in every Boolean coordinate, so equivalent abstracts are identical. This verifies C by the broad-tree interpretation, as in *Priority profiles with finite terminals*. Necessity requires agreement with top on a retained tree and equality to top in every extra coordinate.

### Infinity and the ordinal bound

At the root current fullness gives the ordinary finite-extension interpretation of the Frege induction: the standard numerals form an admitted inductive set, and zero and successor count the indicated finite extensions. This holds at every shifted root evaluation.

In a Boolean coordinate write $d_n(F)$ for the Boolean truth value that $F$ has exactly $n$ individuals, using the ordinary finite formula with $n$ distinct witnesses exhausting $F$. An admitted predicate on cardinalities is

$$J(Z)=\bigwedge_F\left(ZF\to\bigvee_{n<\omega}d_n(F)\right).$$

It contains zero and is inductive: removing a witnessed member in the successor clause and then restoring it takes the $n$-member test to the $(n+1)$-member test. Distribution of meets with a fixed Boolean value over joins gives this implication also for the displayed disjunction and existential witnesses. Thus every finite cardinality satisfies $J$ to the extent that it is finite. All $d_n$ of the universal extension are zero, since the individuals include $n+1$ distinct standard individuals. Infinity therefore has value top in every coordinate, proving necessary Infinity at the root.

Let $W$ consist of the denotations generated by zero, successor, and limits on finite disjunctions of haecceities of previously generated members. It is countable, and its members have representatives fixed by every shift: the constructors are closed terms with the previously generated denotations as parameters. We claim every rigid family $F$ currently contained in $W$ is finite.

Otherwise choose distinct current members $b_j$ and distinct increasing indices $n_j$ such that $b_j\in F(H_{n_j})$. This is possible by persistence of each fixed member and cofinite retention. Make a tester with top Boolean coordinates, full at the empty word, omitting just $b_j$ when the first entrance letter is $H_{n_j}$ and no second entrance has occurred, and full otherwise. It ignores all $C_i$, so obeys the raw law. Each current member of $F$ passes necessarily: its representative is fixed, and at most one entrance need be pruned at each node before the first entrance. But $F$ does not entail the tester, since infinitely many immediate entrances witness failure. This contradicts weak inextensibility.

As in the singleton calculation, a finite rigid family equals the disjunction of its members' haecceities. Thus $W$ is closed under all required rigid limits. Current fullness admits it as an inductive extension, so $H$ is at most countable.

### Realizing the algebras and failing Vicinity

Any carrier of size at least $\kappa$ contains a subset $Y$ of size $\kappa$, strictly above $H$. For $A\subseteq Y$ of smaller size, $2^{|A|}<\kappa$ by the strong-limit property of $\beth_\omega$. Choose that many codes inside $Y$ and use the full membership graph, assigning one code per current extension. All comparisons and graphs are available by current fullness. Hence $Y$ is power-closed. The qualifying algebras have size below $\kappa$ and are ordinary complete algebras, since all current subcollections are admitted. The proposition bottom on the word profile and in all but the corresponding Boolean coordinate, and top there, has precisely that algebra as its interval. Bottom handles the trivial case. The isomorphism graph is admitted.

Finally any true profile is fixed by some $C_i$. The proposition testing that no $C_i$ has occurred, with all Boolean coordinates bottom, is admitted and true but becomes bottom after that compulsory letter. This defeats every proposed vicinity witness.

## 3. A directed fork

Take a root with two incomparable successors, both below every member of a common ascending chain of order type $\omega$. Use all reflexive and transitive arrows. Individuals are a singleton, and at each object relational entities are arbitrary families of extensions over its future cone, transported by restriction. This recursive full interpretation has all current extensions, separates literal entities by singleton predicates, and interprets abstraction on every future tuple. Restriction commutes with term evaluation; the lambda identities and logical equivalence hold pointwise, giving C.

The uniform singleton-table argument of Section 1 applies unchanged. Current fullness now makes every infinite carrier non-small by a countably infinite subset. Every finite Boolean algebra is realized by restricting propositions to a finite set of worlds of the required number of atoms, with the isomorphism graph available at the root.

Directedness gives $\Diamond\Box p\to\Box\Diamond p$ for every proposition, since any two future worlds have a common upper bound. Taking the two propositions supported respectively on the future cones of the incomparable successors refutes both disjuncts of .3 at the root. Thus Mathematical Possibilism and .2 do not imply .3.
