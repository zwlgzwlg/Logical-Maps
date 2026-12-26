# Two nonselection models over a Maximalist point

Use the public model [Partial class isomorphisms with a Cantor family of pinned-substitution entrances](partial-class-isomorphisms-with-atomless-maximalist-exits.html). Write $N$ for its intensional algebra with evaluation, including the interpretations of the fixed signature. We use its signature Possibility+ and its individual domain. An algebra coordinate below always specifies a whole entity, not merely its current extension.

## Isolated enlargement coordinates

First prepend a single isolated point to $N$. Keep its individuals; at each relational type take an arbitrary extension on the new argument domains and an independent entity of the corresponding type of $N$. Application, abstraction and quantification use the full current domains at the isolated point and the old operations at the projection. Equality here is literal equality, and at the projection is old equality. Necessary coextension is consequently equality. Boolean operations are componentwise. This is the one-point absorbing-projection construction, with no nonidentity core transports. Give relational names empty current extensions and their specified projections.

Call this evaluated algebra $M_0$. It has a proposition $a$ with true current value and bottom projection. Thus $a$ is true and $a\le q$ for every currently true $q$. This isolation property will be important even for identities that are only contingently false.

Let $M_{j+1}$ be a nonprincipal ultrapower of $M_j$ over the natural numbers, with diagonal embedding $d_j$. Take the many-sorted structure including evaluation, $a$, and the operations interpreting terms with parameters. Write $d_{kl}$ for the composite embeddings. Elementarity preserves isolation and the interpretation laws. In particular, if a relation in $M_j$ has infinitely many current tuples, its diagonal image contains a current tuple outside the diagonal range, by taking a sequence of distinct tuples.

## Disjoint blocks and marked paths

Partition a countable site set $I$ into countably many infinite classes. An arrow $s$ consists of pairwise disjoint finite blocks $B_s(i)$, possibly empty, and a partial injection $m_s$ with $m_s(i)\in B_s(i)$ whenever defined. A permutation of classes carries each input class to the class containing its output blocks. Require the main range to be cofinite in each output class. A block may be nonempty with no main site.

Composition is

$$B_{hs}(i)=\bigcup_{j\in B_s(i)}B_h(j),\qquad m_{hs}=m_h\circ m_s.$$

In particular, death of a main path does not discard surviving secondary paths. Both laws are associative, and the composite main range is cofinite classwise: beyond the omissions of $m_h$, only images of the finitely many omissions of $m_s$ in the relevant class can be missing. The identity has marked singleton blocks. Use the class automorphisms as units.

At every finite injective string $v$ of sites, including the empty string, assign a coordinate in $M_{|v|}$. A section with finite pin $A$ satisfies

$$b_v=d_{k,|v|}b_{v|k},$$

where $k$ is the greatest length of an initial segment contained in $A$. Individuals are the individuals of $M_0$ with default diagonal sections, fixed by the arrows.

Inductively, a relation consists of such a section and a table of extensions $E_s$ on the constructed argument domains. Require a common finite pin $A$: the table depends only on the blocks and markings on $A$, and $E_{us}=uE_s$ for every unit $u$, acting componentwise on arguments. The two coordinates are otherwise independent.

Transport by $s$ shifts the table to $h\mapsto E_{hs}$. At string $v$ pull back the longest initial segment in the range of $m_s$ by its inverse, read the section at that string, and embed to depth $|v|$. This transport composes, since inverse main paths stop at their first failure. A new pin is $\bigcup_{i\in A}B_s(i)$. Indeed, the section needs only the initial segment with inverse values in $A$, since subsequent values are default. Thus agreement of arrows on a pin gives equality of transported entities, not just current coextension.

Here are the interpretation checks. At arrow $s$ an abstraction has the extension obtained by evaluating its matrix on all current arguments with the parameters transported by $s$. At $v$ use the corresponding abstraction of $M_{|v|}$ on the parameter sections. The union of the parameter pins works: the preceding transport observation gives table dependence, change of variables by units gives equivariance, and elementarity gives the default rule. These checks apply also to quantification over the entire respective domains. Application reads the table or uses coordinate application; partial application uses the transported supplied arguments in each remaining table. Identity at $s$ is equality of transported entities and at $v$ is coordinate identity. These clauses commute with transport, including stopped main paths, by elementarity. Necessary coextension detects exactly equality of all table entries and all coordinate entities. Boolean order is inclusion at all arrows and coordinate order at every string. This verifies the action-profile interpretation of C without requiring surjective transports. Relational names have empty core tables and default sections from $M_0$; individual names retain their values.

Evaluate at the identity. The empty-string projection followed by the projection to $N$ preserves the named interpretations and individual parameters. Hence every required pure possibility is nonbottom. Further, if a closed signature identity is not provable, its negation is consistent and is possible in $N$ by signature Possibility+. The two old entities differ, so their new entities differ literally. This proves both maximalist assertions.

## Common pins and finite images

We use the disjointness test for weak inextensibility: a test necessarily missing each present tuple cannot possibly overlap the relation. Weak persistence gives necessary membership of each present tuple. For the converse rigidity checks below we use exact image tables and finite disjunctions of tuple identities. Such descriptions give persistence and the full inextensibility test: any test holding necessarily of every present tuple holds throughout the relation, by image inclusion at arrows and finite disjunction elimination at coordinates. The argument also works with a propositional bound on the test, by adjoining its negation to the test. The descriptions will persist under transport.

Let $F$ be weakly inextensible, pinned by $A$, with present extension $D$. **Every component of every tuple of $D$ has pin $A$.** To see this, take sites $i,j$ of one class outside $A$. Choose an arrow fixing $A$ in marked singleton blocks, with $i,j$ secondary sites of one block at a fresh input $b$. Complete the main map by a classwise bijection onto the complement of $\{i,j\}$ respecting the prescribed fixed sites. At this arrow $F$ is unchanged.

Use the test with bottom section whose table at $s$ detects tuples moved by some interchange of two secondary sites of $B_s(b)$. It is equivariant and pinned by $b$. Every transported tuple misses it, since each such interchange fixes $s$ by left composition. Thus no tuple in $D$ is moved by the interchange of $i,j$.

For a component with pin $B$, these interchanges supply a second pin $B'$ disjoint from $B$ outside $A$. Two pins can be intersected: for tables, given arrows agreeing on the intersection, compare each with an arrow agreeing on $B$ and killing $B'\setminus B$. The intermediate arrows agree on $B'$. These finite prescriptions extend by completing the main maps classwise; if the intersection does not constrain a class permutation, the killed blocks impose no constraint on it. For sections the two default rules give the intersection rule directly. Enlarging the resulting pin to $A$ proves the claim.

Suppose now that $F$ is also weakly persistent. Write $D_v$ for the set of coordinate images of $D$. Each belongs to the current extension of $F_v$. **Each $D_v$ is finite.** Otherwise choose $i$ outside $A$ and $v$, and put $k=|v|$. At $vi$ the relation is $d_kF_v$, and all images of present tuples are diagonal by the common-pin result. Choose a nondiagonal tuple $z$ in the current extension of $d_kF_v$. Use at $vi$ the test

$$a\land(\bar x=z),$$

with $a$ the isolating proposition of $M_{k+1}$. It necessarily misses every diagonal tuple: the inequality to each such tuple is currently true, hence entailed by $a$. Give the test empty core tables, bottom outside the subtree of $vi$, and default embeddings below $vi$. This is admitted with the sites of $vi$ as pin. Below $vi$ the present tuples continue diagonally, so elementarity preserves the necessary exclusions. The test nevertheless overlaps $F$ at $vi$, contradicting weak inextensibility. The coordinate quantifier here ranges over all tuples of the enlargement, not just images of core tuples.

## Lifting subfamilies and taking powers

For any $B\subseteq D$ form $J(B)$ with table $sB$ at $s$ and section

$$J(B)_v=\bigvee_{z\in B_v}(\bar x=z).$$

The common pin gives table dependence and equivariance; finiteness gives actual coordinate entities, and the default rule follows by embedding the finite disjunctions. Transport gives $sJ(B)=J(sB)$ by the section pullback law. Thus these are rigid by the image and finite-disjunction checks above, including after transport. We have $F=J(D)$: persistence gives one inclusion, and the complement of $J(D)$ is a necessarily missing test for the other. The same reasoning applies to any weakly rigid relation at the core.

Let $R$ denote either rigidity predicate, and suppose $R(F)$. At any arrow $s$, the current extension of the power property in question is exactly

$$\{sJ(B):B\subseteq D\}.$$

Indeed each listed relation qualifies. Conversely a qualifying relation has extension $C\subseteq sD$ and equals $J(C)$ by the preceding result. Take $B=\{d\in D:sd\in C\}$.

At a string $v$, the power property is literally the finite disjunction of identities to the subdisjunctions of $J(D)_v$. For clarity, the finite-list calculation is internal to C: a weakly rigid subrelation of a finite disjunction of tuple identities equals the disjunction of the entries presently satisfying it. Persistence gives inclusion in the subrelation, and the complement of the chosen disjunction gives the reverse inclusion by inextensibility. Conversely every subdisjunction is rigid. This argument holds necessarily, with arbitrary list parameters, and so gives equality of entities, not merely current coextension. It needs no necessary distinctness of entries. Every sublist image is realized by some $B\subseteq D$ by taking its inverse image under coordinate projection.

Consequently the power property itself has the exact image and finite-coordinate descriptions for its present extension. They persist under transport, and hence give rigidity, in particular the required weak rigidity in the weak case. This covers nullary relations as well, using the empty tuple and the empty disjunction.

## Failure of selection in the block model

For each site $i$ let $p_i$ be the scalar with bottom section testing whether $m_s(i)$ is defined. These scalars are distinct, as single inputs can be killed. If a transversal has pin $A$, choose a class $L$ disjoint from $A$. The extension $\{p_i:i\in L\}$ is available: pin a site $b\in L$, take bottom section, and at $s$ use all the codes of the class of $m_s(b)$ when defined, otherwise the empty extension.

Its selected representative must be fixed by every unit fixing $A$ pointwise and preserving $L$ setwise. Within-class permutations therefore move any additional finite pin off itself outside $A$. Pin intersection makes $A$ a pin of the representative. But a permutation exchanging $L$ with another fresh class fixes $A$ and changes the extension. This contradicts literal uniqueness.

## A Cantor vicinity

For the second model use $K=2^{\mathbb N}$. Let $G$ consist of permutations of a finite initial prefix, followed on the remaining tail by addition of a fixed binary sequence modulo two, uniformly in the prefix. Let $G_n$ act diagonally by $G$ on the tails after the first $n$ bits, fixing those bits. These are decreasing groups. Each $g\in G$ normalizes every sufficiently deep $G_m$: at such a level it permutes prefixes and translates all tails alike. Each $G_n$ is transitive on every length-$n$ cylinder.

Keep the individuals of $N$, fixed by the groups. A relation has an independent $N$-entity and a table $E_w$ on the current arguments satisfying $E_{gw}=gE_w$ for all $g\in G_n$ for some $n$. The group acts by moving worlds and arguments together, fixing the old coordinate. Inductively this is a genuine action on the admitted domains: conjugation by any group element preserves sufficiently deep supporting groups. Every fixed tuple's membership fibre is clopen, by taking a common support of the tuple and table and using cylinder transitivity.

Core transports are identities, with the common absorbing projection to $N$. Abstraction and quantification are equivariant under a common parameter support, by bijective change of bound variables on the whole domains. Thus their fibres too are clopen, without any closure assumption about infinite intersections. At the projection use the old operations. Application is pointwise, identity throughout the core is literal equality, and necessary coextension detects the table and old entity exactly. These clauses verify C as before. Names project to their old values with empty relational core tables. The same projection argument gives both maximalist assertions.

Evaluate at $x=000\ldots$. The scalar with full core and bottom projection witnesses Vicinity: every truth at $x$ is possible at every core point, since the accessible proposition algebra is the same throughout the core.

For Transversal restrict the action to the finite prefix permutations of the
[diagonal tail argument](supported-diagonal-tail-permutations.html). Its $K_n$
lies in $G_n$, so the same levels support all the required entities. The core
traces include every Cantor clopen with bottom projection. For a bit flip $g$
the table testing the trace at $g(w)$ on input $p$ at world $w$ also has bottom
projection. It is supported even in the larger group, since each $G_m$ beyond
that bit acts identically on the tails in the two exchanged cylinders. Thus
Transversal fails at $x$.
