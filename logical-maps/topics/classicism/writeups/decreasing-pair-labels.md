# Finite pins with decreasing pair labels

This ZFC construction adapts the [symmetric model of infinitely many infinite classes](symmetric-infinite-classes.html) and the Boolean Completeness argument of Cian Dorr's *Boolean Completeness does not imply Rigid Comprehension*.

There is one point with necessary Boolean Completeness and necessary Inextensible Comprehension at all relational types, and necessary Grz. Even Transversal at $e$ fails. The distinction is between the labels on a fixed finite pin, which can only decrease, and fresh cross labels in an amalgamation, which can start arbitrarily large.

## The labelled domain

Use a countable set $A$ with an equivalence relation $\sim$ and symmetric integer labels $d(x,y)$, zero on the diagonal and positive off it. Require
$$
 x\sim y \quad\Longleftrightarrow\quad d(x,y)\text{ is even}.
$$
There is no triangle condition. Require every permitted one-point extension of any induced finite substructure to be realized. To construct this, start with the empty structure and schedule all requests on finite sets of already constructed points by dovetailing over indices and numerical labels. A request can be realized over any larger finite set. Join the specified class or start a new one, then choose any positive labels of the required parities on the unmentioned pairs. The resulting union has the stated property. In particular there are infinitely many infinite classes and any prescribed finite extension over a finite substructure can be realized. Every finite partial isometry extends to a permutation preserving all labels, by back-and-forth. Write $G$ for this permutation group.

Use as arrows all surjections $h:A\to A$ satisfying
$$
 d(hx,hy)\le d(x,y)
$$
for all $x,y$. They form a monoid under composition, with $kh$ meaning $k$ after $h$. Every finite prescription obeying the inequality extends to an arrow. For a new input use a fresh output in a new class at distance one from every previous output. To supply a missing output add a fresh input in a new class at sufficiently large odd distances from all previous inputs. Alternating these steps gives the desired total surjection.

## Adding colours

For the [versions with shrinking colours](coloured-pair-labels-with-uniform-names.html) independently give each point a nonempty finite subset of $\mathbb N$. Realize each one-point extension in every colour. Equivalently the plain version uses just one fixed singleton colour. Use colour-preserving isometries throughout, and require $C(hx)\subseteq C(x)$. Both steps extending a map still work. For a fresh input use an output of any singleton subcolour, and for a missing output take a fresh input of that same colour. In every isometric copy below retain the colours, even when changing the cross labels. This proves the shared assertions on both versions through the rigidity comparison. The assertions under **Other signs** and **Failure of Rigid Power** use the plain setting.

## Interpretation

Use one object with individuals $A$, transported by the arrows just specified. At a relational type take all tables $P$ with a row $P(h)$ of whole local argument tuples at each arrow, including the empty tuple case. Require a finite pin $S$ so that equal restrictions to $S$ give equal rows, and require $P(\pi h)=\pi[P(h)]$ for every $\pi\in G$. Use precomposition $(hP)(k)=P(kh)$ and the row at the identity for the current extension. This works by induction on types. The shifted table has pin $h[S]$, and agreement on a pin gives equality of the entire transported values by postcomposition. Every entity is fixed by permutations fixing a finite pin and every current extension is invariant under such fixers. Conversely any set $E$ of tuples invariant under fixers of $S$ occurs as a current extension. Call its following spelling $L_E$. At $h$ isometric on $S$ give it row $\pi[E]$ for a permutation extending that restriction, and use the empty set elsewhere. This is well-defined by invariance, pinned by $S$ and equivariant. In particular singletons are available.

This is the symmetric ideally-full interpretation. Application takes a section at the transported argument. An abstract at $h$ evaluates the body on transported parameters over all local bound tuples. A union of finitely many parameter pins suffices, and equivariance follows by relabelling the bound tuples by the permutation. The clauses commute with transport by composition, giving substitution and both conversions. Identity compares whole values, and classical current evaluation gives H. H-equivalent formulas give identical abstracts at all rows, proving Logical Equivalence and hence C. One may use full relation constants and choose any individuals, shifting the individual parameters as usual. Necessity tests all arrows, so the entailment order is rowwise inclusion. Positive closed pure verdicts therefore hold necessarily.

## Grz

For a truth $p$ with pin $S$, choose an arrow $h$ where $p$ holds minimizing the sum of the labels on all pairs in $h$'s restriction to $S$, counting each unordered input pair once and adding $\sum_{s\in S}|C(hs)|$. With a further move the sum cannot increase. If unchanged, the entire labelled pattern including coincidences is unchanged, so the restriction differs by a permutation in $G$. Pinning and equivariance keep $p$ true. Thus if $p$ ever becomes false after $h$ the sum has strictly decreased and $p$ can never hold again. This gives $\Diamond(p\land\Box(\neg p\to\Box\neg p))$.

## Amalgamation, joins and inextensibility

Suppose $h,k$ agree on $S$ and $T,U$ are finite supersets of $S$. We can find $\pi\in G$ fixing $S$ and an arrow $a$ such that
$$
 a|T=h|T,\qquad (a\pi)|U=k|U .
$$
Indeed take a disjoint copy of $U$ over $S$, retaining all labels of $U$. Put its classes meeting $S$ in the corresponding classes of $T$ and all its other classes in fresh classes. For each $t\in T-S$ and $u\in U-S$ give the pair of $t$ and the copy of $u$ a label at least $d(h(t),k(u))$ of the required parity. This is a permitted finite extension over $T$. The copy map extends to $\pi\in G$. Now the two prescriptions for $a$ agree on the overlap $S$ and jointly decrease labels weakly, so extend to an arrow.

This is the [amalgamation condition for Boolean Completeness](symmetric-integer-paired-stages.html)
with finite pins. It gives joins and meets at every relational type. The same
amalgam controls the following inextensibility test.

The spelling $L_E$ is weakly inextensible. Suppose a tester $Z$ necessarily accepts each member of $E$. To cover an occupied row at $h$, let $k\in G$ agree with $h$ on $S$, and take $kz\in L_E(h)$ with $z\in E$. Use $T$ pinning $Z$ and $U$ pinning $z$, enlarged to include $S$. Amalgamate to obtain $kz=a(\pi z)\in Z(a)=Z(h)$ since $\pi z\in E$. Thus $L_E\le Z$. After a shift isometric on $S$ the whole table becomes an automorphism translate of $L_E$. After any other shift it is empty throughout by nonincrease of labels and inclusion of colours. It is therefore inextensible, proving Inextensible Comprehension.

## Failure of Transversal

Suppose a selector of coextension representatives for predicates of individuals has pin $P$. Choose a class $C$ disjoint from $P$. It is an actual extension by the $L_E$ construction using one point of $C$. Its selected spelling $Y$ is fixed by every permutation in $G$ fixing $P$ pointwise and preserving $C$ setwise, by equivariance and uniqueness.

Choose a pin $S$ of $Y$ containing $P$ and a point $c\in C$. Make a copy of $S$ over $P$, disjoint from $S$ off $P$ and in the same classes as the corresponding original points. This is possible by keeping the internal labels of the copy and prescribing cross labels of the required parities. The copy map extends to $g\in G$ fixing $P$ and preserving $C$. Thus $S'=g[S]$ also pins $Y$.

Take $h$ fixing $S$ and sending the points of $S'-P$ to fresh points in mutually different fresh classes, each at distance one from every point of $S$ and from every other new point. Give each fresh point the colour of its preimage. These prescriptions are nonincreasing, so extend to an arrow. Now $h[S']$ misses $C$. There is $\pi\in G$ fixing $h[S']$ and moving $C$ to a different class. Just copy $c$ over $h[S']$ in a fresh class, with the same odd labels, and extend the partial isometry. By the first pin $Y(h)=C$, and by the second $Y(\pi h)=Y(h)$. Yet equivariance gives $Y(\pi h)=\pi[C]\ne C$, a contradiction.

## Barcan and rigidity

Every transport is onto. For an arrow $h$ and a target table $Y$ with pin $N$, choose one $h$-preimage of each point of $N$, forming $T$. Define $P(k)=Y(l)$ if there is an arrow $l$ with $k|T=(lh)|T$, and use the empty row otherwise. This is independent of the choice of $l$ by agreement on $N$. It is pinned by $T$ and equivariant since postcomposition by an automorphism is reversible. Then $hP=Y$. At individuals surjectivity is built in. This proves Barcan at every type.

Tame Rigidity and Weakly Rigid Power both fail. Fix $b,c$ with $d(b,c)=4$. Use the unary relation
$$
 F(h)=\{z: d(z,hb)\le2,\quad d(z,hc)\le2\}.
$$
It is admissible and persistent by nonincrease. For weak inextensibility take a tester $Z$ necessarily accepting all current members, and a finite pin $T$ of $Z$ containing $b,c$. For $z\in F(h)$ choose a fresh $y$ of the colour of $z$ at distance two from both $b,c$ and at sufficiently large distances of the required parities from every other point of $T$, at least $d(z,ht)$ for $t\in T-\{b,c\}$. It is in their class, so this is possible. Extend $h|T$ by sending $y$ to $z$, then to a whole arrow. Since $y\in F(1)$, this gives $z\in Z(h)$.

But choose $h$ taking $b,c$ to points at distance three, preserving their colours here and on the next move. No current member of $hF$ has both distances two, since $hb,hc$ now belong to different classes. The test requiring at least one distance at most one, measured from the subsequent images of $hb,hc$, is therefore necessary on every current member. It is not above $hF$. A further arrow can move these two points to distance two, and a third point at distance two from both witnesses failure there. Thus $hF$ is not weakly rigid. The property of being weakly rigid loses a current member after $h$, so is itself not weakly rigid. In particular $F$ is weakly rigid but not rigid. Moreover the property of weakly rigid subrelations of $F$ has $F$ as a current member and loses it after $h$, failing weak persistence.

Rigid Rigidity, by contrast, holds. The property of being rigid is persistent by its definition with leading boxes. For a tester $Z$ necessarily accepting each rigid relation, take any $h$ and any rigid relation $B$ at its target. Let $S$ pin $Z$ and $N$ pin $B$. Put a fresh isometric copy of $N$ in classes disjoint from those of $S$ with sufficiently large odd labels to all points of $S$. An automorphism $\pi$ maps $N$ to this copy. Require $k|S=h|S$ and $k(\pi n)=n$ for $n\in N$. The cross labels can be chosen at least $d(hs,n)$ for the corresponding inputs $s\in S,\pi n$. Thus $k$ exists. Now $\pi B$ is rigid, so $B=k\pi B\in Z(k)=Z(h)$. This is weak inextensibility. The only object consequently satisfies rigidity of the property of being rigid. The property of being weakly rigid fails even weak persistence by the preceding example.

## Other signs

For any finite pin $S$ and occupied row at $h$, choose two fresh sites at large enough distances to $S$ to allow mapping both sites to a single fresh point at distance one from $h[S]$, or to two distinct fresh points with all those distances one and mutual distance one. Both extensions keep $h|S$. Testing equality of the images of the two sites splits the original relation into two nonzero parts. Thus Atomlessness holds, even at all relational types. There is no strongest truth.

Modal .2 holds. Suppose $\Diamond\Box p$ with pin $S$ for $p$. After a move witnessing $\Box p$ one can further collapse the images of $S$ to one point. All moves constant on $S$ have the same bit by transitivity of $G$ on sites. Hence any move can be continued to one satisfying $p$. For failure of .3 take three distinct inputs and test equality of the first two images, respectively the last two. Both tests persist and each can hold without the other, by mapping the two resulting blocks to distinct points at distance one.

Intensional Choice fails for the necessarily inhabited request $x\ne a$ for a fixed individual $a$. Given a proposed selector, collapse its pin and $a$ to a single point $b$. The selected witness would have to differ from $b$ and be fixed by all automorphisms fixing $b$. No such individual exists, since any other point can be duplicated at the same distance to $b$ and the resulting partial isometry extended. Relational Choice likewise fails. Ask each two-member field of individuals for a member and impose no requirement on other inputs. Given a proposed selector pin, choose a fresh pair of points both at distance one from the pin and from each other. A permutation fixing the pin exchanges them, fixing the literal disjunction of their two haecceities and precluding its unique answer.

## Failure of Rigid Power

Take $b,c$ at distance four. For arbitrary $u,v$ define
$$
 F_{u,v}(k)=\{(x,y):d(x,ku)\le2,\ d(y,kv)\le2\},\qquad
 D_u(k)=\{(x,x):d(x,ku)\le2\}.
$$
These are rigid binary relations on individuals. Shifts replace the parameters by their images, and the inequalities are persistent. For weak inextensibility, given a tester with pin $S$ enlarged by $u,v$, take $(x,y)\in F_{u,v}(k)$. Choose distinct fresh points $x',y'$ with $d(x',u)=d(y',v)=2$. Take all other new labels sufficiently large with the required parities, so $k|S$ extends by $x'\mapsto x,y'\mapsto y$ to a move. The tester necessarily passes $(x',y')$, hence passes $(x,y)$ at $k$. This works also for $u=v$. For $D_u$ use one fresh point twice.

Put $F=F_{b,c}$. At any move $k$ merging $b,c$ at $q$, we have $D_q\le kF$. We show no rigid $C\le F$ has $kC=D_q$.

Assume otherwise and take a finite pin $T$ of $C$ containing $b,c$. Any current nondiagonal pair of $C$ has both entries in $T$. Otherwise a move agreeing with $k$ on $T$ could separate it by sending any fresh entries to distinct new points at distance one from one another and from $k[T]$. This would contradict persistence and pinning since the shifted relation has diagonal current field.

Take $g$ sending $b,c$ to distance three. Every nondiagonal pair of $gC$ lies in $g[T]^2$. Indeed at every move $l$ the test accepting the diagonal together with $l[T]^2$ necessarily covers the original members, so weak inextensibility gives this inclusion. Every diagonal member $(z,z)$ of $gC$ satisfies $d(z,gb)\le1$ or $d(z,gc)\le1$, since the two distances cannot both be two by parity and $gC\le gF$.

Thus a tester at this point can require one of the following at every continuation $a$.

* The pair belongs to $(ag[T])^2$.
* The pair is $(z,z)$ with $d(z,agb)\le1$ or $d(z,agc)\le1$.

It is pinned by $g[T]$, and necessarily accepts every current member. By weak inextensibility of $gC$ it covers the relation. Choose $a$ collapsing $g[T]$ to $q$ and $a'$ collapsing $k[T]$ to $q$. Then
$$
 agC=a'kC=a'D_q=D_q
$$
by agreement on $T$ and $a'q=q$. But $(z,z)$ for $d(z,q)=2$ fails the tester at $a$, a contradiction.

Finally use the tester on relations that is full except at moves merging $b,c$, where it omits exactly the literal $D_{kb}$. It is equivariant and pinned by $b,c$. The preceding argument shows that every original rigid subrelation passes necessarily. Yet the rigid power itself fails inclusion at every such merge. Hence it is not even weakly inextensible.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.
