# Lifting all rigid subrelations at a homogeneous entrance

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

Both models have **Rigid Comprehension** and **Rigid Power** at the root, but **Weakly Rigid Power** fails there. The first also has necessary Boolean Completeness and necessary Rigid Power. The second has necessary Inextensible Comprehension. They share an entrance adapted from the [finite-compression construction](symmetric-finite-compression-entrance.html). One observation suffices to lift an entire rigid subrelation even without a uniform bound on the support sizes of its members. Work in ZFC. Constants of relational type receive top.

## Requirements on the later sites

Write N for a countably infinite set and M for its monoid of surjections. Later sites have individuals including N. Every arrow between them acts on N by a surjection, and every surjection occurs between every ordered pair of later sites. Call a tuple pinned in N if its transport depends only on the target and the map on a fixed finite subset of N. For a relation it suffices that its extension after each move be determined by those same data, since agreement survives postcomposition. Use symmetric profile semantics at the later sites, admitting every equivariant profile pinned in N. We require two further facts.

1. If a rigid relation Y at a later site has only tuples pinned in N as members at every move, it is pinned in N. Thus every endomorphism fixing a certain finite subset of N takes its current members into its current members, by persistence.
2. At one later site there is a weakly rigid nonrigid part of the property with constant extension N.

## Countable sets with an action

A context P is a nonempty countable M-set. Each point p has finite support T in the strong sense that fp depends only on f restricted to T. Use equivariant surjections d:Q→P satisfying

$$
 d(q')=fp\quad\Longrightarrow\quad\exists q\ (d(q)=p\land fq=q').
$$

Call these maps open. Require the map to the singleton to be open, so each f acts onto each context. These maps compose. Pullbacks have open onto projections by lifting on the other factor. For example N is a context.

Here is the key construction for a fixed P, p and finite T supporting p. Use all countable contexts coded on subsets of the natural numbers. Index by all triples (Q,d,q) where d:Q→P is open and q lies over p. This is a set. We construct one countable open map R→P with a point r₀ over p. For each index there is a span of open surjections

$$R \longleftarrow D \longrightarrow Q$$

over P containing (r₀,q), with every pair (r₀,x) in the span satisfying x=vq for some v in M fixing T pointwise.

A state r over b consists of a family of nonempty subsets $S_i$ of the respective fibres over b, with a **single** finite support for the whole family under direct image (and b). The action sends b to fb and $S_i$ to f[$S_i$]. Start with all full-fibre states, supported on a support of b by openness. Include also r₀ with $S_i$ the orbit of q under the monoid fixing T. This family has support T. Indeed if f and g agree on T and v fixes T, choose u fixing T with gu agreeing with fv on a finite support of q. This is possible by surjectivity of g and extension of a finite prescription to a surjection. Thus fvq=guq. Reverse f and g for equality.

Close under the action and under the following countably many inverse-image operations per state. For each map on a finite domain, fix one extension j in M that maps the complement bijectively onto the complement of the prescribed range. Given r over b' and b with jb=b', take the new state over b with components

$$\{x:d(x)=b\land jx\in S_i(r)\}.$$

These are nonempty and map onto $S_i$(r) by openness. To see finite support, include a support of b, the domain of the prescription (including every nonsingleton fibre), and one j-preimage of each point of a support of r. Every surjection u fixing these points satisfies ju=vj for a surjection v fixing the support of r. Thus u maps each component forwards into itself. Forward stability under all such u gives strong support by the same finite matching argument as for r₀. Every orbit of a finitely supported state is countable, so the union over finite stages gives a countable R. Relabel it on natural numbers as usual, with the subsets $S_i$ used as external data.

Take D to be the incident pairs (r,x) with x∈$S_i$(r) for the given index. The projection to R is open and onto by the direct-image law. The projection to Q is onto by the full-fibre states. For openness suppose fx∈$S_i$(r') and put b=d(x). Choose a finite restriction of f including supports of x and b and one f-preimage of each point of a support of r'. For the chosen extension j of that restriction we have f=vj with v fixing that support of r'. Pull r' back along j to b. This gives r with x∈$S_i$(r) and fr=vr'=r'. The same construction omitting x proves openness of R→P. All the spaces used are therefore contexts, including D.

## A homogeneous sequence

Use a countable collection of contexts and open arrows containing N and the singleton with terminal maps, closed under identities, composition and chosen pullbacks, and containing the preceding R→P for each P,p,T and the spans for every index whose d is in the collection. Build it by countably many successive adjunctions. Since R already accounted for every countable Q, even the arrows added later use this same R. Only the two projections of each chosen pullback are required. From now on every observation and thread request uses arrows of this countable collection.

Build a sequence of contexts $P_n$ with open maps from later to earlier, denoted $c_{kn}$ for k≥n, starting at the singleton. Arrange that for each n and arrow d:Q→$P_n$ in the collection there is k≥n and an arrow a:$P_k$→Q with da=$c_{kn}$. Pull back d against the current last projection, attending to all countably many requests by dovetailing.

Write $\pi _n$ for the formal projection from the sequence. An observation into Q is an arrow out of some stage into Q, identified up to agreement after going to a later stage. Sequences of compatible observations into the stages give endomorphisms by substitution. Use their invertible ones G as the root group. A thread h is a coherent choice of points $p_n$. Require the following extra property.

For $d:Q\to P_n$ and $d(q)=p_n$ there is an observation a into Q such that $da=\pi_n$ and $a(h)=q$.

Here evaluation is at the chosen stage point. Such threads exist through every prescribed point at every stage. Given a finite prefix ending at stage m≥n, pull back $P_m$ and Q over $P_n$, lift the compatible pair of points to a further stage by the sequence property and surjectivity, and use that stage point. Dovetail these requests while extending the prefix. The same property holds with any observation replacing $\pi _n$ by first pulling back. For f∈M the pointwise image fh is again such a thread by openness of d.

Write ag for substitution of the observations of g into a. Compose root arrows in travel order by applying their substitutions to observations in that order. The thread hg reads a as (ag)(h), where the root move g precedes entrance h. This preserves the thread property by invertibility. The action commutes with postcomposition by M by equivariance.

We use two back-and-forth facts.

* Two observations into the same Q are carried to each other by an element of G. If they project to the same $\pi _n$, this automorphism fixes $\pi _n$.
* Two threads agreeing at stage n differ by an automorphism fixing $\pi _n$.

Indeed start with the two observations (with matching values in the pointed version). Factor the left observation through a stage on the left. Lift the right observation through that stage's arrow to Q, using the observation form of the extension property for specified points, or the pullback and sequence property without points. Now use that left stage as the common target. Alternate sides, taking cofinally large stages. The resulting zigzag has consecutive composites equal to the projections between stages by the lifting equations. It gives inverse automorphisms and matches the threads in the pointed case.

## The interpretation

Take one new root A with endomorphisms G, all of them symmetries, and an entrance to each later site for every thread just constructed. Postcompose by acting on a thread with the surjection on N. There are no returns to A. Root individuals are observations into N, acted on by substitution and evaluated by a thread. Every thread maps these onto N by the extension property. Interpret individual constants by a fixed observation at the root and transport them along each history. The claims here are pure, and evaluation with the constants uses just the same term calculation with extra parameters.

Use the specified later interpreting domains unchanged. At A take all relation profiles which are equivariant under postcomposition by target symmetries and pinned by a stage n. Pinning means that the extension at a root move g depends only on $\pi _n$ g, and at an entrance h only on the target and $\pi _n$(h). As usual transport precomposes the profile. These requirements persist under root substitution by taking a later stage representing $\pi _n$ g, and on entrance by taking a finite numerical support of $\pi _n$(h). In particular every entered tuple is pinned in N. Arrows agreeing on the indicated data give identical transports, by postcomposition. The same is true of individuals.

These are the usual symmetric profile semantics. For clarity, target symmetries are automorphisms of current membership by equivariance, with inverse given by the inverse arrow. Interpret an abstract by the extension of its body at each arrow on transported parameters and arbitrary local arguments. This is equivariant by the automorphism property and pinned by the parameters, taking a common later stage at A. Sections have the same properties. This proves admission and commutation with transport by induction, hence substitution and both conversions. Equality is literal by the available singleton profiles. Necessity tests truth at all arrows by equality with top, and pointwise equality of extensions throughout gives literal equality, validating Logical Equivalence. This yields C.

## Rigid Comprehension

Every current field E invariant under the stabilizer of some $\pi _n$ has the exact image profile h↦h[E]. Equivariance is automatic. On root moves the pin condition follows by taking a quotient of two group elements. On entrances it follows by the second back-and-forth fact. Indeed two threads agreeing at stage n differ by a root automorphism preserving E, so their images of E coincide. Exact images give rigidity, since after any prefix a test necessarily covering the present members covers every subsequent image. Each actual extension has the required invariance by its pin and symmetry, giving Rigid Comprehension. Therefore every weakly rigid field at A is this exact image, since weakly rigid coextensions are equal by mutual testing.

## Rigid Power

Fix a rigid root relation F with actual field E and stage pin n. At any entrance h to B, suppose Y is rigid below hF. Every member of Y at every subsequent move comes from E, so is pinned in N. Use the first requirement on the later sites. Let p=$\pi _n$(h) and choose T supporting p and pinning Y there. Apply the span construction over $P_n$ and choose an observation a into R over $\pi _n$ with a(h)=r₀ by the thread property.

Consider this subset E' of E. Include x just when for every entrance l to B with a(l)=r₀, the tuple lx belongs to Y currently at B. This subset is invariant under the stabilizer of a by precomposition, so has a rigid exact image X below F. Clearly h[E'] is contained in the present field of Y.

For the reverse inclusion take y=hx in that field, x∈E, and a stage k≥n pinning x. Apply the span for Q=$P_k$, d=$c_{kn}$ and q=$\pi _k$(h). Lift a to an observation into D reading (r₀,q) at h. Its other projection b into $P_k$ is over $\pi _n$ with b(h)=q. By the first back-and-forth fact b=$\pi _k$ g for some g fixing $\pi _n$. Thus gx∈E and hgx=hx. For any l as above we have

$$\pi_k(lg)=b(l)=vq$$

for some surjection v fixing T. Choose a later-site endomorphism w on B inducing v. Since $\pi _k$(wh)=vq as well, lgx=whx by pinning. But wY=Y, so persistence gives membership there. Hence gx∈E' as required.

Both hX and Y are rigid and we just proved coextension, so hX=Y. At root automorphisms lifting follows by inversion. Consequently the property of rigid parts of F itself has exact images and is rigid. This proves Rigid Power at A.

## The separation

Take for F the rigid exact image of the whole individual field at A. At all later sites its extension is N. Every weakly rigid part at A necessarily passes the test of rigidity by Rigid Comprehension. The weakly rigid nonrigid part provided at the later site fails it, so the property of weakly rigid parts of F fails weak inextensibility.

* In the version with finite label sites below, use all the arrows specified there. They have Boolean Completeness and Rigid Power throughout. Boolean Completeness at A follows from Rigid Comprehension. Directly, if a field of relations has rigid exact copy H, the existential union over H is the join of the original field, since every upper bound still covers all its images at every move. Complements give meets.
* In the second version below there is just one later site, with a restriction on the images of finite labels. This has Inextensible Comprehension. At A Rigid Comprehension already gives it.

No arrow returns to A, so adding the entrance preserves the interpretation at the later sites. We now verify the two requirements for each version.

## Finite labels and necessary Rigid Power

This version combines the [finite-compression labels](symmetric-finite-compression-entrance.html) with a modification of [recurrent finite colours](symmetric-recurrent-colours.html). It has Boolean Completeness and Rigid Power everywhere, the required reduction to pins in $N$, and a weakly rigid nonrigid part of $N$.

### Sites

Fix a countably infinite set $N$ and an infinite coinfinite $C\subseteq N$. Each site has base $N\sqcup Q$. Labels are $q_D$ of fibre $D$, and top of fibre $N$. Every site has top. At $B$ include $q_C$ and every $q_D$ for finite $D\subseteq N$. Also include sites with **any finite collection of finite labels** and no $q_C$, called finite sites. All bases still have infinitely many individuals.

Between any sites use all arrows $(f,g)$ with $f$ surjective on $N$, $g$ mapping labels to labels and fixing top, and $f[R(q)]\subseteq R(gq)$ for each source label of fibre $R(q)$. These compose and every surjection occurs by sending all labels to top. Symmetries at $B$ are permutations preserving $C$, acting naturally on finite labels. At finite sites take permutations fixing the finitely many fibre points pointwise and fixing all labels.

Use symmetric ideally-full domains with finite pins. The extension at an arrow depends only on the target and the values on a finite pin, and postcomposition by a target symmetry translates the extension by that symmetry. Transport is by precomposition. It sends a pin to its image, and arrows agreeing on a pin with the same target give identical transports. Thus term formation with the union of parameter pins works on all local arguments by equivariance, as in the cited constructions. Write $hF$ for the transport and $F_h$ for the extension. The exact image profile of $E$ has extensions $h[E]$ and, if admitted, is rigid. Weakly rigid coextensions coincide by mutual testing.

### Boolean Completeness

At $B$ enlarge a pin to include top and $q_C$, all points of every pinned finite fibre, and all finite labels on subsets of its pinned points of $N$. At finite sites include all labels and their finite fibre points. Call such pins closed. For an admitted family with current extension $E$ and closed pin $P$, the join at $h$ is
$$
   \bigcup_{X\in E,\ t|P=h|P} X_t
$$
using arrows $t$ to the target of $h$. This prescription is pinned and symmetric, and clearly bounds every member. For a contribution $X_t$ and upper bound $Z$, take closed pins of $X,Z$ enlarged by $P$. Move the pin of $X$ off the pin of $Z$ outside $P$ by a symmetry $s$ fixing $P$. This works first on the points of $N$ by infinite reserves and then on labels by closure. Now $sX\in E$. An arrow $w$ can agree with $h$ on the pin of $Z$ and satisfy $ws=t$ on the pin of $X$. The prescriptions agree on the intersection. Each prescribed finite label carries its full fibre prescription, and at $B$ all prescribed points in $C$ respect the common image of $q_C$. Send remaining points in $C$ at $B$ to an arbitrary point of that nonempty fibre, complete surjectivity on the unrestricted points, and send all remaining labels to top. Thus $X_t=(sX)_w\subseteq Z_w=Z_h$. This proves leastness at every site.

### The weakly rigid part

At $B$ put $U_h=R(hq_C)$ in the individuals. It is weakly persistent by the arrow condition. For a tester necessarily covering each present member, close its pin, take any $h$ and $y\in R(hq_C)$, and prescribe in addition that one fresh point of $C$ goes to $y$. The extension argument just given works and the tester's row is unchanged, proving weak inextensibility. But $q_C$ can move to a finite label of fibre $\{a,b\}$ with $a\ne b$. Fixing that label while collapsing $a,b$ to $a$ is permitted. The union of their singleton predicates then misses $b$ in the transported fibre. This refutes rigidity. All rows of $U$ lie within the rigid exact image of $N$.

### Exactness and descent

At a finite site, let $P$ contain all labels and their finite fibre points. If a tuple set $E$ is stable under endomorphisms fixing $P$, its exact image is pinned by $P$. Indeed given $h,h'$ agreeing there and $a\in E$, construct an endomorphism $u$ fixing $P$ with $hu=h'$ on a finite pin of $a$. Fix all labels and use $h$-preimages on the remaining numerical points, extending to a surjection. Hence $h'a=h(ua)\in h[E]$, and reverse likewise. Symmetry holds for any exact image. Applying this to the current field of a weakly rigid relation with enlarged pin $P$ gives stability by weak persistence, and then exactness by weakly rigid uniqueness. If each member has a pin inside $N$, the proof needs only $h,h'$ agreeing on $P\cap N$, since $hu=h'$ need hold only on that member's numerical pin. Thus the exact image is itself pinned inside $N$ in this case.

For any pin at $B$ enlarge it to consist of a finite numerical set $P_0$, top, $q_C$ and finitely many finite labels with fibres inside $P_0$. Choose $z\in C\setminus P_0$, put $D=(C\cap P_0)\cup\{z\}$, and use the finite site with precisely the listed finite labels and $q_D$ in addition to top. The compression $c$ to it fixes $P_0$, sends $C\setminus P_0$ to $z$, and is onto using the remaining free points. Send $q_C$ to $q_D$, fix the listed finite labels and send other labels to top. Return by $r$ acting identically on $N$, sending $q_D$ to $q_C$ and fixing the other labels. Thus $rc$ fixes the enlarged pin at $B$, and $cr$ fixes every finite-site label and every point of $P_0\cup\{z\}$. We can also require $c$ to fix any prescribed finite reserve in $N\setminus(C\cup P_0)$, retaining surjectivity.

For rigid $F$ at $B$, compress its pin. Then $cF$ is rigid and exact at the finite site, and $F=r(cF)$ is therefore exact. Moreover if every member at every arrow has a pin inside $N$, then $cF$ is pinned inside $N$ by the finite-site result and so is $F$. This is the requested descent. For a finite starting site the compression and return may simply be identities.

### Lifting and Rigid Power

At **any** source take rigid $F$ and a finite pin $P$ containing a pin of $F$. Given $h$ to any target and rigid $Y\le hF$, we construct $j$ agreeing with $h$ on $P$ and rigid $X\le F$ with $jX=Y$. First reduce the target to a finite site. Compress by $d$ and return by $s$ for a pin containing a pin of $Y$ and $h[P]$. Solve for $dh,dY$ and postcompose the resulting arrow by $s$. This restores $Y$ and the prescribed values.

Now the target is finite. Enlarge the source pin and compress by $c$ with return $r$ as above. Write $T=cF$, so $rT=F$. At the finite source of $r$ take $M$ consisting of all its labels and the numerical points $P_0\cup\{z\}$ above, using simply an enlarged pin containing all labels and finite fibre points if the source was finite. Thus $cr$ fixes $M$ and $c[P]\subseteq M$. At the target let $L$ pin $Y$ and contain all labels and finite fibre points.

Extend $(hr)|M$ to an arrow $v$ as follows. Add to $M$ finitely many spare numerical points, one for each target numerical point of $L$ still missing from $(hr)[M]$. Use the free reserve above, so $cr$ fixes this larger set $M'$ as well. Send the added points to the missing points, then map the numerical complement of $M'$ bijectively onto the numerical complement of $v[M']$. These choices respect the label conditions since every finite source fibre was already inside $M$. Thus $vT=hF$ and $v[M']$ contains all numerical points of $L$.

Set $E=\{a\in T_1: va\in Y_1\}$. Exactness gives $v[E]=Y_1$. For any endomorphism $u$ fixing $M'$ we have $vu=wv$ for an endomorphism $w$ of the target fixing $L$. Indeed all nonsingleton numerical fibres of $v$ lie inside $M'$, so $vu$ factors numerically through $v$ by a surjection fixing $v[M']\cap N$. Take $w$ to fix every label, allowed since their finite fibre points are fixed. The equation on labels holds since $u$ fixes them all. Consequently $E$ is stable under $u$ by persistence of $T,Y$ and fixation of their pins.

The finite-site lemma gives a rigid exact image $X'$ of $E$, **pinned by $M'$**, below $T$. Then $vX'=Y$ by coextension and rigidity. In particular $crX'=X'$, even though $cr$ need not be the identity on all numerical points. Take $X=rX'$ and $j=vc$. Then $X\le F$, $jX=Y$ and $j|P=h|P$ as required.

For a tester necessarily accepting each current rigid part of $F$, include its pin in $P$. The lifting shows the tester accepts each rigid part at every arrow, proving weak inextensibility of the rigid parts property. This argument applies again to every transport of $F$ since the lifting holds at every site. The property is persistent, so it is rigid. This proves Rigid Power throughout.

## One block and necessary Inextensible Comprehension

Use the symmetric ideally-full semantics of [finite compression](symmetric-finite-compression-entrance.html). At $B$ the individuals are the disjoint union of a countably infinite $N$ and the labels

$$
q_C,\quad q_D\ (D\subseteq N\text{ finite}),\quad q_\top
$$

with respective fibres $C,D,N$, where $C$ and its complement in $N$ are both infinite. Write $R$ for the fibre function. An endomorphism $h=(f,g)$ acts by a surjection $f$ on $N$ and a label map $g$ fixing $q_\top$. Impose

$$
f[R(q)]\subseteq R(gq),\qquad
g(q_D)=q_\top\ \text{or}\ g(q_D)=q_E\text{ with }|E|\le |D|.
$$

These rules compose. Every surjection lifts by sending all labels to the top label. Symmetries are permutations of $N$ preserving $C$ setwise, acting naturally on labels. Use finite pins and all equivariant profiles admitting such pins. Thus $X_{\pi h}=\pi[X_h]$ for a symmetry $\pi$, and agreement of arrows on a pin gives identical transports since agreement survives postcomposition. Tuples of any types, including the empty tuple, have finite pins by union.

### Inextensible Comprehension

Close any finite pin $P$ by adding $q_C,q_\top$, all points of the finite fibres mentioned, and $q_D$ for every subset $D$ of the resulting $P_N=P\cap N$. For $F$ with closed pin $P$, put $A=F_1$. Call $h$ good when it agrees on $P$ with some symmetry $\pi$. Take

$$
Y_h=\pi[A]\ \text{if good},\qquad Y_h=\varnothing\ \text{otherwise}.
$$

This is well defined since $\pi[A]=F_h$ on good arrows. It is equivariant, pinned by $P$ and currently coextensive with $F$.

If $kh$ is good then $h$ is good. Indeed both maps must fix $q_C$, since neither a finite label nor the top label can ever go to $q_C$. Thus both send $C$ into $C$. The first map cannot take any outsider in $P_N$ into $C$, since the composite preserves colour on $P_N$. Also it is injective there. For every $D\subseteq P_N$ the label $h(q_D)$ must be finite and the size bound forces it to be $q_{h[D]}$. Extend the finite colour-preserving injection to a symmetry.

To see weak inextensibility at the identity, let $Z$ necessarily accept each member of $A$. Take a closed pin $T\supseteq P$ for $Z$. Fix good $h$ with witness $\pi$, and $a\in A$ with closed pin $M\supseteq P$. Choose a symmetry $u$ fixing $P$ pointwise and moving the extra points $M_N\setminus P_N$ off $T_N$. Both colours have infinite reserves. Then $u[M]\cap T=P$ by closure, and $ua\in A$.

Amalgamate $j=h$ on $T$ and $ju=\pi$ on $M$. The prescriptions agree on the overlap. They send points of $C$ into $C$, and every prescribed finite label has its whole fibre prescribed on the same side, so the fibre and size rules hold. Assign the remaining points of $C$ into $C$, use the remaining outsiders to ensure surjectivity, and send every unassigned label to $q_\top$. Hence

$$
\pi a=j(ua)\in Z_j=Z_h.
$$

This proves $Y\le Z$. A good shift of $Y$ is literally a symmetry translate of $Y$ by pinning, so is also weakly inextensible. A bad shift is identically empty by the composition observation. This proves Inextensible Comprehension at all types. The copies can lose members at bad shifts.

### The weakly rigid exception

Put $(U_q)_h=R(hq)$. These are admitted with pin $\{q\}$ and $hU_q=U_{hq}$. The field $U_{q_C}$ lies below the constant $N$ and is weakly persistent by fibre inclusion. For a tester $Z$ necessarily accepting all $n\in C$, take its closed pin $T$. For $y\in R(hq_C)$ choose $n\in C\setminus T_N$ and prescribe $j=h$ on $T$, $jn=y$. Elsewhere on $C$ retain $h$, use unpinned outsiders to ensure surjectivity and send all unassigned labels to $q_\top$. This is allowed since no pinned finite fibre contains $n$. Thus $y\in Z_j=Z_h$, proving weak inextensibility.

Compress $C$ onto a pair $\{a,b\}$ and $q_C$ to its finite label, using outsiders for surjectivity and sending all other labels to $q_\top$. The resulting field $U_{q_{\{a,b\}}}$ fails weak inextensibility. At the next arrow keep its label while collapsing $a,b$ to $a$ and filling onto from the remainder, all other labels going to $q_\top$. The pair label is allowed to keep size two. The union of the two haecceities necessarily accepts both current members but has only one member there. Hence $U_{q_C}$ is nonrigid.

### Descent

Call a tuple old if it has a finite pin in $N$. First, if weakly rigid $T$ has only old current members and a pin omitting $q_C$, then $T$ is an exact image pinned in $N$. Take $S$ to include the pinned points and the points of the pinned finite fibres. Every surjection fixing $S$ lifts fixing the pinned finite labels and sending all remaining labels to $q_\top$. This uses no finite enlargement. Weak persistence gives closure of $D=T_1$ under these lifts. If $h,h'$ agree on $S$ and $a\in D$ has old pin $M$, choose such a lift $v$ with $hv=h'$ on $M$ by taking preimages under $h$ for $M\setminus S$ and extending onto with unused points. Thus $h'a=h(va)\in h[D]$. Reversing the arrows gives equality. The exact image profile is equivariant, pinned by $S$ and rigid, hence equals $T$ by uniqueness of weakly rigid coextensions.

Now let $Y$ be rigid with only old members at every arrow, and take a closed pin $P$. Write $A=Y_1$, choose $z\in C\setminus P_N$, and set $D=(C\cap P_N)\cup\{z\}$. Use two arrows.

* $c$ fixes $P_N$, maps the remaining points of $C$ to $z$, fills onto using unpinned outsiders, fixes the pinned finite labels, sends $q_C$ to $q_D$ and all remaining labels to $q_\top$.
* $h$ is identity on $N$, fixes the pinned finite labels and sends all remaining labels to $q_\top$.

Since $z\notin P_N$, we have $h(q_D)=q_\top$. Thus $hc$ and $h$ agree on $P$, giving $hY=h(cY)$. The rigid field $cY$ has pin $c[P]$ omitting $q_C$, so by the previous paragraph it is pinned inside $N$. Consequently $hY=cY$ and $A\subseteq Y_h$ by persistence and oldness.

For the reverse inclusion use weak inextensibility of $Y$ with the tester

$$
Z_l=\bigcup_{j|P=l|P}j[A].
$$

It is pinned by $P$, equivariant by postcomposition with symmetries, and necessarily accepts all of $A$. At $l=c$ each such $j$ fixes $P_N$, fixes the pinned finite labels and sends $C$ into $D\subseteq C$. Change just its value on $q_C$ to $q_C$. The resulting arrow fixes $P$ and acts identically to $j$ on each old tuple. Persistence therefore gives $j[A]\subseteq A$. Hence $Y_c\subseteq Z_c\subseteq A$.

Thus $Y$ and $cY$ are coextensive and rigid, so identical. In particular $Y$ is pinned inside $N$ and is the exact image of its current extension. No finite label needs to return to the infinite block.
