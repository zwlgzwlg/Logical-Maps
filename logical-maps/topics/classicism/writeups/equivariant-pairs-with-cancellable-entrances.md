# Cancellable entrances over paired sites

We construct two models of C. The common device is a site where entrances can be cancelled by a mandatory return. This rules out infinite inextensible relations without ruling out weakly inextensible representatives of infinite extensions.

## Sites and profiles

Let $A$ be a countable union of disjoint pairs and $B=A\cup\{*\}$ its enlargement by a singleton block. The ordinary sites are $A,B$, with all maps sending each block into a block. Compose in travel order. Add a site $D$, arrows $j:A\to D$, $r:D\to A$, and loops $H_n,R$ at $D$, for $n\in\mathbb N$. Require the state equations
$$jr=1_A,\qquad jH_n=jR=j,\qquad H_nR=1_D.$$
Ordinary paired maps act functorially. Further arrows will be specified for the second model only.

All arrows except the $H_n$ are mandatory. A broad tree of finite paths contains the root, is prefix closed, keeps every mandatory child, and at each retained $D$ node keeps cofinitely many entrance children.

Construct domains simultaneously at the sites by induction on type. Individuals form a singleton. A raw relational profile is an output table on paths from an initial state of an admitted deterministic system. Each state has a site and outputs a subset of the local argument product, a singleton product in arity zero. Identify tables agreeing throughout some broad tree. These classes form sets by separation on the sets of tables. Residuals are obtained by restarting at the reached state. Finite intersections and retained continuation trees are broad, so mandatory arrows act on classes. Equivalent representatives have eventually equal residual classes at the entrances, not necessarily equal classes at each entrance.

## The two systems

**Equivariant model.** Use exactly the arrows above. At each ordinary state require a finite pin $S$: paired maps to the same target agreeing on $S$ give identical next states, whose pins are contained in the image of $S$. There is no pin restriction at $D$. Require that appending an ordinary site permutation transports the current output by that permutation's action on the argument classes. This condition is inductive on type; permutations act by bijections.

Every path from an ordinary site reduces by the state equations to a paired map $f$, possibly followed by $j$. In particular, tables specified by remembering the restriction of $f$ to a fixed finite set $K$ are admissible provided their ordinary outputs are equivariant: use pin $f[K]$, retain the record across $j,r$, and ignore the loops in the $j$ state.

Every ordinary extension $U$ supported under permutations by a finite union $K$ of blocks is available. At paths ending at the starting site put $U\pi$ if $f|K$ extends to a permutation $\pi$ there, and put the empty set otherwise, including at other sites. The prescription is independent of the extension $\pi$. In particular singleton extensions exist, since each tuple has a finite pin.

**Channel model.** A counter is any deterministic system with transitions $H_n,R$ satisfying $H_nR=1$. A profile uses a finite list of slots, each either a point slot or a counter slot of a specified counter system. Slots may be dead, permanently. At an ordinary site each live slot carries a channel in $\mathbb N$ and a point of the carrier or a counter state, respectively. At $D$ live slots are tagged with a channel and retain their $A$ data, or are bare counters without a channel.

Paired maps act on points only. The arrow $j$ tags the slots; $r$ untags tagged slots and kills bare counters. The loops act only on bare counters. Additionally allow a mandatory program from either ordinary site to any site. For each source channel independently prescribe one of:

* kill its slots;
* apply a paired map to the target carrier ($A$ for $D$), leaving counter states unchanged, and assign a target channel, tagged for $D$;
* for target $D$ only, kill its point slots and make its counters bare after a prescribed finite word of counter transitions.

Outputs are arbitrary site-dependent functions of the list. These systems satisfy the displayed equations. In particular all current extensions are available using site-only outputs.

In **both** models one may start at $D$ with an arbitrary counter, output arbitrary functions of its state there, and on $r$ switch permanently to full outputs, or permanently to empty outputs. In the channel model use a single bare counter and the appropriate dead-slot output. In the equivariant model use absorbing site states after exit. This also gives all singleton extensions at $D$.

## Interpretation of C

We give the closure details of the profile interpretation, following the semantics of *Paired priority profiles*. Finite products of systems are admitted, using union pins or concatenated lists. For a raw environment $a$ and path $w$ put $v=[a_w]$. The application and abstraction rows are
$$\{\bar z:(\llbracket N\rrbracket_v,\bar z)\in\operatorname{ext}(\llbracket M\rrbracket_v)\},$$
$$\{(b,\bar z):\bar z\in\operatorname{ext}(\llbracket M\rrbracket_{v[x:=b]})\}.$$
These are functions of the outer parameter states. In the equivariant model induction gives equivariance: transport of the bound domain is bijective, and transported parameters have transported extensions. Logical constants use the current truth tables, equality diagonals and quantifier tests on entire site domains. Other constants denote the individual or relational top.

Intersection of the finitely many parameter agreement trees gives independence of representatives, simultaneously for all bound arguments. Concatenation gives the residual identity for term evaluation on coherent raw representatives, hence substitution by induction, including under binders. The rows give β and η at every path. Singleton tests separate classes. This validates H; an H-provable biconditional holds at every shifted environment for every bound argument, giving identical abstract tables and validating Logical Equivalence, hence C.

Necessity, identity to top, is truth throughout some broad tree. Thus $\Box X[a]$ tests transported membership and $P\le X$ tests row inclusion throughout such a tree. Frege finiteness agrees with ordinary finiteness: zero and successor count current extensions by induction using singleton extensions and finite unions, and the set of standard numeral denotations is available as an inductive extension. In the equivariant model this set is permutation invariant.

## Necessary finite inextensibility

At $D$ let $s$ be transport of argument tuples by $R$. First, if $Q$ is weakly inextensible with extension $E$, then
$$\operatorname{ext}(Q_R)\subseteq s[E].$$
Indeed use a counter remembering the reduced loop word, cancelling $H_nR$ repeatedly. Output full except at reduced word $R$, where output $s[E]$; after exit output permanently full. Every fixed member of $E$ necessarily passes, since cancellation preserves its raw state. Apply weak inextensibility and inspect the mandatory return.

Now let $P$ be inextensible at $D$ with extension $U$. For cofinitely many $n$, $P_{H_n}$ is weakly inextensible. By the preceding inclusion and cancellation,
$$U\subseteq s[\operatorname{ext}(P_{H_n})].$$
If $U$ is infinite choose, at these entrances, members $b_n$ of the indicated extensions with pairwise distinct return images. Use another reduced-word counter, outputting full except at reduced word $H_n$ for these indices, where it omits $b_n$. After exit output permanently full.

For any fixed raw tuple, at each node of reduced word empty discard the entrance children at which the transported tuple hits the designated omission. There is at most one, since a hit forces its return image to equal the current tuple class. Keep all other children. Every word reducing to a single $H_n$ consists of a cancelled prefix, that entrance, and a cancelled suffix, so the tuple passes throughout the resulting broad tree. Thus the tester necessarily contains each member of $U$. Yet row inclusion fails at cofinitely many direct entrances, contradicting weak inextensibility of $P$ itself.

At either ordinary site choose a mandatory path into $D$ with a mandatory left inverse in travel order: at $A$ use $j,r$; at $B$ first embed its blocks into distinct pairs of $A$, with a paired retraction. Inextensibility persists down mandatory paths by restriction of a witnessing tree. The residual in $D$ therefore has finite extension $F$. The finite disjunction of tuple identities to members of $F$ necessarily contains each of them. Weak inextensibility bounds the residual by this disjunction, whose extension on the inverse path has at most $|F|$ members. The original relation is therefore finite. Empty disjunctions and zero argument tuples are included. The schema holds at all sites, hence necessarily.

## Equivariant comprehension and completeness

At $D$ every extension $U$ has a weakly inextensible representative: use the reduced-word counter outputting $U$ at empty reduced word and empty elsewhere, permanently empty after exit. Any test necessarily containing each fixed member of $U$ contains this representative, since at cancelled words every state is restored.

At an ordinary site $C$ take $U=\operatorname{ext}(X)$ and cover the pin of $X$ by finitely many whole blocks $K$, including the singleton if present. Use the supported-extension table $Y$ constructed above. Suppose $Z$ necessarily contains each fixed member of $U$ and has pin $L$. At a row $f:C\to C$ where $Y$ uses $U\pi$, take $a\in U$. Choose a finite union of blocks supporting $a$. A permutation $h$ fixing $K$ moves its remaining support away from $L\cup K$. Then $ah\in U$. Choose a paired map $d$ agreeing with $f$ on $L$ and acting on the moved support as $h^{-1}\pi$. These prescriptions are compatible on $K$ and otherwise use disjoint blocks. Thus $(ah)d=a\pi$ and $Z(d)=Z(f)$. The mandatory path $d$ gives the desired membership. All other rows of $Y$ are empty, proving weak inextensibility. This establishes necessary weakly inextensible comprehension.

For Boolean completeness at $A$, let $U$ be the current extension of a property of entities of relational type $\tau$, supported by finitely many pairs $K$. For each reduced path $f$ or $fj$, define the candidate meet by intersecting the outputs of all $w\in U$ over all paired maps $g$ to the same ordinary target agreeing with $f$ on $K$, retaining the same optional final $j$. This depends only on the finite record and is equivariant at ordinary targets, so is admitted. It is a lower bound.

If $z$ is any lower bound with pin $L$, fix $w\in U$ with pin $S$ and such a $g$. Choose a permutation $h$ fixing $K$ and moving the blocks of $S$ outside $K$ away from $L\cup K$. Then $w_h\in U$. Choose $d$ agreeing with $f$ on $L$ and satisfying $d(hx)=g(x)$ on $S$, in ordinary function notation. Compatibility follows as before. At the prescribed target, with or without final $j$, we have
$$z(f)=z(d)\subseteq w_h(d)=w(g),$$
where the notation suppresses the common final $j$. All reduced rows are mandatory. Thus $z$ lies below the candidate, proving the stated GLB biconditional, including for empty $U$.

## Channel Barcan

At $A$ suppose $\Box Xz$ for every proposition $z$. Fix any raw path $w$ to a site $E$. On each original channel its effect is one of the program prescriptions: once made bare, counters can only undergo loop words or die on exit; otherwise paired maps compose and counter data persist. A mandatory program $d$ can therefore duplicate $w$ on all channels of $X$.

Given any proposition $b$ at $E$, use fresh source channels, one per live slot of a realization of $b$. For a point choose a source point and a paired map sending it to the required target point. For a counter start with its required state. Prescribe the required channel and tag, or bare activation with empty word. Retain dead slots and use the same output function as for $b$. The resulting source proposition $z$ has residual literally realizing $b$ after $d$. Meanwhile $X_d=X_w$ on raw states. Mandatory membership at $d$ proves $b\in X(w)$. This holds for every path and every target proposition, giving $\Box\forall p\,Xp$.

## The modal gap

Use the two C results stated in *Paired priority profiles*: two-hat necessity implies 5-necessity, and 5-necessity satisfies Barcan.

Let $Y^{tt}$ have full extension at $A,D$ and at $B$ contain exactly the propositions admitting a realization whose ordinary pin omits $*$; in the channel model use the set of live point-slot positions as pin. These site-only outputs are admitted, since the condition is permutation invariant in the equivariant model. The $B$ extension is proper: the proposition remembering the image of $*$ and testing whether it is the singleton at $B$ distinguishes two paired maps agreeing off $*$. Use the reduced-map record in the first model and one point slot in the second. Put $P=\forall z\,Yz$.

For each proposition $z$ at $A$ we show $\hat{\hat\Box}Yz$. In the equivariant model cover its pin by finitely many pairs $S$ and let $q$ test injectivity of the reduced map on $S$, including at a final $j$. This is an admitted equivariant table. While injective, the image of $S$ misses the singleton; lost injectivity cannot be recovered.

In the channel model put two guard point slots in the channel of each initial live point slot of $z$, occupying its whole pair. Let $q$ say that every guard pair is live with distinct positions. This holds initially. Channel programs treat the two guards alike and transport them with the original point. While $q$ holds, no guarded point at $B$ can occupy the singleton. Death or coincidence of guards is irreversible.

Thus in both models $q$ is initially true and wherever $Yz$ fails, $q$ is permanently false. There $\Box_{\ne}\neg q$ holds with witness top. This proves the two-hat claim. The cited C results now give $\Box_5P$.

Finally take the mandatory inclusion $i:A\to B$. For any true $q$ at $A$ and true $v$ at $B$, choose a pair of $A$ disjoint from a pin for $v$. Let $f:B\to A$ fix $A$ and send $*$ into that pair. Let $g:A\to B$ be inclusion except for collapsing that pair to $*$. Then $if=1_A$ and $fg$ fixes the pin of $v$. Hence $q_{if}$ and $v_{fg}$ are true. At $f$ the transported $q_i$ is true and $v$ is possible, so $v$ cannot witness $\Box_{\ne}\neg q_i$. Consequently $\neg\Box_{\ne}\neg q_i$ holds at the inclusion, where $P$ fails. No true $q$ witnesses two-hat necessity of $P$. Both models therefore refute the proposed modal implication.
