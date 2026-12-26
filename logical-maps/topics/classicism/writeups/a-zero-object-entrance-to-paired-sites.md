# A zero-object entrance to paired sites

Gallin extensional comprehension is compatible with necessary Boolean completeness at every relational type, necessary weakly inextensible comprehension, and the failure of the necessary implication from 5-necessity to two-hat necessity. The same model has transversal choice at its distinguished site.

The construction uses the paired-block symmetry of **symmetric-integer-paired-stages**, but only two ordinary sites are needed. The additional site is a zero object. Its unique incoming arrows permit a particularly simple construction of persistent coextensions, without requiring persistence of distinctness at the other sites.

## Sites and domains

Use sites $R,0,1$. At each ordinary site take a distinguished individual $*$ and countably infinitely many disjoint doublets. At $1$ add a singleton block $\{a\}$. The doublets can be taken literally common to the two sites. At $R$ the individual domain consists just of $*$.

An ordinary arrow between ordinary sites fixes $*$ and sends each block into a block, with neither injectivity nor surjectivity required. The distinguished individual is not one of the blocks. In addition, between every ordered pair of sites put a zero arrow, with individual map constant at $*$. These are the only arrows involving $R$. Compose ordinary arrows by composition of maps, and make any composite involving a zero arrow zero. The identity at $R$ is its zero endomorphism; the other identities are ordinary identities. These prescriptions give a category.

Write $G_m$ for the block automorphisms at an ordinary site $m$, fixing $*$, and take $G_R$ trivial. In particular, the automorphisms at $1$ fix $a$.

Inductively, an entity $X$ of type $\alpha_1\cdots\alpha_d t$ at $n$ assigns to each arrow $h:n\to m$ a subset $X_h$ of the product of the argument domains at $m$. For $d=0$ this is a truth value. Impose two conditions:

* Some finite set $N$ of source individuals pins the ordinary extensions: ordinary arrows to the same target agreeing on $N$ have equal extensions.
* For every arrow $h:n\to m$ and $\pi\in G_m$, one has $X_{\pi h}=\pi[X_h]$, using typed transport on tuples.

In particular the extensions at zero arrows are invariant under the target group. There is no pinning comparison between zero and ordinary arrows.

Transport of a relational entity is given by $(hX)_g=X_{gh}$. For ordinary $h$ the image of a pin pins the transport; for zero $h$ the transport has empty pin. Equivariance is preserved in both cases. The identity and composition laws hold at every type.

Here are the closure details for the higher-order interpretation. At an identity arrow take the present extension, and interpret application by fixing the supplied arguments and transporting those arguments at continuations. Relational identity is literal equality of profiles, equivalently agreement on all continuation extensions and all target tuples. If two ordinary maps agree on a pin of a parameter, they transport it equally as a whole entity: postcomposition by an ordinary map preserves agreement, and postcomposition by a zero map gives identical arrows. For individual parameters include the individuals themselves in the pin. A finite union of parameter pins therefore pins the extension defined by a lambda body, including when the body has higher quantifiers or modalities. At a target, each $\pi\in G_m$ acts bijectively at every type, preserving application by the equivariance condition. It preserves modal evaluation since precomposition by $\pi$ bijects the outgoing arrows. Thus evaluation of the body with transported parameters and arguments gives the required equivariance, including at zero arrows. This proves lambda closure, with the same argument for any remaining argument places of a curried term. Quantifiers range over the whole indicated domains. As usual, equality of a proposition to truth amounts to truth at every continuation, giving the box of C.

Interpret any nonlogical constants at $R$ and transport them to the other sites. There is a unique arrow from $R$ to each site, so these interpretations are coherent along every arrow, and the closure argument applies with constants as well.

## Gallin comprehension and choice at the entrance

Write $r_m:m\to R$ for the unique return. Given any relation at $R$ with present extension $E$, define $Y$ at the unique arrow $R\to m$ by

$$Y_{R\to m}=\{b:r_m b\in E\}.$$

Here and below transport of a tuple is componentwise. This is admissible: $r_m\pi=r_m$ gives invariance, and there are no ordinary arrows out of $R$. It has present extension $E$ because $r_R$ is the identity. For every $g:m\to l$, the equation $r_lg=r_m$ gives

$$b\in Y_{R\to m}\quad\Longleftrightarrow\quad gb\in Y_{R\to l}.$$

Consequently both $Y$ and its pointwise negation are persistent. This proves the full Gallin schema at $R$, without asserting identity of $Y$ with the given relation.

Every external subset of a current argument product at $R$ is also an admitted present extension: prescribe that subset at the identity and empty extensions elsewhere. Thus an ordinary set-theoretic transversal for any current equivalence relation gives an admitted property at $R$, at every type.

## Boolean completeness throughout the model

The relational order is inclusion at all continuation extensions. At $R$ arbitrary pointwise unions of profiles are admitted, since the only restriction is target invariance.

At an ordinary site $n$, let $A$ be an admitted property of relations of a fixed type and $E=A_{1_n}$ its present extension. Enlarge a finite pin $N$ of $A$ to contain $*$, whole blocks whenever they meet the pin, and the singleton if present. The subgroup of $G_n$ fixing $N$ pointwise preserves $E$, by pinning and equivariance.

For ordinary $f:n\to m$ define

$$J_f=\bigcup\{X_k:X\in E,\ k:n\to m\text{ ordinary},\ k|_N=f|_N\}.$$

For a zero arrow $h$ set $J_h=\bigcup_{X\in E}X_h$. The pin is $N$; equivariance on ordinary arrows follows by bijectively postcomposing the eligible maps, and on zero arrows by invariance. Taking $k=f$ shows that $J$ is an upper bound.

Suppose $Z$ is another upper bound, with pin $T$. For a contribution $X_k$ to $J_f$ take a pin $L$ of $X$, closing both $T$ and $L$ under partners. Choose $\pi\in G_n$ fixing $N$ pointwise and moving the doublets of $L$ outside $N$ off $T$. There are infinitely many doublets and only finitely many to avoid. An ordinary map $s:n\to m$ can be prescribed as $f$ on $T$ and as $k\pi^{-1}$ on $\pi[L]$: the overlap lies in $N$, where the prescriptions agree, and the prescribed blocks can be completed arbitrarily. Then $\pi X\in E$ and

$$X_k=X_{s\pi}=(\pi X)_s\subseteq Z_s=Z_f.$$

At zero arrows the upper-bound condition already gives the inclusion. Hence $J$ is the least upper bound. Pointwise complementation and lambda closure, applied to the property of complements of members of $E$, now give the required greatest lower bound. The construction works for every admitted family, including at type $t$, at all three sites.

## Weakly inextensible comprehension throughout

At $R$ use the representative with extension $E$ at the identity and empty extensions elsewhere. Any tester necessarily accepting its present members includes this representative.

At an ordinary site $n$ take a relation with present extension $E$ and a finite enlarged pin $N$ as above. Define $Y$ to be empty except on ordinary endomorphisms $f$ of $n$ for which some $\pi\in G_n$ agrees with $f$ on $N$. On these put $Y_f=\pi[E]$. This is well-defined since the pointwise stabilizer of $N$ preserves $E$. The rule is pinned by $N$, equivariant under postcomposition by automorphisms, and has present extension $E$.

If $Z$ necessarily accepts every present member of $Y$, enlarge a pin $T$ of $Z$ under partners. For an eligible $f$, a witnessing $\pi$, and $b=\pi c$ with $c\in E$, take a block-closed finite pin $L$ for the tuple $c$, including its individual entries. Choose $\rho\in G_n$ fixing $N$ pointwise and moving the doublets of $L$ outside $N$ off $T$. Prescribe an ordinary endomorphism $s$ as $f$ on $T$ and as $\pi\rho^{-1}$ on $\rho[L]$. The overlap lies in $N$ and the prescriptions agree there. Since $\rho c\in E$ and $s\rho c=\pi c$ by pinning, the tester hypothesis gives $b\in Z_s=Z_f$. All other extensions require nothing. This proves $Y\le Z$, as required for weak inextensibility. The argument includes empty argument lists.

## The modal failure at site 0

Use the two modal facts of C employed in **symmetric-integer-paired-stages**: two-hat necessity implies 5-necessity, and the Barcan formula for 5-necessity. We construct a property $B$ of propositions at $0$. Its extension at an arrow into $1$ consists of the propositions admitting a finite pin omitting $a$; at every other target its extension is universal. This target-only rule is admissible because the group at $1$ fixes $a$ and transports pins to pins. Put $P=\forall z\,Bz$.

At $1$ there is a proposition true exactly on ordinary endomorphisms sending $a$ to itself. It is equivariant and pinned by $\{a\}$, but no pin omitting $a$ suffices: change only the image of $a$ at the identity. Thus $P$ is false at the ordinary inclusion $u:0\to1$.

For every true proposition $q$ at $0$, one has $\Diamond_{\ne}q$ at $u$. Indeed, given any true $r$ at $1$, pick a doublet outside its finite pin. Return by an ordinary $v:1\to0$ fixing the common individuals and sending $a$ into that doublet. Then $vu=1_0$. Take $x:0\to1$ fixing the other doublets and collapsing the chosen one onto $a$. The loop $xv$ fixes the pin of $r$. Hence $q$ holds at $vu$ and $r$ at $xv$, exactly the witnesses required by the dual definition of $\Diamond_{\ne}$. Since $P$ fails at $u$, no true $q$ witnesses two-hat necessity of $P$.

Conversely, fix any proposition $z$ at $0$ and close a finite pin $N$ of it under partners. Let $q_N$ select the ordinary endomorphisms of $0$ injective on $N$. This is an admitted true proposition. If $\Diamond_{\ne}q_N$ holds at an arrow $k$ out of $0$, then $\Diamond q_N$ holds there, by using truth as the true test in the dual definition. In particular $k$ is ordinary and injective on $N$, since a continuation yields an ordinary composite injective on $N$. If its target is $1$, no member of a doublet in $N$ can map to $a$: its partner would have to map there too. Also $*$ cannot map to $a$. Consequently $k[N]$ pins $kz$ and omits $a$. At other targets the extension of $B$ is universal. This proves two-hat necessity of $Bz$ for every current $z$.

The modal facts cited above now give $\forall z\,\Box_5(Bz)$ and then $\Box_5P$ at $0$. The local implication therefore fails at $0$. Since $0$ is accessible from $R$ by its zero arrow, the necessary implication fails at $R$, where all the asserted positive principles hold.
