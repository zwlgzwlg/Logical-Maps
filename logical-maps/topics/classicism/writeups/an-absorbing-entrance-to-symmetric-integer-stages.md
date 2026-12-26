# An absorbing entrance to symmetric integer stages

There is a site satisfying both sentence B schemas, Vanishing Actuality and Everything Entails Its ND-Necessity, at which the necessary implication from 5-necessity to two-hat necessity fails. The construction also preserves necessary Boolean Completeness and necessary Weakly Inextensible Comprehension at every relational type.

The starting point is **Symmetric integer stages of paired individuals**. We omit its words, add a distinguished individual, and introduce a new site and a new class of arrows. The important distinction is between symmetry under translation on the new arrows and unrestricted dependence on the target stage on the old arrows.

## Sites and arrows

Use the integer sites together with a new site $s$. At every site there is a distinguished individual $*$. At $s$ this is the only individual. At integer site $n$, in addition to $*$, each integer coordinate $i$ contains $\aleph_1$ ordinary doublets and, if $i\le n$, one singleton block. Use the same ordinary doublets at all stages, with labels chosen uniformly across coordinates.

The ordinary arrows between integer sites fix $*$, preserve coordinates and send each block into a block. They can identify members of a doublet. The only other ordinary arrow is $1_s$.

For every ordered pair of sites $a,b$ add an arrow $\zeta_{ab}:a\to b$ sending every individual to $*$. These are formally new arrows, even at $s$. A composite involving any such arrow is the corresponding new arrow; otherwise composition is ordinary function composition. This gives an associative category with the specified ordinary identities.

Let $G_n$ be the ordinary block automorphism group at $n$, and let $G_s$ be trivial. Translation $T_d$ adds $d$ to all integer sites and coordinate labels, fixes $s$ and $*$, and relabels arrows accordingly.

## Higher types and closure

At relational type $\alpha_1\cdots\alpha_k t$ use profiles $X$ assigning to every arrow $h:a\to b$ a subset $X_h$ of the product of the argument domains at $b$. For $k=0$ these are truth values. Impose three conditions:

1. A countable pin of source individuals determines the extensions on ordinary arrows at fixed target: agreement on the pin suffices.
2. For $\pi\in G_b$, require $X_{\pi h}=\pi[X_h]$ on all arrows.
3. On the new arrows require
   $$X_{\zeta_{a,T_db}}=T_d[X_{\zeta_{ab}}].$$

Here transport along $h$ is precomposition: $(hX)_g=X_{gh}$. Translation of a profile is simultaneous relabelling of all its arrows and their tuple extensions. The definitions proceed by type: the actions on argument tuples have already been defined when a profile domain is constructed.

Translation preserves the three conditions and has inverse translation by $-d$. Ordinary transport carries a pin to its image; transport along a new arrow has empty pin, since all its continuations are new arrows. Target equivariance is preserved by precomposition, and the third condition is preserved since $\zeta_{bc}h=\zeta_{ac}$ for every $h:a\to b$. Thus transports are defined at every type, satisfy the identity and composition laws, and commute with simultaneous translation.

Two further whole-entity facts are useful. Ordinary maps agreeing on a parameter's pin transport that parameter equally: on ordinary continuations use pinning, and on new continuations the composites coincide. Also, for every parameter $x$ at $a$,
$$T_d(\zeta_{ab}x)=\zeta_{a,T_db}x.$$
For relational parameters this follows by comparing extensions on every continuation using condition 3; for individuals it follows from the fixed point $*$. In particular the displayed equation does not require translating the source parameter.

Interpret individual constants by $*$ and relational constants by the everywhere-empty profiles. These assignments are preserved by all arrows and translations. Ordinary automorphisms act as isomorphisms of local typed structures by condition 2, with inverse given by the inverse arrow. Translation is likewise an isomorphism between the corresponding typed structures, including their entire continuation diagrams.

For lambda closure, take the union of the pins of the finitely many parameters, using singleton pins for individuals. Ordinary maps agreeing there give identical transported parameters. Equivariance of the body gives condition 2, and translation invariance of satisfaction together with the whole-entity equation gives condition 3. These invariance arguments include quantification, since the relevant maps are bijections on the typed domains, and the modal operator, since the corresponding continuation diagrams are isomorphic. This is the profile interpretation of C: application uses the current extension, whereas identity of relational entities is equality of extensions on **all** continuations and all target tuples. No identification of merely currently coextensive entities is made.

## The entrance

At $s$ the proposition $A$ true just on $1_s$ is admitted. It entails every current truth. Moreover, no continuation of a new arrow can be $1_s$, so $\Box(\Diamond A\to A)$ holds. This proves Vanishing Actuality and gives ND-necessity of every current truth, using $A$ itself as witness.

In fact fix any proposition $p$ at $s$. Its truth value on $\zeta_{sn}$ is independent of the integer $n$, by condition 3. Suppose it is true there. At $n$ let $q$ select all ordinary arrows out of $n$ and no new arrows. This is an admitted true proposition. If $\Diamond q$ holds after an arrow $h$, then $h$ must be ordinary, hence its target is an integer. The composite $h\zeta_{sn}$ therefore satisfies $p$. Thus $q$ witnesses ND-necessity of the transported $p$. At either arrow from $s$ to $s$, every transported truth is ND-necessary by the earlier argument at $s$. This proves
$$\forall p\,(p\le\Box_{\ne}p).$$

Every site can return to $s$ by a new arrow. Closed sentences of the specified signature have their original truth values on returning there, because the interpretations of the constants are preserved. Consequently both sentence B schemas hold at $s$.

Since $\Diamond_{\ne}q\to\Diamond q$, ND-necessity implies two-hat necessity. We use the C theorem that two-hat necessity implies 5-necessity, as in **Symmetric integer stages of paired individuals**. Hence at $s$ every truth is 5-necessary and the local implication from 5-necessity to two-hat necessity holds by factivity.

## The failure at an integer site

At site $0$ define a property $Y$ of propositions. Its extension contains all propositions on new arrows and on ordinary arrows to $n<1$. On ordinary arrows to $n\ge1$ it contains exactly the propositions admitting a countable pin omitting the singleton at coordinate $1$. This has empty source pin and is equivariant, since target automorphisms fix the singleton and carry pins to pins. Its unrestricted extension on new arrows satisfies condition 3.

Put $P=\forall z\,Yz$. On ordinary arrows it selects exactly the targets below $1$. Indeed, at $n\ge1$ the proposition selecting ordinary endomorphisms fixing the indicated singleton is admitted and has no pin omitting it: change only its image at the identity. On new arrows $P$ is true.

Let $u:0\to1$ be the ordinary inclusion. For every true $q$ at $0$, we have $\Diamond_{\ne}q$ at $u$. To see this, take any true $r$ at $1$ and choose an ordinary coordinate-$1$ doublet disjoint from its pin. Return by $v:1\to0$ fixing the ordinary individuals and old singletons and sending the new singleton into that doublet. Then $vu=1_0$. Go forward by $x:0\to1$ collapsing the chosen doublet onto the new singleton and otherwise using the inclusion. The composite $xv$ fixes the pin of $r$. Thus at $v$ we have both the transported $q$ and $\Diamond r$. This is precisely the witness required for each true $r$ in the dual definition of $\Diamond_{\ne}q$. Since $P$ is false at $u$, no true $q$ witnesses two-hat necessity of $P$.

Conversely take any current proposition $z$ at $0$. Enlarge its pin to a countable set $N$ containing the partners of its coordinate-$1$ members. Let $q$ select ordinary endomorphisms of $0$ injective on $N$. This is a true admitted proposition. If $\Diamond_{\ne}q$ holds after $k$, some continuation makes the composite satisfy $q$. In particular $k$ is ordinary and injective on $N$. No coordinate-$1$ member of $N$ can then be mapped to a singleton, since its partner would have the same image. Consequently the image pin for $kz$ omits the indicated singleton whenever present. This proves two-hat necessity of $Yz$ for every current $z$.

By the implication from two-hat to 5-necessity and the Barcan theorem for 5-necessity, both used in **Symmetric integer stages of paired individuals**, we obtain $\Box_5\forall z\,Yz$. Thus $P$ separates the two modalities at $0$. The arrow $\zeta_{s0}$ makes this a failure of the **necessary** implication at $s$: the quantifier at its target ranges over the entire domain at $0$, not just propositions transported from $s$.

## Completeness, comprehension and local choice

Apply [amalgamation on pins](symmetric-integer-paired-stages.html) to the ordinary
arrows at integer sites. Close countable pins under partners and add all source
singletons and $*$. The same separation of doublets works without words and fixes
$*$. At $s$ the only ordinary row is unrestricted. At any source take pointwise
unions and intersections on the independent new arrows. Both target symmetries and
translations in conditions 2 and 3 act by bijections of the **whole tuple domains**,
so the two conditions survive these operations at every relational type. This
extends the propositional calculation to necessary Boolean Completeness in full.

For Weakly Inextensible Comprehension at an integer site, take any current extension $E$ of a relation $X$ and enlarge its pin $N$ as above. Give $Y$ empty extensions on new arrows. On an ordinary $f$ put into $Y_f$ all $t a$ with $a\in E$, where $t$ agrees with $f$ on $N$ and embeds some countable block-closed pin $C\supseteq N$ of $a$. Embedding means injectivity with distinct blocks sent into distinct blocks. This rule is pinned and equivariant. At the identity each such restriction on $C$ extends to an automorphism fixing $N$, so the current extension is exactly $E$.

Suppose $Z$ necessarily accepts every current member of $E$. For a contribution $t a$ at $f$, choose a source automorphism $\pi$ fixing $N$ and moving the additional doublets of $C$ off a block-closed pin of $Z$ and off $N$. Take $r$ agreeing with $f$ on that pin and on $N$, and with $t\pi^{-1}$ on $\pi[C\setminus N]$. These prescriptions extend blockwise. Now $\pi a\in E$, so $ta=r(\pi a)\in Z_r=Z_f$. This proves weak inextensibility, including for propositions. At $s$ use the desired current extension at $1_s$ and empty extensions elsewhere. Thus comprehension holds necessarily.

Finally every external subset of a current tuple domain at $s$ is represented by that same identity-only construction. For any current serial binary relation, ordinary set-theoretic choice selects a functional subrelation and the construction admits it. This proves Relational Choice at $s$, without asserting its necessity.
