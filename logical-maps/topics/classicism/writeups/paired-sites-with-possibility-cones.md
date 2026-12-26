# Paired sites with canonical possibility cones

This variant of [symmetric integer stages of paired individuals](symmetric-integer-paired-stages.html)
uses two paired sites and attaches [canonical cones](mergers-and-cantor-entrances.html)
to realize Possibility+. The distinguished site has no singleton block.
Inextensible representatives will be empty throughout the added cones.

## Domains and interpretations

For each consistent instance of the signature schema of Possibility+,
take a pointed canonical C model realizing its formula, treating the
displayed variables as fresh names. Write $o_j$ for its root. Set
$\kappa=\max(\aleph_1,|\Sigma|)$. The individuals at $W$ form $\kappa$
disjoint doublets. At $V$ add one singleton $\{s\}$ to the same doublets.
Use all maps of either site to either site sending each block into a
block, allowing collapses. Let $G_A$ be the block automorphism group
at a paired site $A$.

For each pair $A,j$ add an arrow for each assignment $a:A\to D_e(o_j)$,
followed by all continuations within that cone. Precomposition by a
paired-site map $f$ replaces $a$ by $af$. There are no arrows back from
the cones.

At any relational type, a relation $X$ at $A$ consists of

- an extension $X_f$ on the target argument tuples for each paired arrow
  $f:A\to B$, with $X_{\pi f}=\pi[X_f]$ for $\pi\in G_B$, and
- a whole entity $X^j_a$ of that type at $o_j$ for each assignment $a$.

Require a countable pin $N\subseteq A$. Agreement on $N$ determines
the extension for a fixed paired target and the entire cone entity for a
fixed $j$. Transport by a paired arrow is precomposition in both
components, and transport to a cone takes the indicated entity. An
individual pins itself. At higher types the image of a pin pins the
transported entity. Two arrows agreeing on a pin transport the entity
identically, as seen by considering all further composites.

Use current extensions for application. Slices take the supplied
arguments along the relevant arrows. For an abstract, take the union
of its finitely many parameter pins, evaluate the body on all target
tuples at each paired arrow, and take the whole corresponding abstract
at each cone root. The union is a pin by the preceding transport fact.
Every paired automorphism acts bijectively on the typed domains,
with inverse its inverse transport. The action preserves application
by equivariance and quantification by bijectivity. It reindexes all
continuations including the assignments. The extensions of the abstract
are therefore equivariant. The construction commutes with transport,
giving substitution and conversion, including with higher quantifiers.
Distinct relations differ at a paired extension or in a cone where a
continuation separates them. The singleton test for any parameter
is available by taking its transported singleton in each paired extension
and its equality predicate at each cone. Thus equality is literal, and
necessarily coextensive abstracts coincide, as required for C.

Assign distinct individuals at $W$ to the individual constants.
Relational constants have empty paired extensions and, independently
in each cone, their realizing values there at every assignment. Their
pins are empty. Given a tuple satisfying the antecedent of Possibility+,
prescribe the assignment in the chosen cone on the tuple and on the
individuals denoted by the occurring constants, using their respective
realizing values. These prescriptions are compatible by distinctness.
Extend arbitrarily and the formula holds at that entrance. This includes
closed formulas and proves the signature schema.

## Inextensible Comprehension

Take $X$ at a paired site $A$, put $E=X_{1_A}$, and enlarge a pin $N$
to a countable union of blocks including every source singleton.
Automorphisms fixing $N$ pointwise preserve $E$ by pinning and
equivariance. Say that a map embeds a union of blocks if its restriction
is injective and sends distinct blocks into distinct blocks. A singleton
may go into a doublet.

Give $Y$ empty relations throughout all cones. For $f:A\to B$ take as
$Y_f$ all $t\cdot b$ where $b\in E$, $C\supseteq N$ is a countable union
of blocks pinning $b$, and $t:A\to B$ embeds $C$ with $t|_N=f|_N$.
Here the dot denotes typed tuple transport. This profile is pinned by
$N$ and equivariant by postcomposition. At the identity each eligible
restriction $t|_C$ extends to a block automorphism fixing $N$. The
singleton, if present, is fixed already, and $\kappa$ unused doublets
remain on both sides. Pinning of $b$ and invariance of $E$ give
$Y_{1_A}\subseteq E$, with the reverse inclusion by the identity.

At $h:A\to B$ suppose a tester $Z$ necessarily accepts every member of
$Y_h$. If $d\in Y_{gh}$ for a paired continuation $g$, let $b,C,t$ be
witnesses. Then $gh$ embeds $N$, hence so does $h$. For a pin $P$ of
$Z$, extend $h|_N$ to an embedding of $C$ using fresh doublets outside
all blocks meeting $P\cup h[N]$. There is no new singleton to assign.
Complete arbitrarily to a block map $u:A\to B$. Thus $u\cdot b\in Y_h$.
Change $g$ on those fresh doublets only to give $g'u=t$ on $C\setminus N$.
The assignments respect blocks, and equality already holds on $N$.
Consequently $g'\cdot(u\cdot b)=d$. The tester gives $d\in Z_{g'}=Z_g$.
The inclusion on cone continuations is automatic by emptiness. Once
in a cone the transported empty relation is weakly inextensible as well.
This proves inextensibility and the requisite coextension, including
for the nullary type.

## Returns and the two modalities

For each countable union $N$ of blocks of $W$ let $Q_N$ hold exactly
on paired arrows embedding $N$, with false cone components. This is
an admitted true proposition. If $q$ is true at $W$ and pinned by $N$,
then
$$
 \Box(\Diamond Q_N\to\Diamond_{\ne}q).
$$
Indeed an arrow satisfying the antecedent is paired, say $k:W\to B$,
and embeds $N$. Given any true $r$ at $B$, enlarge its pin $T$ to
whole blocks including the singleton if present. Map $k[N]$ inversely
onto $N$ by $v:B\to W$, possible on whole doublets since $W$ has no
singleton. Map all other doublets of $T$ bijectively to fresh distinct
doublets outside $N$, sending the singleton, if present, into a further
fresh doublet. Complete the map arbitrarily. A map $x:W\to B$ can
reverse these assignments on $T$, collapsing the reserved doublet to
the singleton when needed. So $vk$ fixes $N$ and $xv$ fixes $T$.
Hence $q$ at $vk$ and $r$ at $xv$. For each true $r$ we have a
continuation with $q$ where $r$ remains possible, exactly
$\Diamond_{\ne}q$ at $k$.

If $q$ witnesses $\hat{\hat\Box}p$, the displayed fact gives
$\Box(\Diamond Q_N\to p)$, so $\Box_{\ne}p$ at $W$.

Now take $L$ of type $tt$ with all propositions at paired target $W$,
all propositions admitting a pin omitting $s$ at paired target $V$,
and top throughout the cones. This has empty pin, since automorphisms
fix the singleton and carry pins to pins. At $V$ the proposition
selecting the endomorphisms fixing $s$, false elsewhere, has no pin
omitting $s$. Change just that input at the identity. Thus
$P=\forall z\,Lz$ is false at the inclusion $i:W\to V$. But $i$
embeds every $N$, so the return calculation gives $\Diamond_{\ne}q$
there for every true $q$ at $W$. Hence $\neg\hat{\hat\Box}P$.

For each current proposition $z$ at $W$, close its pin $N$ under
partners. If $\Diamond_{\ne}Q_N$ holds at an arrow, then $\Diamond Q_N$
holds there. That arrow is paired and embeds $N$. Its image of $N$
omits the target singleton whenever present since every source block
is a doublet. That image pins the transported $z$. Thus $Q_N$ witnesses
$\hat{\hat\Box}(Lz)$. Using the two-hat-to-5 implication and Barcan for
5-necessity from *The Bounds of Possibility*, Appendix D, as in the
[symmetric integer-stage argument](symmetric-integer-paired-stages.html),
we obtain
$$
 \forall z\,\Box_5(Lz),\qquad \Box_5\forall z\,Lz.
$$
So $\Box_5P$ and $\neg\hat{\hat\Box}P$ hold together at $W$.
