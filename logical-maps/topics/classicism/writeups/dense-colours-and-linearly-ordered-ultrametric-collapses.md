# Boolean Completeness and .3 without a transversal

There is a model of C satisfying both necessary Boolean Completeness and necessary .3 in which Transversal fails for individual properties. Thus even the conjunction of the two boxed principles does not imply Transversal.

The construction uses the symmetric ideally-full action semantics of *Symmetric ideally-full model: automorphisms of infinitely many infinite classes*. The change of arrow monoid is essential: collapses are controlled by a linearly ordered set of distances, and the equivalence classes witnessing failure of Transversal are dense at every distance scale.

## The coloured ultrametric space

Put $D=\mathbb Q_{>0}$ and let $A$ consist of the functions $D\to\mathbb N$ of finite support. For distinct $a,b$ put

$$d(a,b)=\max\{r:a(r)\ne b(r)\},$$

and put $d(a,a)=0$. This is a countable ultrametric space. Partition it into countably many colours, each meeting every nonempty open ball infinitely often. To do this, assign fresh points successively to the countably many requirements for rational-radius balls, colours and multiplicities, then colour the remaining points arbitrarily. Write $a\sim b$ for equality of colour.

We use two extension facts.

First, a finite configuration can be extended by a new point with any prescribed consistent positive rational distances to the old points, in any prescribed colour, avoiding any finite forbidden set. Indeed, let $b$ be a nearest old point and $r$ the prescribed distance to it. Copy $b$ above level $r$ and choose a value at $r$ unused by the old points. The ultrametric inequalities make the resulting distances precisely the prescribed ones: the distance to $x$ is $\max\{r,d(b,x)\}$. The entire open ball of radius $r$ about the resulting point has these distances, so supplies the desired colour and avoidance. The empty configuration is immediate.

Second, a finite partial bijection preserving distances up to a fixed increasing bijection of $D$, and colours up to a fixed permutation of the colours, extends to a total bijection with those transformation laws. Apply the first fact alternately in the two directions in a back-and-forth enumeration. The uncoloured version also holds, omitting the colour prescriptions. Any finite strictly increasing correspondence of positive rational levels extends to an increasing bijection of $D$, by interpolation.

## Arrows, domains and interpretation

An arrow is a surjection $s:A\to A$ satisfying

$$d(sa,sb)=\phi_s(d(a,b)),$$

where $\phi_s(0)=0$, its zero fibre is an initial segment of $D\cup\{0\}$, and on its positive-valued part it is an increasing bijection onto $D$. These arrows contain the identity and are closed under composition. Let $G$ consist of the invertible arrows preserving $\sim$ in both directions.

In particular, given $c\in D$ and an increasing bijection $\psi:(c,\infty)\cap D\to D$, deleting coordinates at levels at most $c$ and reindexing the remaining coordinates by $\psi$ gives an arrow. Its fibres are closed balls of radius $c$. Postcomposition by any uncoloured isometry is allowed.

Use one object with individuals $A$. Recursively, at each relational type admit all profiles $X$ assigning an extension $X_s$ of admitted argument tuples to every arrow, subject to:

- **Finite pinning:** some finite $P\subseteq A$ satisfies $X_s=X_t$ whenever $s|_P=t|_P$.
- **Symmetry:** $X_{gs}=g[X_s]$ for every $g\in G$.

Transport is ordinary application on individuals and $(sX)_k=X_{ks}$ on profiles, acting componentwise on tuples. Composing on the left shows that agreement on a pin implies equality of the entire transported entities. Transport preserves symmetry and sends a pin $P$ to a pin $s[P]$. Identity and composition act functorially.

These domains are closed under typed lambda abstraction. Each $g\in G$ acts bijectively at every type, and symmetry makes it preserve present application. It preserves literal identity and quantification over admitted domains. For the modal clause, right multiplication by $g$ permutes the arrows. Induction on evaluation therefore gives equivariance, treating constants as parameters. The extension of a lambda profile at $s$ is evaluated with transported parameters; consequently it is pinned by the union of their finitely many pins and symmetric by equivariance. Individuals use singleton pins. This argument applies also to higher-type parameters and quantifiers.

Relational identity is equality of profiles, equivalently necessary coextension, whereas current coextension compares only extensions at the identity. Entailment $X\le Y$ is inclusion $X_s\subseteq Y_s$ at every arrow. The domains also contain the haecceity profile $s\mapsto\{sx\}$ for each entity $x$.

For any admissible signature, interpret individual names by a fixed individual and relational names by empty profiles at the root. Use the rooted history unfolding with these values transported along the composite arrow of each history. The pure principles below are evaluated in the same one-object domains at every history.

## Necessary .3

The kernels of any two arrows $s,t$ are comparable by inclusion, since each is given by a distance initial segment. If $\ker s\subseteq\ker t$, define $u(sa)=ta$. This is well-defined and onto. Its distance transformation sends $\phi_s(r)$ to $\phi_t(r)$, which is well-defined, collapses an initial segment, and is strictly increasing and onto on the surviving distances. Thus $u$ is an arrow and $t=us$.

If both disjuncts of .3 failed, there would be an arrow $s$ at which $\Box p\land\neg q$ holds and an arrow $t$ at which $\Box q\land\neg p$ holds. The factorization $t=us$ contradicts the first necessity assertion, and the opposite factorization contradicts the second. This works for arbitrary admitted propositions at every history.

## Finite amalgamation with colour preservation

Let $P\subseteq Q,L$ be finite and suppose arrows $s,t$ agree on $P$. We claim that there are $g\in G$ fixing $P$ pointwise and preserving each colour individually, and an arrow $u$, such that

$$u|_Q=s|_Q,\qquad ug|_L=t|_L.$$

Choose a positive rational $c$ strictly above all positive distances in $Q$ collapsed by $s$ and strictly below all distances in $Q$ surviving under $s$, omitting vacuous bounds. Choose an increasing bijection $\psi:(c,\infty)\cap D\to D$ agreeing with $\phi_s$ on those surviving distances. This is possible by finite interpolation.

Form the projection with cutoff $c$ and regrading $\psi$. The projected configuration of $Q$ and the configuration $s[Q]$ have exactly matching distances, including zero distances. By uncoloured isometry extension, postcompose the projection to obtain an arrow $u$ agreeing with $s$ on $Q$. Its fibres remain closed balls of radius $c$.

We next prescribe an increasing correspondence $\alpha$ on the positive distances occurring in $L$. For a distance $r$ surviving under $t$, put

$$\alpha(r)=\psi^{-1}(\phi_t(r)).$$

For the collapsed positive distances choose strictly increasing values in $(0,c)\cap D$, fixing every such distance occurring in $P$. This is possible by density: those fixed levels already lie below $c$. The surviving distances occurring in $P$ are fixed by the displayed prescription as well, since $s,t$ agree on $P$. Thus $\alpha$ extends to an order automorphism of $D$ fixing all positive distances in $P$.

Realize a copy $x\mapsto y_x$ of $L$ with distances transformed by $\alpha$, requiring

$$y_p=p\ (p\in P),\qquad uy_x=tx,\qquad y_x\sim x.$$

For this, work separately in each fibre $u^{-1}(b)$ for $b\in t[L]$. The prescribed points from $P$ already lie in the appropriate fibre and have the required distances. All required positive distances within a fibre are below $c$, so the one-point extension fact adds the remaining points in their prescribed colours while staying in that ball. If there is no prescribed initial point, choose a first point of the required colour in the ball. Between distinct fibres the distances are automatically the required ones, since $\psi$ is injective on the surviving levels and the target distances are those given by $t$.

By coloured back-and-forth, this finite map extends to an invertible distance regrading $g$ preserving every colour individually. It fixes $P$ and has $ug|_L=t|_L$, proving the claim.

## Necessary Boolean Completeness

Apply the [join and meet argument by amalgamation on pins](symmetric-integer-paired-stages.html)
with family pin $P$ and enlarged pins $Q,L$. The preceding construction supplies
the required arrow $u$ and symmetry $g$ for $s,t$ agreeing on $P$. All pinned
equivariant profiles are admitted, so the argument applies to every relational
type, including $t$, at every history.

## Failure of Transversal

Suppose an admitted classifier $F$ selects exactly one individual property from each current coextension class, and let $P$ pin $F$. Choose a colour $C$ disjoint from $P$ and $a\in C$. The profile $X_a$ given by

$$(X_a)_s=[s(a)]_{\sim}$$

is symmetric and pinned by $\{a\}$, with current extension $C$. Let $Y\in F_1$ be the unique selected property with $Y_1=C$.

Every $g\in G$ fixing $P$ pointwise and preserving each colour individually fixes $Y$ as an entire entity. Indeed, $g[F_1]=F_1$ by pinning and symmetry, and $(gY)_1=g[C]=C$, so uniqueness gives $gY=Y$.

Choose another colour $C'$ disjoint from $P$. Coloured back-and-forth gives an isometry $h\in G$ fixing $P$ pointwise and interchanging $C,C'$, using the transposition of those colours. Let $T$ be a finite pin of $Y$ enlarged to contain $P$.

Apply finite amalgamation with $Q=L=T$, $s=1$ and $t=h$. It supplies a colour-preserving $g$ fixing $P$ and an arrow $u$ agreeing with the identity on $T$, with $ug$ agreeing with $h$ on $T$. Consequently

$$C=Y_1=Y_u=(gY)_u=Y_{ug}=Y_h=h[C]=C',$$

which is impossible.

Thus Transversal fails already at $\sigma=e$. Reflexivity gives failure of its necessary form and gives both unboxed positive principles from their necessary forms. The same interpretation therefore separates Transversal from all three stated pairs of premises.
