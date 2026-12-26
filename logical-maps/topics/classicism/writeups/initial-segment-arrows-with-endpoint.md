# Initial segments and the marked point

A point beyond a finite list can protect every member of the list without
protecting all points at once. We use this twice, with two different ways
of seeing where an initial segment ends.

| What a move records | What this gives at both objects |
|---|---|
| Images on an initial domain | Boolean Completeness and Weakly Inextensible Comprehension at all relational types |
| A bijection and a cutoff | Atomicity at all relational types and Boolean Completeness at $t$ |

Both give necessary .3. At $W$ two hats imply ND-necessity, but 5-necessity
exceeds two hats and Inextensible Comprehension fails. The difference in
the range of Boolean Completeness is essential.

## Moves

Use two objects $W,V$ and rational positions. $W$ has no mark. A symmetry
is an order automorphism fixing the mark if present. Work in ZFC.

**Partial maps.** Add a greatest point $m$ at $V$. A move is a strictly
increasing partial map on an initial segment, possibly empty or full.
Compose partial maps as usual. A finite pin observes each of its images
or its deletion. A finite prescription is possible whenever the defined
inputs come first and their images increase strictly. End the domain at
the last defined input, or use the empty domain if none is defined.
Fill the intervals between matches and below the first by order
isomorphisms. These open intervals are countable dense orders without
endpoints, even when a last match uses $m$.

**Bijections with a cutoff.** Here $m=0$ at $V$. Write $a_W=+\infty$
and $a_V=0$. A move $f:A\to B$ carries an order automorphism $\phi_f$
of the rationals. A symmetry has cutoff $c_f=a_A$. Every other move
has a rational cutoff with
$$
c_f<a_A,\qquad \phi_f(c_f)<a_B .
$$
Compose the bijections and set
$c_{gf}=\min(c_f,\phi_f^{-1}(c_g))$, fixing infinity in the order maps.
These minima associate. If both factors are nonsymmetries the result
is one too, since its cutoff is at most the first cutoff and its final
image at most the image of the second. Symmetries preserve endpoints.

A finite pin observes all its images. Only positions $x<a_A$ also
observe their comparison with $c_f$, including equality. In particular
a pin at $m$ observes just its image. To calculate the observations
after another move, use the observations on the image pin. Indeed for
$x<a_A$ above the cutoff the sign is settled, and for $x\le c_f$
with $x<a_A$ we have $\phi_f(x)<a_B$.

## Tables and .3

Use a single individual. At each relational type a table $X$ has a row
$X(f)$ of tuples of target objects for each move out of the source,
a bit at arity zero. Require one finite pin determining rows at each
target and $X(\pi f)=\pi[X(f)]$ for target symmetries $\pi$. Transport
by $(fX)(g)=X(gf)$. The images of the pin, omitting undefined images,
suffice for this transport. Matching observations give equal whole
transports by considering all continuations.

Application uses the identity row, equality compares whole objects,
and quantifiers range over the local domains. Use the sole individual
and top for names. Every current extension invariant under the pointwise
stabilizer of a finite pin is available. On endomorphisms matching a
symmetry on the pin take its translate of that extension, elsewhere
take the empty row. Stabilizer invariance makes this well defined.

Abstraction evaluates the matrix at transported parameters and all local
arguments. The union of the parameter pins suffices, and relabelling
gives equivariance, also at quantifiers. Composition gives substitution
and the conversions. Theoremhood equivalence gives equal rows at every
move and tuple, validating Logical Equivalence. Thus we have C with
necessity testing all moves and order given by row inclusion.

For .3, compare two moves $f,g$ from one source. In the partial case
suppose $\operatorname{dom}(f)\subseteq\operatorname{dom}(g)$. On any
given pin, match $f$ by a continuation of $g$ using the finite
prescription above. In the cutoff case suppose $c_f\le c_g$. Then $f$
factors through $g$. For two nonsymmetries take the quotient bijection
$\phi_f\phi_g^{-1}$ with cutoff $\phi_g(c_f)$, which is strictly below
the intermediate endpoint and has image below the final endpoint.
For a symmetry $g$ use its inverse. These comparisons suffice for .3
at both objects, since a proposition settled at $g$ holds at $f$.

## A common return argument

At $W$ call a position $d$ live if the move is defined there in the
partial case, or if $d<c_f$ in the cutoff case. Write $p_d$ for this
true proposition. Liveness can only be lost.

Let $q$ be any truth at $W$ and choose $d$ strictly above its pin.
At any $h:W\to B$ keeping $d$ live, $q$ is ND-possible. Indeed, given
any local truth $r$ at $B$, we need $f:B\to W$ and $g:W\to B$ with
$q$ true at $fh$ and $r$ true at $gf$.

* For partial maps take the images of the pin of $q$ together with
  the pin of $r$. Map this finite list increasingly into $W$ by $f$
  and back by $g$.
* For cutoffs use identity bijections for $f,g$ with a common rational
  cutoff below $a_B$ but above $\phi_h(d)$ and all positions of the
  pin of $r$ strictly below $a_B$.

In each case $fh$ matches a symmetry on the pin of $q$, and $gf$
matches the identity on that of $r$. Thus if $q$ witnesses two-hat
necessity, $p_d$ witnesses ND-necessity of the same proposition.

Now take the empty-pin property $F$ of propositions accepting all at
$W$ and precisely those admitting a pin strictly below $m$ at $V$.
At $V$ one proposition outside this field tests whether the move goes
to $V$ and sends $m$ to $m$. No pin below $m$ suffices. In the partial
case delete just $m$. In the cutoff case keep the same negative cutoff
and move $0$ slightly while fixing the pin and the cutoff.

For each $z$ at $W$, liveness above its pin guarantees that all pin
images are below the mark on entering $V$. Thus $Fz$ is ND-necessary,
hence 5-necessary. The Barcan formula for 5-necessity in C gives
$\Box_5\forall z\,Fz$. Yet for any proposed witness $q$ we can enter
$V$ keeping $d$ live, by inclusion or by translating a cutoff above
$d$ to a negative position. There $q$ is ND-possible by the return
argument and $\forall z\,Fz$ is false.

The same moves rule out an inextensible coextension $Y$ of the
universal property of propositions at $W$. Take $d$ above a pin of
$Y$ and such an entrance $h$. At $V$ let $Z(v)$ consist of all
transports of propositions along moves to the same target matching
$v$ on the single pin $m$. This equivariant table necessarily accepts
every present proposition. Take the return $f$ above with the mark
included in the local pin. Then $Y(fh)$ is universal, but $Z(f)$
misses $p_x$ for $x>f(m)$. Indeed, every move matching $f$ there is
unchanged by postcomposition with the identity truncated at $f(m)$,
using that position as the cutoff in the bijective case. This leaves
all those transports fixed and makes $p_x$ false. Thus $hY\not\le Z$.

## Partial maps give joins

Let $E$ be the current extension of an admitted property of tables of
any relational type. Enlarge its pin $S$ to include $m$ at $V$. Put
$$
J(f)=\bigcup\{X(k):X\in E,\ k\text{ matches }f\text{ on }S\}
$$
using the same target throughout. This is an equivariant $S$-pinned
upper bound. For any upper bound $b$ pinned by $P$ and contributor
$X(k)$ with $X$ pinned by $L$, enlarge $P,L$ to include $S$.

Move $L$ by a source symmetry fixing $S$ so that the two prescriptions
on $P$ and the moved $L$ can be realized together. Merge the defined
positions in the order of their target images, identifying equal
images. Append the undefined lists merged over their common positions
in $S$. At $V$ the mark belongs to $S$, so it stays last and never
merges with an ordinary position. The resulting finite order can be
realized keeping $P$ fixed by density. The placement of $L$ extends to
a symmetry $\sigma$ fixing $S$. Take the joint arrow $a$ matching
$f$ on $P$ and $k\sigma^{-1}$ on $\sigma[L]$. Then $\sigma X\in E$
and
$$
X(k)=(\sigma X)(a)\subseteq b(a)=b(f).
$$
Thus $J$ is least. Complementation gives meets.

For Weakly Inextensible Comprehension use the same merging argument
on tuples. For a current field $E$ pinned by $S$ as above, let $Y(f)$
consist of $ta$ for $a\in E$ and $t$ matching $f$ on $S$ and defined
throughout some finite pin $L$ of $a$ containing $S$. This equivariant
table has current extension $E$, since at identity the relevant part
of $t$ extends to a symmetry fixing $S$. Suppose $Z$ necessarily
accepts each member of $E$. Merge $f$ on a pin of $Z$ enlarged by $S$
with $t$ on $L$ as before. The joint move $v$ and symmetry $\sigma$
give $ta=v(\sigma a)\in Z(v)=Z(f)$, as required.

## Cutoffs give atoms

Every occupied row can be witnessed at a nonsymmetry. Approximate
any symmetry on the given pin by lowering its cutoff just below the
endpoint, still above all pin positions strictly below it.

The orbit of a nonsymmetry under target symmetries is determined by
its target, $c_f$, and for target $V$ also $d_f=\phi_f^{-1}(0)>c_f$.
Indeed the quotient bijection of matching maps fixes the target
endpoint. Pin $c_f$ and, where applicable, $d_f$ to isolate the
orbit. For $z\in X(f)$ put just $\pi z$ at $\pi f$ and nothing off
this orbit. The symmetry $\pi$ is unique. Adding the inverse images
of the tuple pins under $\phi_f$ makes this a table. Equivariance
makes it an atom below $X$.

For a current family of propositions take a pin $S$ including the
source mark if present. Union their bits at nonsymmetries. Invariance
under source symmetries fixing $S$ means that only the order of
$c_f,d_f$ relative to $S$ matters at each target, by homogeneity
and $c_f<d_f$ when the second position occurs. These comparisons
are visible. Positions at or above the source mark exceed the
cutoff, and comparing images to $0$ detects their order relative to
$d_f$. At symmetries use any matching nonsymmetry on $S$. This is
an admitted least upper bound since inclusion can be tested on
nonsymmetries by approximating on the union of two pins.

The restriction to propositions matters. At $W$ take for each rational
$x$ a unary table accepting just $p_{\phi_f(x)}$ on moves back to
$W$ with cutoff $x$, empty elsewhere. Each uses pin $x$ and the
family is invariant. A least upper bound would have to agree exactly
on each such orbit, since one can put top everywhere else. But
identity bijections with two different cutoffs in one gap of a finite
pin would then have different rows. Hence Boolean Completeness fails
already for properties of propositions.

Partial-map argument by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi,
24 December 2026. Finite-pin formulation, cutoff construction and common
return argument by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 26 December 2026.
