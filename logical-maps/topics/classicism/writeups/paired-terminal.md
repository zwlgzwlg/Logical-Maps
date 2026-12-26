# Paired sites with a common terminal or final cluster

The first model is evaluated at stage 0 with a common terminal and countably many immediate predecessors of that terminal. The second omits those immediate predecessors and adds an invariant predecessor R to the stages as evaluation point. The third replaces the terminal by a countable final cluster, still evaluating at R. We first give the finite-defect construction used in all three proofs.

## Paired sites with finitely many defective blocks

Work in ZFC. Adapt [symmetric paired stages](symmetric-integer-paired-stages.html), using two coordinates and no words. In this section consider just the ordinary stages, before adding a terminal.

At the middle site, 5-necessity need not imply two-hat necessity, and two-hat necessity need not imply ND necessity. These failures coexist with necessary Intensional Choice, Boolean Completeness, Atomlessness, Barcan, Inextensible Comprehension, Tame Rigidity, Rigid Power and Weakly Rigid Power.

### Domains and transport

At each stage −1, 0, 1 take two auxiliary coordinates i=0,1. Put ℵ₁ ordinary doublets in each coordinate, plus one singleton in that coordinate if the stage is at least i. Evaluate at stage 0. The argument works with a fixed nonempty set of individuals and identity transport. We use a singleton throughout. In any set-sized signature let the sole individual and top relations interpret the constants.

An arrow acts coordinatewise, sending each block into a block. Outside finitely many source blocks it sends doublets bijectively onto pairwise distinct doublets. There is no surjectivity requirement. Every target block receiving more than one input block, or receiving any input block other than an intact doublet mapped bijectively, accounts for only finitely many preimage blocks, and only finitely many target blocks have these defects. Thus arrows compose. Use the full block automorphisms within each coordinate as symmetries, acting on sites and on values by transport.

Take the whole countably pinned equivariant tables on these arrows. At each relational type the row at f is a subset of the whole tuple domain at the target, a bit at t. For arrows with the same target the row depends only on f restricted to a countable source pin. Postcomposition by a target symmetry π sends the row to its image under π. Transport by f precomposes the table, reading the row at gf on a further move g. The image of a pin pins the result. Agreement on a pin gives equality of whole transports by comparison after every continuation. In particular a value pinned by S is fixed by symmetries fixing S.

Current term evaluation commutes with symmetries, which act bijectively on the domains. Compute at each arrow on all the transported parameters, and in an abstract use every local tuple at the target. Thus the union of the parameter pins suffices for abstraction even with quantifiers, and equivariance holds by relabelling the target tuples. Application takes the rowwise slice at the transported argument. These rules commute with transport by composition. They give substitution, both conversions, ordinary current logic and equality of whole entities. Every extension invariant under the stabilizer of a countable set S occurs. Use a row π[E] at source endomaps agreeing on S with the symmetry π, and empty rows elsewhere. This is well defined by the invariance. In particular singletons separate current values. Theoremhood equivalence gives identical abstracts by checking all arrows and all local tuples. This gives C, with box testing every arrow and inclusion testing every row.

### Choice, splitting and surjective extensions

For a necessarily inhabited table F enlarge a countable pin S to a countable T by adding infinitely many fresh doublets per coordinate. At f the field F(f) is invariant under target symmetries fixing f[S], by pinning and equivariance. Infinitely many intact doublets in f[T] remain outside the blocks touching f[S] in each coordinate. By target symmetry fixing f[S], a witness with countable support can be moved so that all its support outside the blocks meeting f[S] uses those reserves. A bijection between countable collections of doublets respecting coordinates extends since each complement is uncountable. All singleton blocks are fixed, and fixing one member of a doublet already fixes its partner. Thus the resulting witness is fixed by every symmetry fixing f[T]. Choose it at one representative of each orbit of restrictions f|T at each target, and transport the singleton to the whole orbit. This gives well-defined equivariant singleton rows pinned by T, below F, proving Intensional Choice.

Every true bit at a row can be split by varying just one fresh ordinary doublet off the pin, comparing its collapse to its survival. Both modifications are allowed, and survival is itself a pinned equivariant test. Thus Atomlessness holds.

Any restriction of an arrow to a countable union N of whole blocks including all source singletons extends to a split epimorphism j. Keep the given map on N. Each target block filled bijectively by just one ordinary block of N requires no further preimage. For each of the finitely many other blocks touched by N, and all remaining target singletons, reserve one fresh ordinary source block to map onto that target block. Use a bijection of blocks on the remaining complements, which have ℵ₁ doublets in each coordinate. A section uses the reserved preimages where provided and the ordinary inverses elsewhere. Both arrows have only finitely many defects. In particular when a property has a witness at f, choose j agreeing with f on its pin. Its witness at j lifts along the section. This proves Barcan at every type.

### Amalgamation and Boolean Completeness

Use the [join argument by amalgamation on pins](symmetric-integer-paired-stages.html)
with countable pins enlarged to whole blocks including all source singletons.
Let f and k have the same target and agree on S, with T,U enlarging S.

There is a source symmetry π fixing S pointwise for which f|T and kπ⁻¹ on π[U] amalgamate to a single arrow a. For each target block common to f[T] and k[U], except finitely many, both preimage blocks in these restrictions are unique and bijective doublets. Match those preimages from U to T by the unique identification making the maps equal. This respects the identity on S, because the restrictions agree there. Include all of the identity on S, and send remaining blocks of U outside T, then extend to π. The two required prescriptions agree wherever they overlap. They have only finitely many defective blocks, since the common images that could still cause collisions are confined to the excluded finite set. Complete the arrow using fresh ordinary target doublets.

### Factorization and inextensibility

For moves h followed by g, countable block pins N contained in C at the source and P at the intermediate object, suppose t agrees with gh on N. There are arrows u,v with u agreeing with h on N, v agreeing with g on P, and vu agreeing with t on C. Moreover u can send the blocks of C outside N bijectively onto distinct doublets off all blocks meeting h[N]. To see this, first prescribe v=g on the union B of the blocks meeting P or h[N]. For each extra doublet of C whose t-image block meets g[B], match it to the unique preimage doublet in B by first applying t and then the inverse of the specified restriction of g. Do this only when both mappings to the common block are unique and bijective on C and B respectively. Such a preimage cannot meet h[N], since then that target block would already be hit by t on N. All but finitely many common image blocks meet the stated matching requirements. Send unmatched extra doublets to fresh ordinary doublets off B and prescribe v on those to yield t. At most finitely many exceptional collisions or other defects remain. Complete both maps on unused doublets by fresh images, and any as yet unspecified singleton arbitrarily. In particular, when t embeds C as blocks, u does too. Here embedding means injectivity and distinct blocks sent into distinct blocks, with a singleton allowed to land in a doublet.

Given an actual extension E with pin N, at f use all images ta of members a of E by arrows t agreeing with f on N and embedding some countable block pin C of a containing N. The resulting table Y is pinned by N and equivariant. Its current extension is E, since each such embedding at identity extends on C to a source symmetry fixing N. For any h let Z necessarily accept every member of Y(h), with pin P at that stage. For ta in Y(gh) apply the factorization to obtain ua in Y(h) and v carrying ua to ta. Therefore ta belongs to Z(v)=Z(g). This proves weak inextensibility after every h, hence Inextensible Comprehension.

### Rigidity and powers

Following [symmetric paired stages](symmetric-integer-paired-stages.html), let $B_N(E)$ have row at f consisting of all ta with a in E and t agreeing with f on N, without any embedding condition. For a weakly rigid F with pin N and present extension E, weak persistence gives $B_N(E)$≤F, and weak inextensibility gives the converse. The calculation with u,v above applies unchanged after dropping the embedding requirement, so this table is weakly inextensible after every move. It is persistent by postcomposition. This proves Tame Rigidity. Conversely if E is closed under source endomaps fixing N, then $B_N(E)$ has actual extension E and the same proof makes it rigid.

Suppose F is rigid and Z necessarily accepts each current rigid subrelation of F. Enlarge N to pin both F and Z. At h let X be any rigid subrelation of hF and E′ its actual extension. Choose a split epimorphism j agreeing with h on N as above. Take a target pin D for X containing all blocks meeting h[N], all target singletons and all defective image blocks of j. Then C=j⁻¹[D] is a countable union of blocks containing N, and j is a block isomorphism between the complements.

For a field A closed under source endomaps fixing a pin P, the row of $B_P(A)$ at j is j[A]. Indeed any t agreeing with j on P factors as ju by taking u identity on P and the chosen section composed with t outside P. This remains an arrow, since the added collisions with the identity portion come only from collisions of t with t[P]=j[P], hence affect finitely many blocks. Apply this first to E and N. It follows that E′ is contained in j[E]. Put A equal to the members of E carried into E′ by j. It is closed under every source endomap u fixing C, since ju=vj with v fixing D and given by conjugation with the complement isomorphism on inputs off D, that is, v(jx)=j(ux) there. This is an allowed arrow by the same finite-defect calculation using u and j. It fixes a pin of X. Hence E and E′ are preserved in the required directions by persistence and pinning. Thus $B_C(A)$ is rigid, lies below F, and at j has extension j[A]=E′. Its j-image and X are rigid and coextensive, hence identical by mutual testing. Therefore Z accepts X at j and so at h. This proves weak inextensibility of the rigid power, whose persistence follows from persistence of rigidity and inclusion. Tame Rigidity yields Rigid Power, and coincidence with weak rigidity gives Weakly Rigid Power.

### The modal comparisons at 0

Let P hold exactly at arrows to stages below 1. Let Y be a property accepting all propositions there and at 1 accepting just those admitting a pin omitting its coordinate-1 singleton. This is a target-only equivariant table. At 1 the test of an endomap sending that singleton to itself has no pin omitting it, by changing that one input. Hence P is the universal closure of Y. For each proposition z at 0 close its pin N under partners. The guard of endomaps injective on N is true. Wherever it remains possible the current map is injective on N and therefore carries the pin off the coordinate-1 singleton if present. Thus Yz is ND necessary, hence 5-necessary. Barcan for 5 gives 5-necessity of P. Yet the inclusion from 0 to 1 falsifies P. For any true guard at 0 and true test at 1, return by sending the new singleton into a doublet outside the test pin and fixing the rest. The composite restores the guard exactly. Collapsing that doublet to the new singleton on a further move restores the test, since the resulting loop fixes its pin. This proves ND possibility of each true guard at the inclusion, refuting two-hat necessity of P.

Let D hold at stages with the coordinate-0 singleton. The true guard on endomorphisms of 0 fixing that singleton witnesses two-hat necessity. At an arrow to −1 its image is in a doublet. Requiring that doublet remain separated is a true test which cannot remain possible after a move restoring the guard. Thus D is two-hat necessary. However any true proposed ND guard can be restored after visiting −1 by sending the singleton into a doublet outside the guard pin and collapsing that doublet back to the singleton. This refutes ND necessity of D.

All positive assertions above hold at every stage, so their necessitations hold there too.

### Directedness

Any two arrows with a common source have common postcomposites. In each coordinate mark as bad the finitely many source blocks belonging to either arrow's defective image fibres, including the source singleton if present. Each good block has a bijective image under each arrow and neither image meets another block's image under the same arrow. For the common composite use target −1, collapse all bad blocks in each coordinate to one point, and map the good ones bijectively onto separate doublets leaving ℵ₁ unused. Define each postfactor by inversion on good images, the specified collapse on the finitely many bad image blocks and fresh injections elsewhere. Both postfactors are allowed. This proves necessary .2.

## The added terminal

Keep all three stages, their auxiliary blocks, admissible maps,
countable pins and target symmetries. Use one dummy individual at every
stage with the unique transport. Add a common terminal T with one
arrow from every stage, identifying every composite into T with the
unique arrow there. At T take the full extensional singleton-individual
hierarchy. At each ordinary stage take the previous pinned equivariant
tables on the new local domains, plus one independent T row. Every
ordinary projection retains this same row. At every type use the dummy
and top relations for names.

The terminal projection is unchanged by the auxiliary symmetries.
Consequently the pin and equivariance check of the ordinary stages still applies,
also to quantification over all local arguments. At T terms use exactly
the common projected parameters regardless of path. This gives C by the
source's term and equality calculations. All sites satisfy McKinsey
since every site sees T. They satisfy .2 by the same common continuation.

## Inherited positive signs

All the following hold at every stage and at T.

* The proof of Intensional Choice for the ordinary stages uses just a
  countable support of each selected witness and infinitely many spare
  doublets in each coordinate. These conditions persist. Choose the
  additional T singleton independently. For Barcan, split epimorphisms
  still give surjective transport along an arrow agreeing on a tester
  pin. The terminal projection itself is onto.
* For Boolean Completeness the amalgamation proof for all ordinary rows
  is unchanged. Use the union at T. An inextensible spelling of an
  extension is given by the embedding construction above with
  **empty** T row. The new row cannot violate any of its tests.
* For a weakly rigid relation of extension E the T row is precisely its
  direct image at T. Persistence gives inclusion, and a tester full on
  all other rows gives the reverse. Use this direct image for the added
  row of the ordinary construction $B_N(E)$. Every ordinary residual has
  current extension consisting of transported members of E, with each
  original contributing its image under the given arrow. The terminal
  image of that field is therefore exactly the prescribed T row. This
  proves Tame Rigidity by the same ordinary factorization and the extra
  terminal check.
* For a rigid subrelation at an ordinary successor the previous
  split-epimorphism lift still works. It uses the indicated preimage
  inside E, closed under endomorphisms fixing its pin. Give it its
  direct-image T row. Equality with the required residual follows by
  the equality of current fields and rigidity as before. A tester of
  the power at T needs one additional case. For any subset C of the
  terminal image of E take its preimage inside E. This is closed under
  the endomorphisms fixing N, since the terminal projection is unchanged
  by all such endomorphisms. Its $B_N$ table is therefore rigid and has
  exactly C as T row. This proves both powers.

## The same modal witnesses

At stage zero retain P and D of the ordinary stages, **both true at
T**. Give Y the full terminal extension. As before P is the universal
closure of Y. The true endomap guard asserting injectivity on the pin
of a given z yields ND-necessity of Yz. This is automatic at T, and
any continuation to an ordinary endomap is still an old kind of move.
Barcan for 5 yields 5-necessity of P. At the inclusion from 0 to 1
every true guard is ND-possible by the same ordinary return and collapse
witnesses, so P is not two-hat necessary. For D the guard fixing
the coordinate-0 singleton gives two-hat necessity, since failure of
D occurs only at the old stage −1. The moving singleton and collapsing
return still refute ND-necessity. These arguments allow the local
tests to have arbitrary new terminal entries. Only their pins and
their truth at an ordinary endomap are used.

## Varying the number of sites just before T

In the stage-zero setting put countably many incomparable points
between the ordinary stages and T. From every stage there is one
arrow to each new point, and all routes to T still coincide. At each
relational type add an arbitrary row for each new point and keep
one common T row. Ordinary arrows preserve them. Projection to a
new point gives its row and the T row. This full two-stage table
is arbitrary. Evaluation at T has identical parameters by either
route, so the term and equality arguments still apply.

Barcan uses these surjective projections. For Intensional Choice
choose the additional singletons independently, choosing only once
at T. Joins use unions on the new rows and inextensible copies use
empty rows there. The witnesses for the modal separations are full
at all new points and their pin guards empty there. All sites still
reach T, so .2 and McKinsey hold throughout.

For weak rigidity the new rows must be the direct images of the
present field $E$, by persistence and a test at just the specified
row. All ordinary residuals in the proof above have the same images
there, since every original member contributes and every contribution
comes from an original member. Use these images also for the lifts
from ordinary sites. At a new point a weakly rigid part has a current
subset and its exact image at T. Lift the subset by taking its preimage
inside $E$. This preimage is closed under endomorphisms fixing the
original pin since they preserve projection. Its rigid table from the
preceding proof therefore lifts both rows. The argument at T alone is unchanged.

Now apply the [singleton benchmark calculation](paired-stages-with-zero-arrows.html).
The finitely many uniform thresholds are invariant and their finite
field is an admitted induction predicate. A rigid subfamily is fixed
by its finite disjunction of identities, so its limit is again one of
the thresholds. Every infinite carrier at stage zero has a countably
infinite subfield. Its members have a common countable pin, hence all
subsets and all graphs on the subfield are admitted by the extension
argument. It exceeds the benchmark and is power closed, since each
strictly smaller subset is finite and its power set is finite. Thus
a small algebra is finite. For each atom select a different new point.
The proposition true just at the selected points, false even at T,
has interval exactly their power set. The isomorphism is an admitted
finite graph. This gives Mathematical Possibilism.

## Invariant predecessor R

Use the single terminal with no intermediate points in this setting.


Adjoin an initial site R with just the identity loop and a single arrow
to each of the other four sites. Thus any composite out of R is
determined by its destination. Keep the dummy individual. For each
relation at R take independently an arbitrary current row, a row at
each ordinary stage invariant under its whole symmetry group, and an
arbitrary row at T. The projections are admitted. At each ordinary
stage they are just empty-pin tables depending on the destination.
In particular all projections of R objects at an ordinary site are
fixed individually by its symmetries. Hence an abstract at R has
admissible target rows by equivariance of term evaluation on the full
local domains. At the identity its row is unrestricted. This gives C.

The relational Boolean algebras at R have arbitrary unions, since the
unions of invariant rows are invariant. Transversal Choice holds by
choosing in the metatheory on the full current domains. The current-only
true proposition witnesses Vanishing Actuality. At the ordinary sites
Actuality fails, since every candidate true proposition can be strictly
narrowed while keeping it true by requiring survival of one fresh
ordinary doublet outside the pin. Thus Necessary Actuality fails. The two
modal comparisons above still fail necessarily in the sense that R
refutes each of their necessitations, witnessed at 0.

For every current field E of tuples at R take exactly its image at each
destination. All rows are admitted as each member of each image is
fixed by the destination symmetries. The image equations persist by
composition, giving rigidity directly by testing. This proves Rigid
Comprehension and hence Inextensible Comprehension at R. Every weakly
rigid relation agrees with its exact-image spelling by mutual testing,
so is rigid. At any successor any weakly rigid subrelation of this
spelling has its current extension contained in the image of E. Lift
that extension by taking its full preimage inside E and the exact-image
spelling at R. Its projection is rigid there and equals the given
subrelation by mutual testing. Conversely every weakly rigid subrelation
at R is rigid and remains one. Thus both power properties have exact
image at every successor and are rigid. Together with the ordinary-site
calculations R satisfies necessary Weakly Rigid Power, necessary Tame
Rigidity, necessary Boolean Completeness, necessary Inextensible
Comprehension, necessary .2 and necessary McKinsey.

Intensional Choice fails at R. Use the property full at R and T, and
at every ordinary stage accepting all scalars moved by some symmetry
there. This is invariant and inhabited, for example by the test that
a specified ordinary doublet survives. A singleton row below it could
not be invariant at that stage.

## Invariant predecessor with a final cluster

Replace T by a countably infinite final cluster W. From every site
there is one arrow to each member of W. Use the full tables on the
cluster with identity transport there, one dummy individual, and one
independent common cluster value for each relation at every earlier
site. The same proof gives C and the same signs at R except that we
drop McKinsey. Indeed every terminal check above works head by head.
A weakly rigid table has at every head exactly the image of the source
field at that head, by testing with one prescribed row there and all
other rows full. All those images are the same since transports to
the cluster are identical. A rigid subrelation inside the cluster is
likewise constant across its heads, so the power lifting uses the
same preimage as above. P and D hold at all cluster heads and Y is full
there. The root counterexample to Intensional Choice is full there too.

At R the label construction establishes Second-Order Analytic Necessitism. Use the argument
of [symmetric paired stages](symmetric-integer-paired-stages.html). No real number structure is possible
on the single individual. At any relational type use as labels the
relations empty off W and full at exactly the heads of an arbitrary
subset of W. These are invariant and every site can still distinguish
them. Use disjoint labels for the standard numbers and for all their
subsets. Every external relation on the labels has an exact table,
with that relation at every site in the corresponding labels. All
projections of these tables are fixed by the ordinary symmetries,
and direct image at each arrow gives rigidity. Use them for the
number and set structure. For each arity the property listing precisely
all these tables on numbers and reals also has exact images, hence is
rigid and necessarily represents every relation on the structure.

OpenAI Codex, prompted by Daniel Kodsi, 24 December 2026.


For the invariant predecessor with one terminal there is a further
separation. Take the proposition true at the ordinary destinations
0 and 1 and at T, false at $-1$, with arbitrary root bit. Its ordinary
projections depend only on the destination, so this whole proposition
is available at R. At 0 its projection is exactly $D$ above. It is
true there, but every true guard can be recovered after visiting $-1$,
where $D$ is false. This refutes [[everything-entails-its-nd-necessity]]
at R. The root spelling matters since the quantifier precedes the box.
