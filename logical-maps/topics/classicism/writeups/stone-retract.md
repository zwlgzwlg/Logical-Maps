# Stone retraction with an atomless intermediate algebra

Strong Atomicity at every relational type, necessary Boolean Completeness
and necessary Rigid Rigidity hold together. Necessary Atomicity fails even
at type $t$. Both power principles fail at the root.

## The retraction

Use ZFC externally. Let B be a nontrivial complete atomless Boolean algebra,
for instance the regular opens of Cantor space. Put Z = Ult(B) with its
Stone topology, and I the same underlying set considered discrete. Use
the [Boolean quotient argument of the universal Boolean retraction](universal-boolean-retraction.html).
The Stone embedding $i:B\to\mathcal P(I)$ has a left inverse Boolean
homomorphism $p:\mathcal P(I)\to B$. To see this start with the inverse on
$i[B]$. For a partial extension $u:D\to B$ and a new set X, send X to
$$
 b=\bigvee\{u(d): d\in D,\ d\subseteq X\}.
$$
This is below $u(d)$ whenever $X\subseteq d$, and disjoint from $u(d)$
whenever $d\cap X$ is empty. Thus
$(d_1\cap X)\cup(d_2\setminus X)$ can be sent to
$(u(d_1)\land b)\lor(u(d_2)\land\neg b)$.
The two bounds annihilate the images of the two pieces of any zero
expression in this form, so equal expressions have equal images.
Zorn's lemma finishes the extension.

Dually $p$ embeds Z as a closed subspace of
$W=\operatorname{Ult}(\mathcal P(I))$, and $i$ induces a retraction
$r:W\to Z$. Here Z denotes its embedded copy. Since Z has no isolated
points, no principal point of W lies in Z. The principal points are
isolated and dense in W. The construction uses Choice in the metatheory
for Boolean representation and extension, and below for well-orders.

## Three sites

Use one individual throughout. The site T has just its identity and
full extensional domains, finite at every type. Give S one exit to T
for each point of Z. Give R one arrow to S and one exit to T for each
point of W. The composites through S are exactly the corresponding
Z exits. Add identities.

At each relational type a row is a set of local argument tuples. At S
take an arbitrary current row and a continuous map Z to the discrete
finite set of T rows. At R take arbitrary current rows for R and S
and a continuous map W to the T rows. Projection to S uses restriction
to Z. Use the unique individual for individual names and top for relational names. Terms are evaluated on transported
parameters at each observation. At a T exit each finite parameter list
is locally constant in whole value, so the entire result is locally
constant, including an abstraction over all T arguments. This proves
closure. The projections commute with evaluation by the usual row
calculation. The classical clauses, substitution, beta and eta give H.
Distinct objects separate at some row and tuple, and H-equivalence gives
identical abstracted rows everywhere. This proves C.

The order at R is a product of the two current powersets and one copy
of $\mathcal P(I)$ for each possible T tuple. At S use one current
powerset and copies of B. Indeed the T tuple set is finite and each
membership test is independently clopen. Hence even all external
families have joins and meets at every site. A singleton tuple at the
R or S current row alone, or at one principal T exit alone, is a strong
atom at R. The last kind disappears at S because the principal exit is
outside Z. Density gives Strong Atomicity. At S the scalar supported
on the T component has the atomless interval B below it. This refutes
necessary Atomicity at t.

## Rigidity

A relation whose row at each observation is exactly the image of its
current field is rigid by composition. More generally at R, exactness
at the S current row and at the principal T exits suffices for weak
rigidity. Necessity of membership of each current tuple extends to W
by continuity and density, as does inclusion in each tester necessarily
accepting those tuples. Conversely weak rigidity forces these same
equalities. In addition to persistence, use testers full except for
omitting one extra tuple at that single independent address.

Any T relation lifts rigidly to S and R by taking one tuple with constant
T profile for each of its members and using the exact image prescription
at each observation. For R one may choose the S tuple first, then lift
each component with that same constant T profile. Empty fields and
the empty tuple are allowed.

Given a rigid S relation F with current field E, lift its T rows by
composition with r. For each tuple of E lift its components in exactly
this manner, using arbitrary R rows. At R include all those lifts as
current members. If E is empty then F is bottom by weak inextensibility.
Otherwise fix one member of E. For each principal point and each tuple
in the prescribed T row there, add a lift of this member altered to have
that tuple there. This is possible component by component since the point
is isolated and outside Z, and individuals are singletons. There is
nothing to change for an empty tuple. The root relation now has the
exact S current image and the exact image at all principal points, so
it is weakly rigid. Its S value is F and all T relations are rigid, so
it is rigid. Thus at each site the property of being rigid has exact
images at every observation, proving necessary Rigid Rigidity.

## Failure of the powers

At S choose distinct objects $g_i$ of type $tt$, for $i\in I$, with
constant bottom T value. For its current row let $g_i$ select those
S propositions whose clopen exit event contains the point i of the
original Stone space Z. The rows are distinct by Stone separation.
Use one R lift $x_i$ of each, changing the T value to top just at the
principal point i. Add one object $x_*$ with constant top T value.

Give F at R the current field consisting of these lifts and $x_*$, its
image as the S current field, and the two-element field of bottom and
top at every T point. F is rigid by the preceding criterion, since its
S value has exact images. Below this S value take G with current members
just the $g_i$ and T field just bottom everywhere. It is rigid by exact
images. No weakly rigid subrelation of F can project to G. Exactness
at the S current row would require all $x_i$, forcing top in the
T field at every principal point, hence everywhere by continuity.
Omitting just G at the S current observation in an otherwise full
tester therefore refutes weak inextensibility of both powers.

Deleting $x_*$ and its S projection from F while retaining both T
members gives a weakly rigid relation whose S value fails weak
inextensibility against G. Hence Tame Rigidity fails too.

## Additional signs

All arrows are surjective at every type, using r for lifting from S,
so Barcan holds necessarily. Choosing a fixed well-order per site
gives Modal Well-Ordering. Current-only truth gives Strong Actuality
and Vanishing Actuality everywhere. Current-only copies give necessary
Inextensible Comprehension. Every point has a terminal continuation
and all strict paths have length at most two, giving necessary McKinsey
and Grz. Separating two principal exits refutes .2 at R.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.
