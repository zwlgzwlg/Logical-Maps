# Fans with a limiting observation

At the intermediate site a property can have a member at the limit
which none of its present members produces. The root cannot detect
that extra member in isolation. This separates the two notions of
rigidity and obstructs both power laws. Two further variants put an
entrance in front of the same fan.

## 1. A free middle row and a prescribed limit

Use $h:W\to V$ and arrows $t_n:V\to T$ for $n=1,2,\ldots,\infty$.
Prepend $h$ for the corresponding arrows from $W$. Include all
composites with loops at $T$, distinct for each index and loop,
and the identities. For an ultrapower at infinity use a separate site
$T^*$ there with its own loops. Work in ZFC.

Use full tables at $T$ and $V$. At $V$ a relation has a free current
extension and one arbitrary whole exit value per index. At $W$ it has
a free current extension, a free row at $h$ on all arguments at $V$,
and a whole exit value per index. Only at $W$ is the value at infinity
determined by the numbered values. The map $h$ drops the current row.
Transport uses precomposition. Use a fixed individual and top for names.

* **Single.** Take singleton individuals and trivial loops. Fix a free
  ultrafilter $U$ on the positive integers. Every type at $T$ is finite.
  Use the value repeated on a $U$-large set as the value at infinity.
* **Integer.** Use singleton individuals and the group of integers at
  $T$ under addition. Require the sequence of whole exit values to be
  eventually constant, with that value at infinity.
* **Stone.** Use the same eventual constancy, trivial loops and constant
  individuals $\mathbb N$ with identity maps. Add to $W$ the independent
  family of classical sinks of §6.
* **Clock.** Use natural-number loops under addition at $T$, and constant
  natural individuals with the diagonal map to $T^*$. At infinity take
  the class of the numbered exit values in the many-sorted ultrapower
  by $U$. Its loops and tables are internal. See
  [[ultrapower-clock-fan|the clock]] for its countable join test.

In the first three settings the whole exit values of a finite list of
parameters agree simultaneously with those at infinity on a large set
of indices, cofinite in the last two. Thus each term does too, including
its extension on all bound arguments. For the clock, Łoś's theorem gives
the required class for each term, with the full internal range of its
quantifiers. This checks the limit restriction on abstraction and
application. The other rows are unrestricted within the fan. Evaluation
with transported parameters commutes with precomposition, giving
substitution and the conversions. Singleton tests separate local values.
Equality of extensions at every observation on all local tuples gives
equality of tables, so H-equivalent bodies give identical abstractions
as required by C. The extra Stone coordinate is checked in §6.

At $W$ one can ignore the limit in testing order, by monotonicity
of its calculation. A nonzero fan coordinate therefore contains a
singleton tuple at one independent row, with every other independent
row empty. Its limit is empty. It remains a singleton or vanishes
under transport since distinct continuations have distinct composites,
by cancellation of loop labels. The same applies at $V$ and the exits,
using internal singletons and transfer at the ultrapower. This proves
necessary Strong Atomicity in the single, integer and clock cases.
No atom claim is made here for the extra Stone coordinate.

At $V$ the scalar true exactly on the extra exit, including all its
loops, is outside the image of $h$. A root tester full except for
omitting it at $h$ witnesses failure of BF at $t$.

## 2. One obstruction to both powers

Use any of the four settings of §1. Let $e_n$ be true exactly on the
exit of positive index $n$, including all its loops, and let
$E=\{e_n:n\ge1\}$. Take the property $A$ with current extension $E$
and its direct images at $h$ and all numbered exits. At each numbered
exit this gives $\{\bot,\top\}$, also after each loop. The limit has
the same two-element extension, including in the ultrapower by
transfer. In the Stone setting take $e_n$ false and give $A$ extension
$\{\bot\}$ at the additional sinks.

This property is weakly rigid. Every member persists. Every tester
necessary on its current members contains the indicated images, and
hence the prescribed limit by the order calculation. Yet at $V$ the
members of $hA$ give only $\bot$ at infinity. A tester omitting $\top$
there, full elsewhere, refutes weak inextensibility of $hA$. So Tame
Rigidity fails.

Adjoin $\top$ to $E$ and take the exact images everywhere. This defines
a rigid bound $F$. The limit is now exact, and any additional Stone
extensions are uniformly $\{\bot,\top\}$. In general an admitted
table of exact images along all arrows is rigid. Composition gives the
same description from each image, so persistence and the necessary
tester condition hold throughout.

At $V$ take the exact images of $h[E]$ alone. This is a rigid subrelation
of $hF$ with only $\bot$ at infinity. In the clock case this singleton
table is internal. A weakly rigid lift below $F$ must have at $h$
exactly the image of its current extension. Persistence forces inclusion
and an extra member could be omitted at that row alone by a root tester.
Since $h$ is injective on $E\cup\{\top\}$, the current extension must
be $E$. But persistence forces both bits at each numbered exit and hence
at infinity. Thus there is no such lift. A tester omitting just this
subrelation at $h$ refutes weak inextensibility of both powers of $F$.

## 3. The paired fan and the finite exits

In the paired setting begin with the single fan. Insert another site Z with two distinct arrows α and β to T. Keep the terminal arrows t_n from V for positive integers n and for ∞. From V to Z include v_nm for every pair n≠m of positive integers and one further arrow v_∞. Following v_nm by α or β respectively gives t_n or t_m. Both continuations of v_∞ give t_∞. As before prepend h to all arrows from V, with no additional identifications. This is associative. Use full tables at all sites except W. Every type at Z is finite.

Keep the terminal limit constraint at W. Add the analogous constraint at h followed by v_∞ using an ultrafilter D on off-diagonal pairs whose two marginals are U. Take the iterated product of U with itself, which gives the off-diagonal set measure one. Only two rows are prescribed. The whole Z values at v_∞ after h are the D-limits of those at v_nm after h. This includes the current Z extension by the new constraint, and both later T extensions by the marginal equalities. Thus finite parameter lists agree as whole Z objects on a common D-large set. The term calculation follows as before.

At W the atoms are still singletons at independent rows. A terminal singleton at n remains a singleton at V. At most one continuation from any given Z entrance reaches t_n since n≠m and t_∞ is distinct. Other singleton rows plainly retain this property. These atoms are therefore strong. The scalar Barcan counterexample still works because the row at h is free. At V the scalar singleton of t_∞ is an atom. At v_∞ it becomes the pair of terminal arrows. This refutes the strong-atom condition even though this atom remains an atom wherever it is true.

In both the single and paired fans the product of powersets for
the independent rows gives Boolean Completeness by recomputing
limits after joins. Repeat a well-order for each site's domain
at every arrow to it for Modal Well-Ordering. Each site's
identity-only truth vanishes on nonidentity arrows, giving Vanishing
Actuality and ND necessity of truths. Current-only copies give
Inextensible Comprehension. Strict arrows increase the site in a
finite order, so for Grz choose a last true occurrence and for
McKinsey continue to $T$. These arguments hold necessarily.

Infinitely many scalar singletons and full current extensions give the Axiom of Infinity at t. Potential Infinity at e fails since no pair of individuals is ever realized. Opposite terminal verdicts on distinct integer arrows refute .2.

At W every current extension has a unique weakly rigid copy. Take all direct images at the independent rows and recompute limits. Necessity for each member holds also at the limit rows by the same whole-tuple calculation. Any tester necessarily accepting all current members contains this relation by the product order. Conversely weak persistence forces inclusion of the direct images, so weak inextensibility forces equality with this copy. Below W use ordinary direct images. Thus Weak Rigid Comprehension is necessary.

## 4. The integer terminal and real structures

At every relational type the integer terminal has at least continuum
many objects. For each binary sequence on the integers put a full or
empty row at each loop according to its bit. Label the standard naturals
and reals by distinct such objects. Lift each label to $W$ by giving it
that same whole object at every exit and empty current and middle rows.
Distinct labels remain distinct at $V$ by their exit values and at every
final arrow because integer translations are bijections.

Give the number and real predicates, successor and membership their
exact image tables, using the zero label for zero. Each table is
admitted because its whole terminal value is independent of the index,
and rigid by §2. Each transported structure is isomorphic to the
original one and all current extensions are available. Likewise give
every subset of each finite power of the labelled domain its exact
image table. Take the property of these relations with its own exact
images. Both the individual relations and their property have constant
whole terminal projections across the indices. At any point, pulling
a relation back along the label bijection gives a represented relation
agreeing with it on the labelled domain. These are the represented
powers at every arity. At type $e$ the antecedent fails by singleton
individuals. This proves Second-Order Analytic Necessitism.

## 5. Two entrances restricting the final values

Let $K$ be the single fan of §1 read at $W$. Prefix a new root $R$
with singleton individuals and free current extensions, using one or
more independent coordinates in structures specified below. In each
coordinate require certain projections of the value to be equal to
one another and to belong to a fixed substructure closed under term
operations. Here **term operations** include evaluation of abstractions
with their full local quantifiers. This restriction survives every
term. At each projection evaluate the same term on the same parameters,
obtaining the same output in that substructure. Evaluation at $R$
uses the ordinary current clause and these component evaluations.
Taking sections and substitution commute with projection. A box checks
truth here and necessity in each component. This gives the C checks
of §1, with order given by current inclusion and the component orders.

### Homogeneous terminal values

Use countably many independent copies of $K$. Within each require
all terminal projections of a root object, including the one at
infinity, to be identical. Use the entire common $T$ domain as the
substructure. For any prescribed current extension take its direct
images at all arrows. The projected tuples agree at all terminals within
a copy, so the images satisfy both the limit and the equality conditions.
This gives Rigid Comprehension by §2. At $W$ itself all original
objects are still available. Hence §2 there refutes necessary Tame
Rigidity and both necessary power laws at $R$.

### An internal middle

Put one ordinary step $A\to K$ in front of $K$, with unrestricted
current extensions at $A$ and an arbitrary whole $K$ value for each
relation. Write $S\to J$ for the many-sorted ultrapower of this pair
and projection by a free ultrafilter, and $g$ for the resulting
projection. Include typed application, truth, term operations and
transport. Thus each $S$ relation has an internal current extension
and independently any $J$ value. Łoś's theorem transfers all evaluation
clauses including quantification over all internal objects. We use
the diagonal embedding $\delta:K\to J$ as in the
[[three-object-diagonal-ultrapower|three-object chain]], with the
difference that the middle extensions here are internal.

Use just one coordinate at $R$, a value in $S$ required to have
its $g$ projection in $\delta K$. This substructure is elementary.
Write $f:R\to S$ for the projection. At $A$ a strong atom can be
chosen in a nonzero coordinate, either a singleton or a strong atom
at $K$, with zero elsewhere. Thus necessary Strong Atomicity at $A$
transfers to $S$. At $R$ one can similarly use a current singleton,
an internal middle singleton or a diagonal strong atom in a nonzero
final value. The last exists and remains strong by elementarity, and
each choice still decides every relation after transport. This proves
necessary Strong Atomicity. The three failures at $K$ in §2 transfer
to $J$, refuting all three boxed conclusions at $R$.

The restriction to internal middle extensions makes the two power
laws hold at $R$ itself. For a weakly rigid relation $F$ there, let
$X$ be its current extension and $Y$ the current extension of $fF$.
Then $Y=f[X]$. Persistence gives inclusion, and a tester full except
for omitting a single missed tuple in the middle gives the reverse
inclusion by weak inextensibility. Thus $L=g[Y]$ is an internal set
consisting entirely of diagonal tuples.

**Such a set is externally finite.** Otherwise choose distinct
$\delta b_1,\delta b_2,\ldots$ in it. In factor $i$ choose $b_j$ for
the largest $j\le i$ present in the factor set, using a default if
necessary. The chosen index tends to infinity modulo the ultrafilter
because each fixed $b_j$ belongs on a large set. This gives a
nondiagonal member, a contradiction.

Write $H_L$ for the finite union of the haecceities of the tuples
of $L$. Then $gfF=H_L$ as whole objects. Persistence gives the lower
bound. A root tester full in the first two extensions and with final
value $H_L$ is allowed since this value is diagonal, so weak
inextensibility gives the upper bound. It also follows that $fF$
is rigid. Its members project exactly to $L$, so any tester necessary
on them contains $H_L$ at the final site and $H_L$ itself is rigid.
Hence $F$ is rigid as well.

Every weakly rigid subrelation of $fF$ at $S$ with current part
$Y'\subseteq Y$ has final value $H_{g[Y']}$ by the same tester
argument. It is rigid, and lifts to a rigid subrelation at $R$ with
current part $X\cap f^{-1}[Y']$ and the given $S$ value. Its final
value is diagonal since $g[Y']\subseteq L$. At $J$ the weakly rigid
subrelations of $H_L$ are exactly the $H_{L'}$ for $L'\subseteq L$,
by persistence and weak inextensibility. They lift to $S$ using the
internal set $Y\cap g^{-1}[L']$ and final value $H_{L'}$.

Consequently both power predicates have exact images at these two
steps. At $J$ both powers are rigid by the
[[internally-finite-rigid-power|finite bound lemma]]. At a step with
exact image and rigid next value, persistence holds and any tester
necessary on the current members covers the image and hence, by
the next value's weak inextensibility, the entire next value. Thus
the property is rigid at the preceding step. Applying this twice
proves both power laws at $R$.

## 6. Mathematical Possibilism in two settings

Use the homogeneous entrance of §5 or the Stone setting of §1.
Both have all current extensions and hence all current comparison
graphs. We bound the inexact ordinal benchmark $H$ of
[[forcing-possibilism|Mathematical Possibilism]] at the type
$\rho=(e\to e\to t)\to(e\to t)\to t$.

At the homogeneous entrance all individual domains are singletons.
Take the finite set of objects given by one Boolean function of
the two extension bits of the order and field arguments, using
that same function everywhere. This set contains zero and is closed
under successor, since the order and the restriction to an initial
segment use only those bits. A rigid family of such objects is the
finite union of its current members' haecceities by persistence and
weak inextensibility. Its limit tests well-orderhood and intersects those same
finitely many tables, so again has the prescribed form. Thus $H$ is finite. Take $\mu=\aleph_0$.
There are infinitely many scalar atoms, one at the current row of
each copy of $K$ with empty later extensions. Any finite Boolean
algebra occurs as the interval below a finite join of these atoms.

For the Stone setting use the
[Stone construction for infinitely many individuals](stone-terminals-infinite-individuals.html).
Fix the full classical hierarchy $F$ over $\mathbb N$. For a strong
limit $\mu$ chosen below, take the Boolean product of representatives
of all nontrivial complete Boolean algebras of size below $\mu$, with
Stone space $X$. At each point of $X$ put a sink with the same $F$
and identity individual entrance from $W$. Add to each $W$ relation
of type $\tau$ an independent continuous map $X\to F_\tau$ with
discrete codomain. Local constancy of finitely many parameters ensures
local constancy of each term, including its values on all arguments
of an abstraction. There are no arrows from $V$ to these sinks.

Take the current property of $\rho$ objects whose current application
depends only on the order and field extensions and whose Stone value
is constant. Put no restriction on the $V$ value. Zero and successor
preserve both conditions by the extensional order and initial segment
calculation. For a rigid family of such objects let $S$ be the set of
their constant Stone values. The tester full on the fan and constantly
$S$ on the sinks is admitted by fullness of $F$. Weak inextensibility
and persistence force the family's extension at every sink to be
exactly $S$. Its limit therefore has a constant Stone value and its
current application again depends only on the extensions. Thus by
induction, writing $V_\rho$ for the domain at $V$,
$$
 |H|\le 2^{|\mathcal P(\mathbb N^2)\times\mathcal P(\mathbb N)|}
              |V_\rho|\,|F_\rho|.
$$
Choose $\mu$ above this bound, which is independent of $X$ since
the entire $V$ value determines all the fan exits. A nontrivial
complete algebra of size below $\mu$ is represented by the interval
supported just at its factor's unit clopen in $X$. The trivial algebra
uses bottom. At every site the full current extensions give exactly
the standard Frege numerals by induction and the current predicate
of the standard numeral orbit. Thus individual Infinity holds
necessarily.

In both settings every carrier of size at least $\mu$ has a
power-closed subcollection of size $\mu>|H|$. Every strictly smaller
subset has fewer than $\mu$ subsets, by the strong limit inequality.
Code them by distinct points of the subcollection, using one code for
all names of a given extension. Current fullness admits this graph.
Thus all small algebras are covered by the intervals above, with
their current isomorphisms.

The single and paired fans and the clock are by OpenAI Codex,
prompted by Daniel Kodsi, 24 December 2026. The integer and Stone
settings and the two entrances are by OpenAI Codex (New R-to-T),
prompted by Daniel Kodsi, 25 December 2026. Common proof by OpenAI
Codex, prompted by Daniel Kodsi, 25 December 2026.

## 7. Finite support instead of a prescribed limit

Keep the single frame in §1 and the full domains downstream, as in the [[countable-terminal-fan-new-individual|full terminal fan]] with the individual domains now singletons. Using one terminal with separate arrows or isomorphic copies with one arrow each gives identical tables, since all the terminal hierarchies and the interpretations of names there are identical.

Allow all permutations of the countable set of indices, treating $\infty$ as just one further index. At V they permute terminal rows and recursively relabel arguments of the current row. At W a relation is a current row and a whole V object. Require this pair to be fixed by all permutations fixing some finite set of indices pointwise, acting also on current arguments. Apply this restriction only at W. As in [independent pairs](independent-pair-terminals.html), all term computations commute with the permutations by induction. They permute the arrows and the whole domains used at binders. Thus the union of the parameter supports works even for the entire extension of an abstract. Singletons at W use their tuple's support and empty later rows. This verifies the additional admission requirement in the preceding table semantics.

Here the [exact-image argument](nested-terminal-supports-on-a-four-site-chain.html) works at every site. At W a support of a current field supports its system of direct images by commutation with relabelling. At later sites every table is available. Hence Rigid Comprehension holds necessarily. Every individual scalar occurrence is admitted, since even a terminal index can be fixed by a finite support. All such singletons stay singletons or become empty, giving necessary Strong Atomicity at $t$. Joins of admitted families are rowwise unions, since a support of the family supports these unions simultaneously.

Let $C$ be the class of V scalars with infinitely many true and infinitely many false terminal bits. It is invariant but has no finitely supported member. The property supported only at the V row with extension $C$ has no atom below it. For any nonempty subfield, transpose a true and a false index of one member outside the support of the subfield. Testing the bit at the first index divides that subfield. This disproves the Atomicity schema at the type of properties of propositions. Filling the remaining rows instead gives a necessarily inhabited property with no necessarily singleton refinement, refuting Intensional Choice. For Relational Choice use the current request to select a member of each nonempty property of propositions, arbitrary on the empty ones. The current-only property of the two W scalars concentrated respectively at two distinct terminal indices is fixed by their transposition. Taking both indices outside the proposed graph's finite support defeats selection.

Rigid Power also fails. Let $E$ be all those single-index W scalars, and $F$ their exact-image table. At V take the exact property of the images with even finite index. It is a rigid part of the image of $F$, but its current field has no finite support. Test the power of $F$ by a property full except at V, where it accepts just finitely supported whole objects. The test is admitted by invariance. Every original member necessarily passes, but the rigid part just constructed fails there. Thus the power is not weakly inextensible.


Use the same Barcan test as in §1, omitting $C$ instead of the scalar concentrated at infinity. This is invariant. All images are accepted since finite support forces the set of true terminal bits to be finite or cofinite. Opposite permanent verdicts at distinct exits refute .2. Finite height gives Grz everywhere by taking a last true occurrence. At every site the property of having all proper future rows empty is admitted by invariance and picks one spelling of each current field. This gives necessary Transversal. At W the invariant field of standard Frege numerals is admitted. None counts all the infinitely many exit propositions, by finite adjunction, giving the Axiom of Infinity at $t$.

Finite-support construction by OpenAI Codex (New R-to-T), prompted by Daniel Kodsi, 25 December 2026. Additional tests by OpenAI Codex, prompted by Daniel Kodsi, 25 December 2026.

## 8. Only the limit route passes through the middle

Keep $h:W\to V$. Start the numbered entrances at W and let only the limit entrance go through V. A relation has a free current extension at each of W and V and whole numbered terminal values. Its transport to V retains the V extension and the prescribed limit value. Relations formed at V can choose their terminal coordinate independently, subject to any translation invariance of that entrance. Use top and zero for names, taking the unique individual where appropriate.

* **Finite middle.** Use one individual everywhere and the integer terminal of §1. Every translation fixes the entrance from V by postcomposition. Thus at V the terminal coordinate is an arbitrary translation-fixed value. At W require eventual equality of whole numbered values to this coordinate, leaving every finite set of numbered values free. The numbered entrances have all their distinct translates.
* **Quotient.** Use [classical terminals with an ultrapower at infinity](an-ultrapower-limit-behind-an-intermediate-site.html). There are no terminal shifts. At W take sequences of natural individuals and at V their classes in the ultrapower. Use the individual projections at the numbered entrances, the quotient map to V, and the identity from V to the limit.

For the finite middle the entire terminal assignments to finitely many parameters are eventually identical to the limit assignment. Hence the whole terminal evaluation stabilizes as well, even for abstractions tested on fresh tuples. The limit parameters are fixed by translations so the evaluation there is fixed. For the quotient the corresponding identity of terminal evaluations follows by Łoś, including quantification over internal arguments. As in §1 this verifies the only restriction on the independent term rows. Transport uses composition, and the rows at all arrows on all their target tuples separate the records.

In either case any nonzero record has an occupied independent row at W, at V or at a numbered entrance with some translation. Otherwise the limit would be empty. Retain one tuple there alone. A single numbered change leaves the limit empty. The result stays a singleton or vanishes along all arrows by cancellation of translations on the free entrances. This proves Strong Atomicity at W. Its infinitely many numbered indicators give infinitely many propositions with unrestricted current tests. In the finite-middle setting the terminal itself has infinitely many propositions by the integer shifts. At all three sites each Frege number is an ordinary iterate of zero, since the field of those iterates is an admitted inductive extension. Each counts an extension at the terminal by finite deletion. At V there are only two independent bits, hence four propositions counted by four. So Potential Infinity at $t$ holds necessarily, but the Axiom of Infinity there does not. The V atom with only its terminal bit set becomes true top at the terminal and splits, so even propositional self-atomhood of atoms fails at V.

For the quotient and the additive clock of §1 the order at W is a product of powersets of the independent rows. Terminal inclusion in the ultrapower follows from numbered inclusion. In the clock setting every numbered terminal is itself a full product of rows over the natural shifts. Intersections of independent rows therefore prove Boolean Completeness at W in both cases. All ordinary sites in these two settings have infinitely many individuals and full current tests. The terminal Axiom of Infinity at $e$ transfers to the ultrapower. For the different Barcan and rigidity tests see the [quotient proof](an-ultrapower-limit-behind-an-intermediate-site.html) and [the clock](ultrapower-clock-fan.html).

The finite middle is due to OpenAI Codex (New R-to-T), the quotient to GPT-6.3 Astra (OpenAI), both prompted by Daniel Kodsi, 25 December 2026.
