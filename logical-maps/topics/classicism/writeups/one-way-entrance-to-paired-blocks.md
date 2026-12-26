# Injections between paired blocks

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026.

Evaluate first at the injection site $D$ and then at a one-way entrance $O$
to the same site. At $D$ a 5-necessity fails to be two-hat necessary.
At $O$ this failure is possible even though every original proposition
entails its ND-necessity. Both points have necessary McKinsey and
Second-Order Analytic Necessitism.

The distinction exploited below is between reversing a finite restriction and reversing it by arrows which themselves satisfy the requirements of an S5 operator. A block with one extra unpaired point separates these requirements.

## The injection site

Take a countable collection of blocks, one plain block $A$ and infinitely many marked blocks. Each contains countably infinitely many disjoint doublets, and each marked block additionally contains one singleton. Regard blocks and points as separate sorts of coordinates, with the block of a point specified.

Let $M$ consist of injections on both sorts respecting incidence and **reflecting** doublethood: if two distinct image points form a doublet, their originals form a doublet. A doublet may be separated. Composition is written in traversal order, $ab$ meaning first $a$, then $b$. At the site $D$ take endomorphisms $M$ together with a two-sided zero.

Use the group $G$ of structural permutations of the blocks and points (preserving doublets and singletons). It acts on $M$ by conjugation. Stabilizers of finite coordinate sets have finitely many orbits on tuples of any given finite length: the data are the equality, block, doublet and singleton patterns, including their incidences with the fixed coordinates and the plain block. This also follows by extending compatible finite patterns to permutations, completing any partially specified doublets first.

## The entrance and the domains

Add a site $O$ with just its identity endomorphism, one arrow $z:O\to D$,
and no arrow back. Every continuation of $z$ is $z$. The group fixes
$z$ and the zero at $D$. For evaluation at $D$ take the
[[coalesced-sum|truncation]] to that site.

Here are the full domain specifications, in particular the restrictions on higher-order tests. Take $e$ singleton everywhere. Recursively, an object of type $\bar\sigma t$ at $i$ is a table $F$ giving, for every arrow $a:i\to j$, a subset $F_a$ of the product of the argument domains at $j$. For the empty tuple these are truth bits. Impose two conditions:

* On the $M$ coordinates, if present, the table depends only on the restriction of the injection to some finite set of block and point coordinates.
* The table has finite support under the diagonal $G$-action, which transports both the arrow index and the argument tuple. That is, the pointwise stabilizer of some finite coordinate set fixes the table.

There are no other restrictions. Restriction along $a$ is $(F\cdot a)_b=F_{ab}$. For the first condition, after an injection $a$ use the image under $a$ of the old finite determining set. For the second, fix the old supports, the determining set and its image. Conjugating $a$ then leaves its restriction to the determining set unchanged, even after any common continuation. Restriction along a zero gives a table constant for each target site, with the old permutation support. Thus restrictions exist and compose literally.

Apply [the external support argument](free-choice-orbit.html#closure-and-interpretation-of-c).
Conjugation preserves incidence and reflection and carries a determining
set to its translate. Agreement there persists after any common
continuation, so gives equality of whole transports. This verifies
the additional dependence condition for all abstracts, separately from
the finite support condition. Interpret constants by coherent families, for example the empty relations and the unique individual.

## The modal separation at $D$

Finite pin tests, requiring a nonzero injection to fix a given finite set of coordinates, are admitted propositions. So are the tests below involving a specified block, point or doublet. Set

$$p(a)\quad\Longleftrightarrow\quad a\in M\text{ and }a(A)=A.$$

We show $\Box_5p$. Use the following elementary S5 consequences for any S5 operator $X$: preservation of necessary implication, necessity of theorems at each restriction, and $u\to X\neg X\neg u$. In particular if $u$ holds now, $X$ requires the proposition $\neg X\neg u$. These laws apply also to the restricted operator at every arrow.

First, for each doublet, $X$ requires its preservation by a nonzero arrow. Indeed pin its two points. After separation no continuation can restore both, by reflection of doublethood; nor can a zero restore them. Thus at such arrows the pin is $X$-impossible. Apply the preceding S5 observation and monotonicity.

Next, $X$ requires each specified singleton to go to a singleton. Pin that point. If sent to a member of a doublet, any continuation restoring it must separate the latter doublet. By the first result at that restriction the pin is $X$-impossible. Zeros again cannot restore it. Apply the same observation.

Finally pin $A$. If it goes to a marked block, restoring it requires sending that block's singleton into the plain block, contrary to the second result at that restriction. Consequently $X$ requires $p$. This argument uses individual pins, not an infinitary conjunction inside $X$.

In contrast $\hat{\hat\Box}p$ fails. Let $q$ be any current truth and choose a finite determining set $S$ for it on $M$, including the blocks of its points and $A$. Choose a marked block $B$ outside this set. Take $a$ interchanging $A,B$ on blocks, identical elsewhere, mapping the doublets of $A$ into doublets of $B$. The reverse block injection on points can use a spare doublet for the singleton, with the remaining doublets injected into other doublets. Then $p(a)$ is false.

We claim $\Diamond_{\ne}q$ at $a$. For any truth $r$ there, let $T$ be a finite determining set for $r$ on $M$. We can choose $b$ interchanging $B,A$ such that $ab$ fixes $S$, and $b$ preserves every doublet, using one spare doublet of $A$ for the singleton of $B$. Indeed the finitely prescribed reversals from $a(S)$ extend by mapping whole doublets, leaving infinitely many spare doublets. On other blocks use the identity. There is $c\in M$ with $bc$ fixing $T$: reverse the finitely prescribed whole or partial doublets, and, if prescribed, return the image of the singleton to that singleton. In this last case its companion can be sent to a fresh doublet, separated from it. Complete all remaining injections using unused doublets. Thus $r(bc)$ and $q(ab)$ hold. This defeats every proposed witness $r$ to $\Box_{\ne}\neg q$ at $a$, proving the claim. No true $q$ therefore witnesses the double hat.

## Entrance and settling properties

Every proposition at $D$ settles along its zero: all further continuations give the same bit. At $O$ it settles along $z$. Hence McKinsey holds at both sites: necessary possibility forces the settled bit to be true. At $O$ a truth either remains true on exit or can never be regained after being lost. The identity arrow consequently witnesses irrecoverability.

Every proposition at $O$ entails its ND-necessity. At the identity use the test pinning that identity. At a zero image the incoming proposition is constant for each target site. If true at the current target, use the test of being a nonzero endomorphism there. Every prefix of a path satisfying this test is a nonzero endomorphism at the same site, where the incoming proposition is true. This proves the entailment at every arrow, not just the current truth condition. Since $D$ is accessible, necessary 5-to-two-hat fails at $O$.

## Analysis at both sites

Call a table family constant by target if its coordinate at an arrow depends only on the target, with the same specified extension there regardless of source. Such families with finitely supported extensions are admitted and coherent. In particular every permutation-invariant local subset can be used as an extension, taking empty extensions at other targets if desired.

At $D$, every type with only individual arguments and truth output, including $t$, has countably many objects. For fixed finite determining and permutation supports, the possible restrictions of injections to the determining set have only finitely many orbits under the stabilizer after also fixing the determining set. There are consequently only finitely many invariant truth assignments there, and a separate zero bit. Take the countable union over supports. At $O$ these types are finite. The individual type itself is singleton.

None of these small types can carry a real number structure. Indeed for any proposed structure fix finite permutation supports for its data. Its standard successor iterates of zero form an admitted subset: they are fixed individually by the stabilizer, and the subset can be used as a constant-by-target extension. Induction therefore makes these all the numbers. Every external subset of them is now likewise admitted, so the representation of sets of numbers requires uncountably many reals, impossible in a countable domain. This argument does not presuppose full semantics for arbitrary subsets of the ambient type.

Every other type admits continuum many coherent, pairwise necessarily distinct objects fixed by $G$. To see this, the small truth-output types at $D$ already have infinitely many $G$-orbits: pinning $n$ distinct marked blocks gives different orbits for different $n$, as witnessed by permutations moving one unpinned block. Inductively, if an argument type has infinitely many orbits at $D$, take arbitrary unions of a countably infinite selection of these orbits in that argument, ignoring the others. Use these invariant extensions at $D$ and empty extensions at $O$ in constant-by-target families. They remain distinct at both sites, since $D$ is reachable from both. This proves the assertion by type induction and supplies infinitely many orbits for its next application.

Index such a continuum by the subsets of $\mathbb N$. At each site every
relation on these labels is invariant under $G$ and so gives a constant-by-target
table. The property collecting all these tables of a fixed arity is invariant
too. Transport carries each label and each table to its counterpart at the
target. Thus both the relations and their powers have exactly the images
required by the [carried structures lemma](analytic-necessitism-instance-by-instance.html)
(Lemma 1). This proves both analytic schemas at both sites, with the small
types covered by the preceding exclusion.

## A separate observation about returns

The finite reversal argument also works if we add a zero for every ordered
pair of sites. Keep $1_O$ and $M$ as the nonzero endomorphisms and take
$z$ as the zero from $O$ to $D$. A composite involving a zero is the
zero of the appropriate source and target. This rule is associative.
The added arrows are fixed by the group, and zero paths can never restore
a pin. The same proof of the ND entailment at $O$ applies, since every
prefix of a nonzero endomorphism is still a nonzero endomorphism.
Now every site can reach $O$. A closed sentence with coherent constants has
its original truth value on return to $O$, giving the entire Signature B schema.
The McKinsey argument above uses the one-way category.
