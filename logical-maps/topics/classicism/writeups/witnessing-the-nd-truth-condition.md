# Finite reversals, S5 obstruction, and the promotion of ND truth

## Paired blocks and two entrances

The distinction exploited below is between reversing a finite restriction and reversing it by arrows which themselves satisfy the requirements of an S5 operator. A block with one extra unpaired point separates these requirements.

### The injection site

Take a countable collection of blocks, one plain block $A$ and infinitely many marked blocks. Each contains countably infinitely many disjoint doublets, and each marked block additionally contains one singleton. Regard blocks and points as separate sorts of coordinates, with the block of a point specified.

Let $M$ consist of injections on both sorts respecting incidence and **reflecting** doublethood: if two distinct image points form a doublet, their originals form a doublet. A doublet may be separated. Composition is written in traversal order, $ab$ meaning first $a$, then $b$. At the site $D$ take endomorphisms $M$ together with a two-sided zero.

Use the group $G$ of structural permutations of the blocks and points (preserving doublets and singletons). It acts on $M$ by conjugation. Stabilizers of finite coordinate sets have finitely many orbits on tuples of any given finite length: the data are the equality, block, doublet and singleton patterns, including their incidences with the fixed coordinates and the plain block. This also follows by extending compatible finite patterns to permutations, completing any partially specified doublets first.

### Categories and domains

In the one-way version add a site $O$ with just its identity endomorphism, one arrow $z:O\to D$, and no arrow back. Every continuation of $z$ is $z$. In the returning version take the nonzero endomorphisms at $O,D$ to be respectively the identity and $M$, and add a zero arrow for every ordered pair of sites. A composite involving a zero is the zero of the appropriate source and target. These prescriptions are associative. The group fixes the added arrows.

Here are the full domain specifications, in particular the restrictions on higher-order tests. Take $e$ singleton everywhere. Recursively, an object of type $\bar\sigma t$ at $i$ is a table $F$ giving, for every arrow $a:i\to j$, a subset $F_a$ of the product of the argument domains at $j$. For the empty tuple these are truth bits. Impose two conditions:

* On the $M$ coordinates, if present, the table depends only on the restriction of the injection to some finite set of block and point coordinates.
* The table has finite support under the diagonal $G$-action, which transports both the arrow index and the argument tuple. That is, the pointwise stabilizer of some finite coordinate set fixes the table.

There are no other restrictions. Restriction along $a$ is $(F\cdot a)_b=F_{ab}$. For the first condition, after an injection $a$ use the image under $a$ of the old finite determining set. For the second, fix the old supports, the determining set and its image. Conjugating $a$ then leaves its restriction to the determining set unchanged, even after any common continuation. Restriction along a zero gives a table constant for each target site, with the old permutation support. Thus restrictions exist and compose literally.

Application fills the first argument at coordinate $b$ with the argument restricted along $b$. This satisfies both support conditions: agreement on a determining set for an object implies equality of its entire restrictions, by postcomposition. The diagonal action commutes with evaluation in the transported coordinates.

For clarity, abstraction at coordinate $a$ uses the body with the old environment restricted along $a$ and **arbitrary fresh arguments at the target**. Truth connectives are pointwise, quantifiers range over the indicated local domains, and necessity tests every continuation. These clauses commute with restriction and with transport by $G$, by induction; in the quantifier clause transport bijects the entire target domain. For abstraction the union of the determining sets of the finitely many parameters suffices, since agreement there gives identical restricted environments. The union of their permutation supports suffices by transport. The same argument applies to formula truth tables, including quantification and necessity. This verifies closure without assuming arbitrary external subsets as tests.

Equality is literal equality of tables, equivalently necessary coextension over all arguments at every target. It is also Leibniz equality: the test of equality to a parameter has at each coordinate the singleton of its restriction, and satisfies both conditions. At $t$ equality is necessary equivalence. These are the usual arrow-table semantics of C: the application and abstraction clauses give beta and eta, the Boolean and quantifier clauses give classical higher-order logic, and the table equality clauses give the intensional identity principles. In particular current coextension alone was not used as identity. Interpret constants by coherent families, for example the empty relations and the unique individual.

### The modal separation at $D$

Finite pin tests, requiring a nonzero injection to fix a given finite set of coordinates, are admitted propositions. So are the tests below involving a specified block, point or doublet. Set

$$p(a)\quad\Longleftrightarrow\quad a\in M\text{ and }a(A)=A.$$

We show $\Box_5p$. Use the following elementary S5 consequences for any S5 operator $X$: preservation of necessary implication, necessity of theorems at each restriction, and $u\to X\neg X\neg u$. In particular if $u$ holds now, $X$ requires the proposition $\neg X\neg u$. These laws apply also to the restricted operator at every arrow.

First, for each doublet, $X$ requires its preservation by a nonzero arrow. Indeed pin its two points. After separation no continuation can restore both, by reflection of doublethood; nor can a zero restore them. Thus at such arrows the pin is $X$-impossible. Apply the preceding S5 observation and monotonicity.

Next, $X$ requires each specified singleton to go to a singleton. Pin that point. If sent to a member of a doublet, any continuation restoring it must separate the latter doublet. By the first result at that restriction the pin is $X$-impossible. Zeros again cannot restore it. Apply the same observation.

Finally pin $A$. If it goes to a marked block, restoring it requires sending that block's singleton into the plain block, contrary to the second result at that restriction. Consequently $X$ requires $p$. This argument uses individual pins, not an infinitary conjunction inside $X$.

In contrast $\hat{\hat\Box}p$ fails. Let $q$ be any current truth and choose a finite determining set $S$ for it on $M$, including the blocks of its points and $A$. Choose a marked block $B$ outside this set. Take $a$ interchanging $A,B$ on blocks, identical elsewhere, mapping the doublets of $A$ into doublets of $B$. The reverse block injection on points can use a spare doublet for the singleton, with the remaining doublets injected into other doublets. Then $p(a)$ is false.

We claim $\Diamond_{\ne}q$ at $a$. For any truth $r$ there, let $T$ be a finite determining set for $r$ on $M$. We can choose $b$ interchanging $B,A$ such that $ab$ fixes $S$, and $b$ preserves every doublet, using one spare doublet of $A$ for the singleton of $B$. Indeed the finitely prescribed reversals from $a(S)$ extend by mapping whole doublets, leaving infinitely many spare doublets. On other blocks use the identity. There is $c\in M$ with $bc$ fixing $T$: reverse the finitely prescribed whole or partial doublets, and, if prescribed, return the image of the singleton to that singleton. In this last case its companion can be sent to a fresh doublet, separated from it. Complete all remaining injections using unused doublets. Thus $r(bc)$ and $q(ab)$ hold. This defeats every proposed witness $r$ to $\Box_{\ne}\neg q$ at $a$, proving the claim. No true $q$ therefore witnesses the double hat. The same reasoning works with either entrance, since added zero paths never restore a pin.

### Entrance and settling properties

In the one-way category every proposition at $D$ settles along its zero: all further continuations give the same bit. At $O$ it settles along $z$. Hence McKinsey holds at both sites: necessary possibility forces the settled bit to be true. At $O$ a truth either remains true on exit or can never be regained after being lost. The identity arrow consequently witnesses irrecoverability.

In either category every proposition at $O$ entails its ND-necessity. At the identity use the test pinning that identity. At a zero image the incoming proposition is constant for each target site. If true at the current target, use the test of being a nonzero endomorphism there. Every prefix of a path satisfying this test is a nonzero endomorphism at the same site, where the incoming proposition is true. This proves the entailment at every arrow, not just the current truth condition. Since $D$ is accessible, necessary 5-to-two-hat fails at $O$.

In the returning category every site can reach $O$. A closed sentence with the coherent interpretation of the constants has its original truth value on return to $O$, by the restriction lemma. This proves the entire signature B schema.

### Analysis in the one-way category

Call a table family constant by target if its coordinate at an arrow depends only on the target, with the same specified extension there regardless of source. Such families with finitely supported extensions are admitted and coherent. In particular every permutation-invariant local subset can be used as an extension, taking empty extensions at other targets if desired.

At $D$, every type with only individual arguments and truth output, including $t$, has countably many objects. For fixed finite determining and permutation supports, the possible restrictions of injections to the determining set have only finitely many orbits under the stabilizer after also fixing the determining set. There are consequently only finitely many invariant truth assignments there, and a separate zero bit. Take the countable union over supports. At $O$ these types are finite. The individual type itself is singleton.

None of these small types can carry a real number structure. Indeed for any proposed structure fix finite permutation supports for its data. Its standard successor iterates of zero form an admitted subset: they are fixed individually by the stabilizer, and the subset can be used as a constant-by-target extension. Induction therefore makes these all the numbers. Every external subset of them is now likewise admitted, so the representation of sets of numbers requires uncountably many reals, impossible in a countable domain. This argument does not presuppose full semantics for arbitrary subsets of the ambient type.

Every other type admits continuum many coherent, pairwise necessarily distinct objects fixed by $G$. To see this, the small truth-output types at $D$ already have infinitely many $G$-orbits: pinning $n$ distinct marked blocks gives different orbits for different $n$, as witnessed by permutations moving one unpinned block. Inductively, if an argument type has infinitely many orbits at $D$, take arbitrary unions of a countably infinite selection of these orbits in that argument, ignoring the others. Use these invariant extensions at $D$ and empty extensions at $O$ in constant-by-target families. They remain distinct at both sites, since $D$ is reachable from both. This proves the assertion by type induction and supplies infinitely many orbits for its next application.

Choose distinct such families to label the standard numbers and all their subsets. At each site use precisely their local values for the number and real extensions, and the standard successor and membership extensions on these labels. All are invariant, so the constant-by-target tables exist. The labels transport exactly, without identifications or additional instances; the four relations thus satisfy persistence and inextensibility at every arrow, and the required necessary distinctness holds. The structure is a real number structure everywhere: it has standard numbers and represents even all external subsets of them.

For each positive arity take, for every external relation on the combined labels, the constant-by-target relation having exactly the corresponding tuples at each site. These relations too transport exactly and are pairwise necessarily distinct. Their collection at each site is invariant and defines a constant-by-target property with exactly these instances. It is rigid, its members are rigid, and any admitted local relation agrees on the labels with one of them, simply by taking its current extension there. This proves represented powers for all finite arities simultaneously. Together with the small-type argument it establishes both analytic necessitism schemas at both sites of the one-way construction.

## Possible witnessing promotes the ND condition

Let $c$ be a relational constant as in the [[signatures|signature conventions]].
For a variable $X$ of its type, put $p_X=\exists\bar x\,X\bar x$,
using $X$ itself for the empty tuple. Put
$P(X)=p_X\land\neg\Box_{\ne}p_X$. This is pure. The entailment premise
gives $\Box\neg P(c)$, so Possibly Witnessed Possibility gives
$\neg\Diamond\exists X\,P(X)$. At any accessible point each proposition
is the existential closure of a constant-valued relation of this type,
by nonemptiness and Intensionality. Thus necessarily every truth is
ND-necessary. The reverse implication is automatic by reflexivity in the
definition of $\Box_{\ne}$. At every accessible point the double hat
consequently reduces to $\exists q\,(q\land\Box(q\to p))$, equivalent to
$p$. Factivity of 5-necessity gives the required necessary implication.

Argument for arbitrary relational signatures by OpenAI Codex, prompted by Daniel Kodsi, 25 December 2026.
