# Complete transformation tables without transversals

We give two pointed C models using the same transformation action. The first separates necessary Transversal from Mathematical Possibilism together with necessary Boolean Completeness. The second separates it from second-order Analytic Necessitism together with Vanishing Actuality.

## The transformation site

Let $A$ be a set partitioned into uncountably many uncountable classes, all of the same cardinality, say $A=\omega_1\times\omega_1$ with equality of first coordinates as the equivalence relation. Write $G$ for its group of equivalence-preserving permutations. Write $G_D$ for the pointwise stabilizer of $D\subseteq A$.

Use one site $v$. Its monoid of arrows consists of triples
$$
 u=(f,d,j),\qquad f:A\longrightarrow A,\quad d\in\{0,1\},\quad j\in\mathbb Z,
$$
with the sole restriction that $f$ must be constant if $d=0$. Following $u$ by $s=(h,c,k)$ gives
$$
 su=(h\circ f,\min(c,d),k+j).
$$
The identity is $(1_A,1,0)$. Identify $g\in G$ with $(g,1,0)$. Individuals form a singleton with identity action.

Inductively, an entity $X$ of relational type $\bar\sigma t$ is a table assigning to each arrow $u$ a subset $X_u$ of the product of the already constructed argument domains. The empty product handles propositions. Require:

1. $X_{gu}=gX_u$ for every $g\in G$, using the diagonal action on arguments.
2. For some countable $D\subseteq A$, at fixed $d,j$ the entry $X_{(f,d,j)}$ depends only on $f|D$.

Call such a $D$ a dependence set. Transport is $(T_uX)_s=X_{su}$; the current extension is $X_1$. The transport has dependence set $f[D]$ if $u=(f,d,j)$, and satisfies the first requirement by associativity. Thus the induction defines actions, and on the subgroup $G$ these are permutation actions. Every entity with dependence set $D$ is fixed by $G_D$. In particular the current extension of a relational entity is supported by a countable pointwise stabilizer.

Use the [ordinary rows lemma](class-symmetries.html#ordinary-rows)
with countable pins and indices $(d,j)$. It supplies all current
extensions invariant under a countable pointwise stabilizer and the
term and identity checks. All exit data are absent. Agreement on a pin
survives postcomposition even at level zero, since composition there
uses the same map law. Use full relations for signature names.

## Necessary Boolean Completeness

Let $S$ be the current extension of a property of entities of a relational type. Choose a nonempty countable $D$ such that $G_D$ preserves $S$. Define
$$
 L_{(f,d,j)}=\bigcup\{X_{(b,d,j)}:X\in S,\ b|D=f|D,\ (b,d,j)\text{ is an arrow}\}.
$$
This has dependence set $D$ and is equivariant by postcomposing the maps $b$ by a permutation in $G$. It is an upper bound of $S$.

Suppose $Z$ is any upper bound, with countable dependence set $B$. Fix one summand, with $X$ having countable dependence set $C$. Choose $g\in G_D$ moving $C\setminus D$ off $B\cup D$. This is possible even by permutations within individual equivalence classes, since each is uncountable. Then $T_gX\in S$. There is a transformation $r$ agreeing with $f$ on $B$ and satisfying $r(gx)=b(x)$ for $x\in C$: the prescriptions agree on their overlap by the choice of $g$ and the agreement on $D$. At level zero simply use $r=f=b$, since these constant maps agree on the nonempty set $D$. Consequently
$$
 X_{(b,d,j)}=(T_gX)_{(r,d,j)}\subseteq Z_{(r,d,j)}=Z_{(f,d,j)}.
$$
This proves minimality. Entrywise complements give greatest lower bounds as well, for every relational type. There is just one site, so the result is necessary.

## Mathematical Possibilism

We use the one-individual ordinal bound recorded in the public result *An actual S5 point with Rigid Comprehension and no necessary Transversal* (universal-actual-diagonal-tails): the inexact individual ordinal benchmark is bounded by the three closed well-order thresholds in the singleton-individual case. The bound uses the closed thresholds for the one-element carrier, not a bound on the number of propositions. In applying it here, closed pure terms have identical transports, and a rigid subcollection of the finite closed thresholds cannot acquire further members: its current members persist, and the closed finite disjunction of their identities is a persistent tester bounding it by inextensibility. Thus the singleton threshold bound applies also with the present noninvertible arrows.

Every infinite current carrier $B$ contains an externally countably infinite subset $Y$. The union of dependence sets of its elements is countable. Consequently every subset of $Y$, and every graph on finite tuples of its elements, is a current extension, by the extension observation above. The finite benchmark injects into $Y$ and not conversely. Every internally strictly smaller subset of $Y$ is finite, since an external bijection from an infinite subset onto $Y$ is admitted. For each finite $U\subseteq Y$, use $2^{|U|}$ distinct elements of $Y$ as codes for the subsets of $U$. Even the graph relating a code to all properties with the specified current extension is admitted: the pointwise stabilizer of the elements of $U$ and the codes preserves this graph, by equivariance of current application. This codes nonrigid as well as rigid subcollections, with exactly one code per extension. Hence $Y$ is power-closed. Small carriers are therefore finite.

At each integer $j$ the proposition true precisely at level zero and integer $j$ is an atom. Indeed the constant transformations at that coordinate are transitive under postcomposition by $G$, and propositional entries are invariant under that action. The interval below a union of $n$ such atoms is exactly the $n$-atom finite Boolean algebra. Every current finite Boolean algebra has an ordinary order isomorphism onto one of these intervals, using bottom for the trivial algebra. Its finite graph is an admitted current relation. This proves the full carrier schema without any assumption that an arbitrary external infinite algebra is internally complete.

## Failure of Transversal

At level one all permutations occur. Apply the
[fresh class argument](class-symmetries.html#failure-of-transversal)
at index $(1,0)$. Countable pins miss entire classes and can be moved
apart within classes. The maps used in the contradiction are all at
level one, so the constant level poses no extra condition.

## An entrance with represented powers

Keep $v$ unchanged and adjoin a site $o$ with identity and one entrance $i:o\to v$ together with its distinct composites $ui$, for all the preceding arrows $u$. There are no arrows back. Individuals remain singletons. Inductively a relational entity at $o$ is a pair $(S,X)$ of an arbitrary current tuple set on the source domains and a target entity of the same type. Its transport along $ui$ is $T_uX$. Equality of pairs is exactly agreement along all arrows out of $o$, including the identity. Lambda abstraction takes the ordinary current extension at $o$ and the target abstraction with the parameters transported along $i$. The target transport law verifies every composite. This also verifies closure under higher quantification, with no support condition imposed on the source coordinate. Use full relations for the signature at both sites.

The proposition true just at the source identity entails every current truth, and from the target it is impossible. It witnesses Vanishing Actuality.

At any relational carrier type there are continuum many distinct target codes obtained by taking full entries precisely at integers belonging to an arbitrary subset of $\mathbb Z$, independently of the map and level. Transport acts on these codes by translation, bijectively, and depends only on the integer. Choose disjoint codes for the standard naturals and their powerset, and choose one source lift of each code. Give them the standard real-number structure at the source.

For each structural relation take exactly its direct image on the translated codes at each composite $ui$. These are admitted target tables: dependence sets are empty and $G$ fixes the codes. The same prescription works for every external relation on finite tuples of the chosen numbers and reals. All these relations are rigid: their extensions at every subsequent arrow are exactly the images of their present extensions. This gives persistence, and any tester necessarily accepting the present members accepts those images, giving inextensibility. Codes remain pairwise distinct since translation is bijective. Every transported structure is an ordinary standard structure, including for higher-order tests, which are actual subsets of the standard carriers.

For each required arity collect the chosen lifts of all the external relations of that arity into a source property, and at each composite take exactly their transported images. Again these target entries depend only on the integer and are $G$-invariant. They define a rigid property by the same direct-image argument. At every arrow those images represent every relation on the transported codes, by pulling its extension back along the code bijection. This proves all represented-power instances simultaneously. The individual carrier instance has false antecedent.

Finally the entrance reaches the unchanged site where Transversal fails. Thus the source satisfies second-order Analytic Necessitism and Vanishing Actuality but not necessary Transversal.
