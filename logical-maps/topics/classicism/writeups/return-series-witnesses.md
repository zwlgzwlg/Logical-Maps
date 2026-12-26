# A single extension for witnesses to possibilities

GPT-6.3 Astra (OpenAI) via Codex and the API, prompted by Daniel Kodsi, 24 December 2026.

We start with either the [ordinal-priority models](return-series-priorities.html) or [Fitelson’s original two-stack model](realizability-two-stack-bottoms.html). We add Possibly Witnessed Possibility in both cases. In the application to Fitelson’s model the construction also preserves necessary Modalized Relational Choice.

## A supply of exits

First build a hierarchy in the pure language. The bases are specified below. For each positive integer r add a point with independent exits to every base and every earlier positive level. Use a Cantor space of copies of each target. A direct exit to a lower level and a composite reaching the same level through an intermediate point are distinct projections.

At each type require an independently chosen locally constant function from the Cantor space into each target's discrete domain at that type. Individuals consist of exactly this product. At relation types include one extra factor on the newly built argument domains. This is either a completely arbitrary current extension, or a cofinite ordinal-priority table as in the [ordinal construction](return-series-priorities.html). Core shifts leave all exit information unchanged and fix individuals.

The exit value of every term at each copy is its whole target interpretation on projected parameters, with all the target's arguments at binders. It is locally constant because the finitely many parameters are jointly so. For the extra factor use the current or priority calculation, as appropriate. The earlier substitution and equivalence verification applies coordinatewise. Equality tests whole values and a box tests top in the extra factor and every target coordinate. In particular a projected box is the target's own box. The full current extensions separate all distinct tuples. For Logical Equivalence the current and shifted calculations run over every actual assignment and each target applies its own rule for abstracts. Thus equalities hold on whole values. This is the many-coordinate version of the [free predecessor](#a-free-predecessor-of-the-two-stack-model).

## Finitely many requirements

For a closed pure sentence, the core table at a positive level is constant. Its possibility therefore comes from current truth at this level or a nonbottom projection. In the latter case the sentence is possible at that target. Descent through the finite levels ends at actual truth somewhere in the hierarchy, provided the bases include a point of actual truth whenever the sentence is possible at a base. Both choices of bases below have this property.

Fix a **complete pure theory** before interpreting the constants. Enumerate the sentences of the pure language. Starting with all positive levels, retain at each step an unbounded subset agreeing on the next sentence. Keep the true side if unbounded and otherwise the false side. Every finite part of the resulting theory occurs at arbitrarily high levels. In particular it includes all the common pure verdicts and the designated negative instances. No single level need realize it all.

For a finite list of instances of Possibly Witnessed Possibility take their pure existential demands. For each one realized anywhere in the hierarchy choose a point with an actual witness tuple. Choose a level strictly higher than all these witnesses and satisfying the requested finite part of the fixed theory. At each used target assign disjoint nonempty clopen patches to its demands. On each patch give the indicated distinct constants, including individual constants, the witness values there. Fill unused places arbitrarily. These sections are locally constant. Reuse of a symbol across demands creates no conflict. A realized demand has a true instance at a projected copy, while a demand nowhere realized has false antecedent by descent.

Apply [fresh parameters in finite derivations](return-series-priorities.html#a-common-signature-argument) and Henkin compactness. This realizes the entire unboxed signature scheme while preserving the chosen complete pure theory. The conclusion concerns the limit theory of the positive levels, which may differ from the theory of any one base.

## Fitelson bases

Use the original machine in [Fitelson’s construction](realizability-two-stack-bottoms.html). For each closed pure sentence realized at a point obtained from an auxiliary model of the validity theory, include one such point as a base. This requires only a set of bases. The truth clause for each sentence is first-order in the fixed auxiliary language, so downward Löwenheim–Skolem bounds the sizes needed, and we can choose among models on bounded carriers. If a pure sentence is possible at a base, it is true at some chosen base. Otherwise its negation would be true in every auxiliary model and hence necessary at every base by §7. This supplies the descent argument without requiring an arrow between the bases.

Sections 9–12 give necessary Modalized Relational Choice, necessary failure of both transversal principles at every type and the necessary Axioms of Infinity. The [ordinal splitting argument](two-stack-atomlessness.html) gives necessary atomlessness at every relational type in these same models. In particular both implications from atoms to strong atoms and to self-atoms hold necessarily at the bases.

At the new levels a necessarily serial relation is necessarily serial in every exit coordinate. Choose a necessarily functional subrelation there by Modalized Relational Choice. Use one choice per piece of the finite clopen partition on which that target value is fixed. In the current table choose an ordinary functional subrelation. In the priority version repeat the current choice above the cutoff, selecting independently on serial columns below and at the cutoff and using the empty graph elsewhere. The nonserial columns form a null set at each row since necessity tests the entire seriality statement at that row. The resulting relation is necessarily functional and necessarily included. This proves the local scheme, and induction through the closed projections gives its necessity. Both infinities likewise persist. The scalar domain contains all clopen restrictions of a nonzero constant projection and the individuals contain the constant copies of an infinite base domain. The full current relations count all finite fields by ordinary deletion and successor. Current well-orders are available. Necessary Transversal Choice and necessary Transversal fail through any direct base projection. A modal well-order would give a well-order at a base and thus a transversal there, also impossible.

Any nonzero exit factor splits by restricting it to two disjoint nonempty clopen subpieces of a region of constant nonbottom value. Thus a local atom must be supported by the extra factor alone.

* **Free.** An atom is a current singleton with all exit coordinates bottom. It is a strong atom since each current test decides it and the exit projections are bottom. It is also a self-atom since its exit projections are empty. The current-only true bit gives Strong and Vanishing Actuality and witnesses ND-necessity of every truth. Every current extension with bottom exits is inextensible. At the current point any tester necessarily accepting all members accepts the whole current extension, giving inclusion since exits are empty. Internally at each target the empty relation is necessarily weakly inextensible.
* **Priority.** A nonzero core factor has a row with infinitely many occupied columns, by stabilization if necessary. Split these columns into two infinite sets and restrict the relation to each part of that row. This gives two disjoint nonzero parts. Together with the clopen split this proves atomlessness at each positive level at every relational type. The [local Finite Weak Inextensibility and ND arguments](return-series-priorities.html#common-signs) use only fixed projections and top testers or bottom guards. They still apply.

For either variant the two atom implications hold **necessarily**. At a positive level each closed implication has constant true core table by the local proof. Its projections are top by induction, starting with the necessary implications at the bases. The same argument gives **necessary atomlessness** in the priority variant. The free levels themselves have current singleton atoms. All these positive-level assertions are common pure sentences retained by the compactness argument.

For a separate **unextended** control, take any Fitelson point without adjoining levels. Its finite-cardinality assertions imply infinitely many actual values at every type, since a finite domain would be exhausted by the corresponding finite count using deletion. The [finite-assignment proof of Independence](return-series-priorities.html#a-common-signature-argument) preserves the negative **current** transversal signs, necessary Modalized Relational Choice, necessary atomlessness and both necessary atom implications. This last choice of signature uses no new frame construction.

## Mathematical bases

Use the outer ordinary priority point and the internal point of setting 1 or 3 of [the ordinal proof](return-series-priorities.html), both with cofinite rows. These are the separate ordinary base points before joining. At either, a possible pure sentence is true there since closed pure tables are constant. Use priority tables at each new level.

Necessary Grz persists by the stronger statement that each nonzero p has nonzero G(p). Here $G(p)=p\land\Box(\neg p\to\Box\neg p)$. A nonzero projection supplies this directly by induction, and the all-bottom case is the least-row argument. The Finite Weak Inextensibility tester has top projections throughout. Atomlessness persists by splitting a nonzero exit or a cofinite row. The same closed projection test gives necessity of the finiteness bound, atomlessness, both infinities and Relational Choice. A modal well-order is obtained with a constant core table and independent constant sections of modal well-orders at the targets.

At the two bases use the subset codes and singleton number labels at et from [the ordinal proof](return-series-priorities.html#five-settings). The two bases already disagree on analysis and CH there. In setting 1 they disagree on arithmetic at e as well. In setting 3 all positive levels have infinite individual domains, and the full current relations compute the outer arithmetic at each counting type. Both bases agree on all its standard sentences. Hence Necessity of Arithmetic holds at all types. Build this pure hierarchy in L and transfer the set-sized structures before using arbitrary new signatures in the ambient universe.

## A free predecessor of the two-stack model

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.

For a single exit, take the two-stack model of Branden Fitelson, with Claude Opus 5.6 and GPT-6.3 Astra, 23 December 2026. This gives a model of C in ZFC with **necessary Modalized Relational Choice** and **current Well-Ordering** at every type, where **necessary Transversal Choice fails at every type**. Thus even a full supply of current well-orders together with necessary modalized choices does not give a modal well-order.

### The construction

Take the BBK-model $B$ of [the two-stack construction](realizability-two-stack-bottoms.html). We use the following two conclusions from sections 9 and 11 of its proof. In $B$, every instance of Modalized Relational Choice is necessary, and every instance of Transversal Choice is false.

Take the same individuals and, at a relational type $\tau=\sigma_1\ldots\sigma_k t$, take
$$
 D_\tau=\mathcal P(D_{\sigma_1}\times\cdots\times D_{\sigma_k})\times B_\tau .
$$
The nullary product has one element. Write $\pi$ for second projection and take it to be the identity on individuals. Truth and current extension use the first coordinate.

The second coordinate of any term is its **whole** $B$-denotation on the projected assignment. At the first coordinate use the ordinary current clauses for Boolean operations, diagonal identity and quantification over $D_\sigma$. Application slices the current extension at the actual argument. Abstraction gives the table of current outputs at all actual bound arguments. Take the old individual constants and lift relational signature constants with any one fixed current extension per symbol. Here we use full current extensions. This is meaningful for the relational grammar, in which applications never produce individuals.

Here are the checks on C. Projection respects the term clauses, including application to a projected argument. At a binder the old interpretation already evaluates the abstraction in $B$. Substitution follows by induction, using old substitution after projection. Both conversion rules hold separately by current table evaluation and old conversion. Quantifiers, identity and Boolean truth have their usual clauses, and singleton extensions distinguish any two actual arguments. For Logical Equivalence, an H-theorem equating truth values gives identical current tables under every abstraction. The old abstractions are identical by Logical Equivalence in $B$. This proves identity of the pairs. Equivalently, one may induct on C derivations with the old and new interpretations together.

Since $\Box$ tests identity with top, for every formula with parameters we have
$$
 D\models\Box A(\bar x)
 \quad\Longleftrightarrow\quad
 D\models A(\bar x)\ \text{ and }\ B\models\Box A(\pi\bar x).
$$
In particular the old condition uses the **old box**. No action presentation of the old model is required.

### The choices

Each current domain has an external well-order. Taking it as first coordinate with arbitrary second coordinate gives a current well-order. Likewise any current partition has an admitted transversal, including partitions by coextension.

If $R$ is necessarily serial, its current table is serial and $\pi R$ is necessarily serial in $B$. Choose a current functional subrelation of the first table, and independently use old Modalized Relational Choice to get an old necessarily functional subrelation of $\pi R$. The pair is available. Functionality and inclusion both hold necessarily by the displayed equivalence. This works also for an empty input tuple. It proves Modalized Relational Choice here, and its necessity follows by applying the same equivalence to the closed instance with the old necessary verdict.

If Transversal Choice were necessary at any type, it would hold at that type in $B$, a contradiction. Likewise a modal well-order would project to a necessary well-order and hence a current well-order there, giving a transversal by taking the least member in each class. This also shows directly why selecting a subrelation does not require lifting an old well-order.
