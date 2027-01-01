# Forests returning to a root [arithmetic and finite exits]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026, GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent checks of the order and exit variants, 25 December 2026.</p>

## Package

- **McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **BF.** The Barcan Formula at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **□Finite Inextensibility.** Necessarily, every inextensible relation, including a proposition, is finite.
- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **Axiom of Infinity (type t).** There are not finitely many propositions. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **Infinity Schema (type t).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **Finite Inextensibility.** Every inextensible relation, including a proposition, is finite.
- **Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **¬ Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **¬ Necessity of Analysis.** Every first-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each first-order analytical sentence.
- **¬ Non-contingency of the Continuum Hypothesis.** Either necessarily every real number structure satisfies the continuum hypothesis, or necessarily every real number structure falsifies it: that every subproperty of the continuum either injects into the natural numbers or is in bijection with the continuum. One sentence for each type $\sigma$.
- **¬ □Atoms are self-atoms (type t).** Necessarily, every atom is a self-atom: necessarily, if it is true, it is an atom.
- **¬ Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **¬ □Potential Infinity (type e).** Necessarily, for every natural number there could be at least that many individuals.
- **¬ □Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.
- **¬ □Countable Boolean Completeness (type t).** Necessarily, every countable property of propositions has a least upper bound, with countability relative to a type $\sigma$ as in Countable Boolean Completeness (type t); one instance for each $\sigma$.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ B for pure sentences.** The B instance for every closed sentence in the pure language.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.
- **¬ □McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.

## Definition

The basic construction, which each version uses or varies, is this. There is one individual. The [[core-and-stages|stages]] have heights 0, 1, 2, …; the *root* is the stage of height 0, and the model is evaluated there. A relational entity $x$ at the root is a table. It gives a set of tuples of root entities for each finite word $w$ of countable ordinals; and, for each $w$, each countable ordinal $i$ and each finite sequence $s$ of natural numbers, possibly empty, a set of tuples of entities of height $1+|s|$. The entry at the empty word is the actual extension. Write $x_w$ for the part of the table from $w$ on. It is required that, for every $w$, $x_{wi}=x_w$ for all but countably many $i$. A relational entity of positive height has an actual extension, a *forecast* and a predecessor of the next lower height. A forecast assigns extensions of the appropriate heights to nonempty finite sequences of natural numbers; two are identified when they agree at every nonempty member of some tree of sequences in which each member has all but finitely many of its one-step continuations.

The root has a loop for each countable ordinal $i$, taking $x$ to $x_i$, and an [[roots-and-entrances|entrance]] for each $i$ and $s$, which leads to height $1+|s|$: it puts on top of $x_i$ the layers that the table gives at $i$ and the successive initial segments of $s$. From a positive height a [[loops-and-returns|return]] gives the predecessor, and entrances add layers as in [[reduced-power-stack]]. A proposition is necessary at the root when it is true after all finite sequences of loops, with or without a further entrance: that is, when every entry of its table is full. This structure, evaluated as it stands, is a [[large-set-model|large-set model]], not an [[action-model|action model]].

Each relational root entity has two additional, independent components, which no move of the basic construction changes. One is an entity of a further model $E$ with one individual, obtained by first-order completeness, in which a true sentence of arithmetic is false and CH has the opposite truth value. The other comes from the full action model with two objects $K$ and $L$, each with one individual, in which $L$ has a loop of order two and there is a single arrow $h:K\to L$, which the loop leaves fixed: it consists of an entity $k$ of $K$ and a sequence of entities of $L$, all but finitely many equal to the image of $k$ under $h$. A proposition is necessary at the root when it is necessary in the basic construction and all these components are top. Relational constants denote top.

*A member of the group Roots that most moves leave unchanged, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds McKinsey.

Let $p$ be a proposition of the root and $k$ its value in the domain of the object $K$. All but finitely many of the exits to $L$ give $p$ the image of $k$ under the arrow $h$. This image is unchanged by the loop at $L$, so it is top or bottom there. If $p$ is necessarily possible it must be top. So it is possible that $p$ is necessary.

*Address: `return-forest-domains-arithmetic#settled-at-the-two-element-exit`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds BF, □Finite Inextensibility. Fails Necessity of Arithmetic, Necessity of Analysis, Non-contingency of the Continuum Hypothesis, □Atoms are self-atoms (type t).

The arithmetic component has Barcan locally. Any argument missing at the finite entrance can be lifted at a sufficiently late direct projection. The original return and varying omission tests still force every inextensible field to be finite, including at the positive levels.

*Write-up: [return-forest-with-exits](return-forest-with-exits.html). Address: `return-forest-domains-arithmetic#exit-arithmetic`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Fails Analytic Necessitism.

Let $\sigma$ be the type at which a real number structure is possible. The antecedent of Analytic Necessitism at $\sigma$ is true. Its consequent would give a real number structure whose property $N$ of being a number is rigid. By Finite Rigidity $N$ would be finite. But its successor relation is a bijection between $N$ and the property of being a number other than zero, and no finite property is in bijection with a subproperty that omits one of its instances ([[finite-subrelations-and-minimal-instances]], part 2). So the instance at $\sigma$ fails. This is the reasoning of [[finite-rigidity-excludes-a-necessary-real-structure]], used here in a model where a real number structure is known to be possible.

*General argument `arguments/analytic-necessitism-finite-rigidity`. It requires that Finite Rigidity holds in the model, and at some object reachable from the evaluation point there is a real number structure at some type: as when, at that object, there are a countably infinite set $A$ of entities of one type $\tau$ and, for each subset of $A$, an entity of type $\tau t$ with that subset as its actual extension, such that every set of tuples of these entities is an actual extension. For then the $\{a\}$ for $a\in A$ serve as numbers, in the order of some enumeration, and all the subsets as reals. What is true at that object is possible at the evaluation point. Here: The preceding propositions code every subset of the natural numbers at type $t$. All current extensions are available. Finite Rigidity follows from Finite Inextensibility at the root or, with unpaired labels, from necessary Finite Rigidity. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Arithmetic Necessitism. Fails □Potential Infinity (type e), □Potential Infinity (type t).

Arithmetic Necessitism holds, but vacuously, and at every type $\sigma$. Let $v$ be the reachable object at which every type has finitely many entities. If $I^*_\sigma$ were true at $v$, the operation $\operatorname{Suc}_\sigma$ would be one-to-one on the finite cardinalities at $\sigma$, which it maps into themselves, and $\mathbf 0_\sigma$ would not be one of its values; so there would be infinitely many finite cardinalities, different entities of the finite type $(\sigma t)t$ at $v$. So $I^*_\sigma$ is false at $v$, and $\Box I^*_\sigma$, the antecedent of the instance at $\sigma$, is false at the evaluation point. Potential Infinity at $\sigma$ is equivalent to $I^*_\sigma$ in C ([[potential-infinity-forms]]), so it is false at $v$ as well, and its necessitation is false at types $e$ and $t$.

*General argument `arguments/arithmetic-necessitism-finite-types-somewhere`. It requires that At some object reachable from the evaluation point every type has finitely many entities: as when the object is an extensionalist sink with finitely many individuals, or when it and every object reachable from it have finitely many individuals and finitely many arrows out. What is true at that object is possible at the evaluation point. Here: The exit $L$ has one individual and just two arrows, so every type is finite. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Axiom of Infinity (type t), Infinity Schema (type t).

The Infinity schema at type $t$ holds, since for each $n$ there are $n$ different propositions at the evaluation object and identity is literal there. For the Axiom, let $\Phi$ be the entity of type $(tt)t$ whose actual extension is the set of properties with finite actual extension. The domains contain what closed terms with parameters define, so there is an entity $W:=\lambda Y\, .\,\forall X\, .\,YX\to\Phi X$, true of exactly the properties of properties that hold only of properties with finite actual extension. $W$ holds of $\mathbf 0_t$. If $W$ holds of $Y$ and $\operatorname{Suc}_tY$ holds of $X$, then for some $y$ that has $X$ the property $\lambda u\, .\,Xu\land u\ne y$ has $Y$, so its actual extension is finite; identity being literal, that of $X$ has just one member more; so $W$ holds of $\operatorname{Suc}_tY$. Hence $W$ holds of every finite cardinality, and none holds of $\lambda u\, .\,\top$, whose actual extension is infinite. Only the evaluation object is considered, so it does not matter how necessity is evaluated.

*General argument `arguments/axiom-of-infinity-infinitely-many-actual-propositions`. It requires that For $\sigma=e$ and $\sigma=t$, identity at type $\sigma$ is literal at the evaluation object, and some entity of type $(\sigma t)t$ there has as its actual extension exactly the entities of type $\sigma t$ there whose actual extensions are finite: as when every set of tuples is an actual extension at the evaluation object, or every set of tuples with a support of the kind the model requires, finiteness being preserved by every symmetry. This is finite-extension-properties-everywhere at the evaluation object alone, and it does not matter whether the model is literally an action model. Here: No symmetry is imposed, so every set of tuples is an actual extension at the evaluation object, and identity is literal there. In both versions with exits repeat the chosen extension at all root words and use empty exit components. It requires that There are infinitely many propositions at the evaluation world. Here: For each set $A$ of natural numbers there is the proposition true after a path from the root just when the last loop on it with a natural number as its label has its label in $A$, and false at positive heights and on any extra exits. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails □Potential Infinity (type t).

As for individuals (the argument boundedly-many-individuals-somewhere), at type $t$. With $v$ and $n$ as the condition says, the numeral $\operatorname{Suc}^{n+1}_t\mathbf 0_t$ is a finite cardinality at $v$ and holds of no property of propositions at the identity arrow of any object reachable from $v$, so Potential Infinity (type $t$) fails at the identity arrow of $v$, and at the arrow into $v$; its necessitation fails at the evaluation point. No choice is used.

*General argument `arguments/boundedly-many-propositions-somewhere`. It requires that There are an object $v$ reachable from the evaluation point and a natural number $n$ such that every object reachable from $v$ has at most $n$ propositions. Here: The object $L$ of the additional action model sees only itself and has four propositions. Take $n=4$. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails □Countable Boolean Completeness (type t).

At the object given by the condition, Countable Boolean Completeness fails at type $t$, so it is not necessary there or at the evaluation point. Let $F$ be the property whose actual extension is $\{p_0,p_1,\dots\}$. The relation given with it maps its instances one to one into the numerals, so $F$ is countable. Let $z$ be any upper bound of $F$, that is, a proposition entailed by every $p_n$, and let $r$ be a proposition compatible with $z$ and incompatible with every $p_n$. Then every $p_n$ entails $z\wedge\neg r$, which is therefore an upper bound; and $z$ does not entail it, since $z$ is compatible with $r$. So no upper bound is least.

*General argument `arguments/countable-family-without-join-somewhere`. It requires that At some object reachable from the evaluation point there are pairwise distinct propositions $p_0,p_1,\dots$ such that every proposition there entailed by all of them is compatible with some proposition $r$ that is incompatible with each of them. Some property in the domain has $\{p_0,p_1,\dots\}$ as its actual extension, and some relation in the domain has as its actual extension a pairing of these propositions with numerals of some type, different propositions being paired with different numerals. In a model that compares tables along a filter or trees, a reachable object is the target of some entrance in every set of entrances belonging to the filter. Here: Divide the numbers $n$ of the entrances from a stage of height 1 (forecasts there are compared as in [[reduced-power-stack]]) into infinitely many infinite sets $D_0,D_1,\dots$, and let $p_k$ be true immediately after those numbered by members of $D_k$ and false elsewhere. A proposition $z$ entailed by every $p_k$ is true after all but finitely many of those in each $D_k$; choose the least such $d_k$ in each $D_k$ and let $r$ be true immediately after those numbered $d_0,d_1,\dots$. Then $r$ is compatible with $z$, and is incompatible with $p_k$, since they overlap at one number only and tables that agree at all but finitely many numbers are identified. They are false after longer sequences of entrances, and their predecessors, with any further components these have, are false. In the version `unpaired` the maps $h$ make no difference to them. In the versions with symmetries they are unchanged by them. The symmetries and the restrictions on tables do not affect these propositions, so the property that holds of just the $p$'s, and the pairing with numerals, continued unchanged wherever those restrictions require, are admitted. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails .2.

At a world $h$ in $p$ every later world is in $p$, so $\Box p$ holds there; at a world $h^{\prime}$ in $q$ every later world is in $q$ and so outside $p$, so $\Box\neg p$ holds there. So $\Diamond\Box p\land\Diamond\Box\neg p$ holds at the evaluation point, against .2. This is undirected-dot-two without fullness: in a full model the sets of worlds after two arrows with no common later world are such propositions.

*General argument `arguments/disjoint-persistent-dot-two`. It requires that Two nonempty propositions $p,q$ at the evaluation object are disjoint and persistent: $h\in p$ implies $m\circ h\in p$ for every arrow $m$ out of the target of $h$, and likewise for $q$. Here: With paired roots, and with paired and unpaired individuals, fix two of the ordinal labels. Take the proposition that the first of the two to have been used, together with the labels obtained from it, is the one, and the proposition that it is the other. A stage of positive height counts the label by which the root was left. Later moves do not change which came first. In the version with new rigid parts take two copies of one target of a step from the first node, and for each the proposition whose vector is top at that copy and at the nodes beyond it, and bottom elsewhere, all entries in the basic construction being false. In the arithmetic version take two places in the sequence of entities of $L$, and for each the proposition that is top at that place and false everywhere else. In both versions the additional component is not changed by moves of the basic construction. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails B for pure sentences.

The pure sentence $\exists p_1\ldots p_n\bigwedge_{i<j}p_i\ne p_j$ is true at the evaluation object and false at the world $V$ after it and at every world after $V$; so $\Diamond$ of it is false at $V$, and $\Box\Diamond$ of it false at the evaluation object. (The chain's own argument of 25 September, stated once.)

*General argument `arguments/fewer-propositions-after`. It requires that For some $n$, the evaluation object has $n$ distinct propositions, while some world after it, and every world after that one, has fewer. Here: The object $L$ of the additional action model sees only itself and has four propositions, there being two arrows from it. The root has infinitely many. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-06.*

### Holds Finite Inextensibility.

Let $F$ be an inextensible relation at the evaluation object $V$, and take $a$, $r$ and $U$ as the condition provides. It is necessary that $F$ is inextensible, so $F$ is inextensible after $a$, and there it has finitely many instances $c_1,\dots,c_m$. Each of these necessarily is $c_1$ or … or $c_m$. Since $F$ is weakly inextensible at $U$, it is necessary at $U$ that whatever has $F$ is $c_1$ or … or $c_m$. So after the return whatever has $F$ is $rc_1$ or … or $rc_m$. But after the return $F$ is the original relation at $V$, which therefore has at most $m$ instances and is [[finite-relations|finite]].

*General argument `arguments/finite-inextensibility-by-a-returned-move`. It requires that For the evaluation object $V$ and every inextensible relation $F$ at $V$, there are a move $a$ from $V$ to some object $U$ (possibly the identity) and a return $r$ from $U$ to $V$ such that $r$ after $a$ takes $F$ back to $F$, what is necessary at $V$ is true after $a$, what is necessary at $U$ is true after $r$, and at $U$ every inextensible relation has finitely many instances. The moves $a$ and $r$ may depend on $F$. Here: From the root choose an ordinal label that leaves $F$ unchanged; the entrance to height 1 at that label is undone by the return. At height 1 inextensible relations are finite, by the omission of one tuple at each entrance of the forecast. The moves leave the additional components of a root entity unchanged, and both testers are top there. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Mathematical Possibilism.

It is shown that the algebras that are small in the sense of the principle are finite, and that every finite one is represented.

*The benchmark.* The ordinal benchmark $H$ is the least property, at its type, that has the ordinal zero and is closed under successor and under limits of rigid subcollections. Let $z_0,z_1,z_2$ be the closed terms saying of a relation and a property of individuals that the relation well-orders the property and that the property has at least $0$, at least $1$ and at least $2$ instances. Necessarily there is just one individual, so $z_2$ is necessarily empty. Then $z_0$ is the ordinal zero, the successor of $z_0$ is $z_1$, that of $z_1$ is $z_2$, and that of $z_2$ is $z_2$, by Intensionality. Let $Y$ be a rigid property all of whose instances are among $z_0,z_1,z_2$. By persistence and inextensibility $Y$ is necessarily coextensive with the finite disjunction $\lambda z\, .\,z=z_i\lor\dots$ over those that are its instances. Necessarily $z_0$ includes $z_1$, which includes $z_2$, so the limit of $Y$, which requires a well-ordered property to satisfy every instance of $Y$, is necessarily coextensive with the last $z_i$ on the list, or with $z_0$ if the list is empty. So being one of $z_0,z_1,z_2$ is a property with zero and the closure conditions, and $H$ has at most three instances.

*Small algebras are finite.* Let $B$ carry a complete Boolean algebra and have an infinite actual extension, and let $Y$ be the countably infinite part of it that the condition supplies; choice is used only here, and in finding such a part. All relations among members of $Y$ are actual extensions, and finitely many entities can always be paired off by a term with parameters. So $H<Y$. If $A\subseteq Y$ has $A<Y$ then $A$ is finite, as an infinite subset of $Y$ is in bijection with $Y$ by an actual extension. Its finitely many subcollections are coded one to one by the members of a finite $C\subseteq Y$, and $C<Y$. So $Y$ is power-closed and larger than $H$, and $B$ is not small.

*Finite algebras are represented.* A finite complete Boolean algebra is the algebra of subsets of its $k$ atoms. Let $a_1,\dots,a_k$ be different propositional atoms and $p$ their disjunction, or $\bot$ if $k=0$. A proposition $q$ that entails $p$ is the disjunction of the $q\land a_i$, each of which is $\bot$ or $a_i$; and different sets of the $a_i$ have different disjunctions, since $a_i\land a_j=\bot$ for $i\ne j$. So the propositions entailing $p$, ordered by entailment, are isomorphic to the algebra. The isomorphism relates finitely many pairs, so a term with parameters defines it. Hence Mathematical Possibilism holds. Necessity enters only through theorems of C and the number of individuals, so the model need not be literally an action model.

*Write-up: [mathematical-possibilism-in-full-action-models](mathematical-possibilism-in-full-action-models.html). General argument `arguments/mathematical-possibilism-small-algebras-finite`. It requires that There is exactly one individual, at every world. Here: There is one individual at every stage, and in the version with arithmetic exits also in the further models. It requires that At the evaluation object identity is literal, and every infinite actual extension of a property, of any type, has a countably infinite part $Y$ such that every subset of $Y$ and every set of tuples of members of $Y$ is an actual extension: as when every set of tuples is an actual extension there, or every set of tuples with a countable support, countable unions of supports being supports. Here: Every set of tuples is an actual extension at the root. It requires that There are infinitely many propositional atoms at the evaluation object: propositions $p$ other than $\bot$ that are entailed by no proposition except $p$ and $\bot$. Here: Use the singleton of the identity in one of the numbered $L$ components and bottom elsewhere. This is admitted since only one component differs from bottom. By OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at every stage, and in the version with arithmetic exits also in the further models. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at every stage, and in the version with arithmetic exits also in the further models. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails B for pure sentences.

Let $\varphi$ be the sentence. It is true, and at the world in question $\Box\neg\varphi$ is true, so $\Diamond\varphi$ is possibly false: $\varphi\land\neg\Box\Diamond\varphi$. This contradicts B for pure sentences. The argument fewer-propositions-after is the case in which $\varphi$ says that there are at least $n$ propositions.

*General argument `arguments/pure-truth-lost-pure-b`. It requires that Some closed pure sentence is true at the evaluation point, while at some world seen from there it is false for ever: false there and at every world seen from there. For example, there is exactly one individual at the evaluation object, and there are always several at some later object. (The model need not be an action model.) Here: There are at least five propositions; at $L$, from which only $L$ is seen, there are four. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails □McKinsey.

The argument split-proposition-mckinsey at the identity of that object refutes McKinsey there; an arrow into it is a world at which McKinsey fails.

*General argument `arguments/split-proposition-necessary-mckinsey`. It requires that At some object reachable from the evaluation point, some proposition is split, as in split-proposition. Here: At the object $L$ of the additional action model take the proposition true at the identity and false at the loop of order two. The loop exchanges its two truth values. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*


## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.
- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, countable joins and return forests with exits, 25 December 2026.
- **Codex via Kodsi, 30 Dec** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, applications to the two exit versions, 30 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/return-forest.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
