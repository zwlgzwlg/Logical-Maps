# Forests returning to a root [symmetric, over a saturated order]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026, GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent checks of the order and exit variants, 25 December 2026.</p>

## Package

- **BF.** The Barcan Formula at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **Atomlessness.** Atomlessness in the displayed closed propositional formulation.
- **B for sentences of Σ.** The B instance for every closed sentence of the language of the fixed signature Sigma.
- **Truths are two-hat necessary.** Every truth is two-hat necessary.
- **Countable Boolean Completeness.** Every countable property of entities of a relational type has a least upper bound in that type, where a property is countable relative to a type $\sigma$ when it injects into the finite cardinalities of properties of type $\sigma$; one instance for each $\sigma$.
- **□Finite Inextensibility.** Necessarily, every inextensible relation, including a proposition, is finite.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **B for pure sentences.** The B instance for every closed sentence in the pure language.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ Boolean Completeness (type t).** Every property of propositions has a greatest lower bound.
- **¬ Weakly Inextensible Comprehension.** Every relation, including a proposition, is coextensive with a weakly inextensible one.
- **¬ Self-atoms are atoms (type t).** Every self-atom is an atom.
- **¬ Transversal.** There is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.
- **¬ □Countable Boolean Completeness (type t).** Necessarily, every countable property of propositions has a least upper bound, with countability relative to a type $\sigma$ as in Countable Boolean Completeness (type t); one instance for each $\sigma$.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.
- **¬ Irrecoverability.** Every truth could be true in such a way that, once it has been given up, it can be regained only at worlds from which everything now true is still possible.

## Definition

The basic construction, which each version uses or varies, is this. There is one individual. The [[core-and-stages|stages]] have heights 0, 1, 2, …; the *root* is the stage of height 0, and the model is evaluated there. A relational entity $x$ at the root is a table. It gives a set of tuples of root entities for each finite word $w$ of countable ordinals; and, for each $w$, each countable ordinal $i$ and each finite sequence $s$ of natural numbers, possibly empty, a set of tuples of entities of height $1+|s|$. The entry at the empty word is the actual extension. Write $x_w$ for the part of the table from $w$ on. It is required that, for every $w$, $x_{wi}=x_w$ for all but countably many $i$. A relational entity of positive height has an actual extension, a *forecast* and a predecessor of the next lower height. A forecast assigns extensions of the appropriate heights to nonempty finite sequences of natural numbers; two are identified when they agree at every nonempty member of some tree of sequences in which each member has all but finitely many of its one-step continuations.

The root has a loop for each countable ordinal $i$, taking $x$ to $x_i$, and an [[roots-and-entrances|entrance]] for each $i$ and $s$, which leads to height $1+|s|$: it puts on top of $x_i$ the layers that the table gives at $i$ and the successive initial segments of $s$. From a positive height a [[loops-and-returns|return]] gives the predecessor, and entrances add layers as in [[reduced-power-stack]]. A proposition is necessary at the root when it is true after all finite sequences of loops, with or without a further entrance: that is, when every entry of its table is full. This structure, evaluated as it stands, is a [[large-set-model|large-set model]], not an [[action-model|action model]].

This is the version `symmetric` with $\omega_1\times\mathbb Q$ replaced by the order of a nonprincipal ultrapower of the rationals, in which countably many intervals just above a point have a common part of the same kind. Instead of $x_{wi}=x_w$ for all but countably many $i$, this is required for all $i=(b,d)$ with $b$ above some bound, which may depend on $x$ and $w$. Relational constants denote top.

*A member of the group Roots that most moves leave unchanged, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds BF, Necessity of Second-Order Analysis, Atomlessness, B for sentences of Σ, Truths are two-hat necessary.

The arguments for the version `symmetric` apply here, with the bound on the letters in place of countable sets of exceptions. (1) Every entity of every stage is the image of an entity of the root under each given move: prescribe the required table after that one word of labels, make all else empty up to a bound above the labels and the support used, and repeat the table above it. So a property necessarily had by every entity of the root is had by every entity of every stage, which is the Barcan Formula. (2) All sets of numbers, and all relations between a given structure's numbers and reals, are available with a common countable support, so every real number structure at every stage is standard and all agree on second-order analysis. (3) A nonzero relation has a tuple somewhere, say after a word $w$ of labels. For a new high label $i$ the table is the same after $w$ and after $wi$, so the relation is divided by the proposition that the pair of labels to which $i$ belongs has been used; Atomlessness follows. (4) Constants denote top, so the truth of a sentence of Σ depends only on the height, and every stage can reach the root. This gives the Signature B principle. (5) Let $p$ be true at the root, and let $q$ be true just at the words of labels all of which are above a bound beyond which $p$ does not change. At a root position where $q$ is possible no other label has been used, so $p$ is true there. At a positive height $q$ is false, and becomes true only after a return to the root; but the proposition true only at present is impossible after any such return, so $q$ is not ND-possible there. So, necessarily, if $q$ is ND-possible then $p$ is true, and $p$ is necessary in the two-hat sense.

*Write-up: [return-forest](return-forest.html). Address: `return-forest-domains-saturated-order#basic-construction-over-a-saturated-order`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails .2, Boolean Completeness (type t), Weakly Inextensible Comprehension, Self-atoms are atoms (type t).

The labels $(b,0)$ and $(b,1)$ are treated alike throughout, except in (2). (1) The proposition that the labels at $b$ were used before those at $b^{\prime}$, and the one that they were used after, are possible, exclude each other and persist; so .2 fails. (2) For $c>b$ and $d=0,1$ let $q_{c,b,d}$ be true just at the first height after leaving the root by the label $(b,d)$, with only labels above $c$ used before. Let $z$ be an upper bound of all $q_{c,b,0}$ with $c>b$. For some $j>b$ the part of $z$ after the label $(j,0)$ is unchanged by exchanging the two labels at $b$. Choose $c$ between $b$ and $j$. Then $z$ is true after $(j,0)$ followed by leaving through $(b,0)$, hence also after $(j,0)$ followed by leaving through $(b,1)$. Making $z$ false whenever a label at $j$ was used and the root was then left through $(b,1)$ with only labels above $c$ used before gives a smaller upper bound. So Boolean Completeness fails at type $t$. (3) Let $x_b$ be true until a label at $b$ is used and false ever after. A relation whose extension is the set of all $x_b$ is unchanged by some new label $i$, at $b$ say. The property that leaves out just $x_b$ after a use of a label at $b$ necessarily holds of each $x_c$, but is not entailed by the relation. So Weakly Inextensible Comprehension fails. (4) The proposition true just at the first height after leaving the root by a label at $b$, no such label having been used before, is a self-atom, since wherever it is true it is true at that moment only; it is not an atom.

*Write-up: [return-forest](return-forest.html). Address: `return-forest-domains-saturated-order#failures-over-a-saturated-order`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Countable Boolean Completeness, □Finite Inextensibility. Fails Transversal.

Countable intersections of protection intervals still contain a protection interval. The open rays are homogeneous, so choosing one name for each extension is still impossible.

*Write-up: [return-forest-with-countable-joins](return-forest-with-countable-joins.html). Address: `return-forest-domains-saturated-order#countable-joins`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Fails □Countable Boolean Completeness (type t).

At the object given by the condition, Countable Boolean Completeness fails at type $t$, so it is not necessary there or at the evaluation point. Let $F$ be the property whose actual extension is $\{p_0,p_1,\dots\}$. The relation given with it maps its instances one to one into the numerals, so $F$ is countable. Let $z$ be any upper bound of $F$, that is, a proposition entailed by every $p_n$, and let $r$ be a proposition compatible with $z$ and incompatible with every $p_n$. Then every $p_n$ entails $z\wedge\neg r$, which is therefore an upper bound; and $z$ does not entail it, since $z$ is compatible with $r$. So no upper bound is least.

*General argument `arguments/countable-family-without-join-somewhere`. It requires that At some object reachable from the evaluation point there are pairwise distinct propositions $p_0,p_1,\dots$ such that every proposition there entailed by all of them is compatible with some proposition $r$ that is incompatible with each of them. Some property in the domain has $\{p_0,p_1,\dots\}$ as its actual extension, and some relation in the domain has as its actual extension a pairing of these propositions with numerals of some type, different propositions being paired with different numerals. In a model that compares tables along a filter or trees, a reachable object is the target of some entrance in every set of entrances belonging to the filter. Here: Divide the numbers $n$ of the entrances from a stage of height 1 (forecasts there are compared as in [[reduced-power-stack]]) into infinitely many infinite sets $D_0,D_1,\dots$, and let $p_k$ be true immediately after those numbered by members of $D_k$ and false elsewhere. A proposition $z$ entailed by every $p_k$ is true after all but finitely many of those in each $D_k$; choose the least such $d_k$ in each $D_k$ and let $r$ be true immediately after those numbered $d_0,d_1,\dots$. Then $r$ is compatible with $z$, and is incompatible with $p_k$, since they overlap at one number only and tables that agree at all but finitely many numbers are identified. They are false after longer sequences of entrances, and their predecessors, with any further components these have, are false. In the version `unpaired` the maps $h$ make no difference to them. In the versions with symmetries they are unchanged by them. The symmetries and the restrictions on tables do not affect these propositions, so the property that holds of just the $p$'s, and the pairing with numerals, continued unchanged wherever those restrictions require, are admitted. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Finite Inextensibility.

Let $F$ be an inextensible relation at an object $V$ that can be reached, and take $a$, $r$ and $U$ as the condition provides. It is necessary that $F$ is inextensible, so $F$ is inextensible after $a$, and there it has finitely many instances $c_1,\dots,c_m$. Each of these necessarily is $c_1$ or … or $c_m$. Since $F$ is weakly inextensible at $U$, it is necessary at $U$ that whatever has $F$ is $c_1$ or … or $c_m$. So after the return whatever has $F$ is $rc_1$ or … or $rc_m$. But after the return $F$ is the original relation at $V$, which therefore has at most $m$ instances and is [[finite-relations|finite]]. Since $V$ was any object that can be reached, Finite Inextensibility is necessary.

*General argument `arguments/finite-inextensibility-by-a-returned-move-everywhere`. It requires that For every object $V$ that can be reached from the evaluation object and every inextensible relation $F$ at $V$, there are a move $a$ from $V$ to some object $U$ (possibly the identity) and a return $r$ from $U$ to $V$ such that $r$ after $a$ takes $F$ back to $F$, what is necessary at $V$ is true after $a$, what is necessary at $U$ is true after $r$, and at $U$ every inextensible relation has finitely many instances. The moves $a$ and $r$ may depend on $F$. Here: From the root (either root, if there are two) choose a label that leaves $F$ unchanged, as all but countably many of the labels do, or, over a saturated order, all those above some bound; the entrance to height 1 at that label is undone by the return. At positive heights take the identity: inextensible relations are finite there, by the omission of one tuple at each entrance of the forecast. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Axiom of Infinity (type t).

As for individuals (necessary-axiom-of-infinity-individuals), at type $t$. At the identity arrow of each reachable object $v$, with $\Phi$ of type $(tt)t$ holding there of exactly the properties of propositions with finite extension, $\lambda Y^{(tt)t}\, .\,\forall X^{tt}\, .\,YX\to\Phi X$ is in the domain, holds of $\mathbf 0_t$, and passes to successors, identity at $t$ being literal at $1_v$; so every finite cardinality holds only of properties with finite extension, and none holds of the universal property of propositions, whose extension is the infinite set of propositions at $v$. So the Axiom of Infinity at type $t$ holds at every reachable object, and its necessitation at the evaluation point.

*General argument `arguments/necessary-axiom-of-infinity-propositions`. It requires that At every object $v$ reachable from the evaluation point, and for $\sigma=e$ and $\sigma=t$: identity at type $\sigma$ is literal at the identity arrow of $v$, and some entity of type $(\sigma t)t$ in the domain at $v$ holds, at the identity arrow of $v$, of exactly those entities of type $\sigma t$ in the domain there whose extension at that arrow is finite. Extensional fullness at every object gives this, and so does codomain-intensions, the intension with value $S_U$ at every arrow into $U$ being in the domain for any sets $S_U$. Here: At every stage every set of tuples (in the version over a saturated order, every such set with a countable support) is the actual extension of some entity, and identity is literal. The set of the properties with finite extension is fixed by the symmetries. It requires that There are infinitely many propositions at every object reachable from the evaluation point. Here: The propositions true exactly at the stages of height $k$, for different $k$, are different at every stage, since stages of every height can be reached from every stage, by way of the root. None of them depends on the labels, so they satisfy the conditions on entities. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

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

### Holds B for pure sentences.

Let $\varphi$ be a closed pure sentence true at the evaluation point. Every world seen sees a world at which $\varphi$ is true, so $\Diamond\varphi$ is true at every world seen; that is, $\Box\Diamond\varphi$.

*General argument `arguments/pure-truths-recur-pure-b`. It requires that Every world seen from the evaluation point sees a world at which the same closed pure sentences are true as at the evaluation point: for instance one of the same object, or, where the later domains are ultrapowers, one of an ultrapower of that object. This is so in an action model if from the target of every arrow out of the evaluation object there is an arrow back to the evaluation object. (The model need not be an action model.) Here: In the version `saturated-order`, `unpaired`: From a positive height the returns lead back to the root. In the version `paired`: The returns lead back to a root, and there are ordinary arrows from $V$ to $W$, such as one sending everything to one block. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Irrecoverability.

Irrecoverability says that if $p$ is true, then it is possible that $p$ is true and that every truth $q$ is such that, necessarily, if $p$ has become false then necessarily, if $p$ is true again, $q$ is still possible. Let $w$ be the evaluation point or any world seen from it at which $p$ is true, and let $v$ be as in the condition, and $q$ the proposition true at $w$ and impossible at $v$. From $v$ one sees a world at which $p$ is false, and from this a world at which $p$ is true. At the latter $q$ is not possible, since it is impossible at $v$. So at $w$ the truth $q$ is a counterexample to the generalization. As $w$ was any such world, Irrecoverability fails for $p$.

*General argument `arguments/regained-truth-irrecoverability`. It requires that Some proposition $p$ of the evaluation object is true there, and the following holds of the evaluation point and of every world $w$ seen from it at which $p$ is true. From $w$ one sees a world $v$ such that (i) some proposition true at $w$, which may be any proposition of the object at which $w$ is, is impossible at $v$, and (ii) from $v$ one sees a world at which $p$ is false and from which one sees a world at which $p$ is true. (The model need not be an action model.) Where entities are compared up to a filter or on trees, worlds are counted as they count for necessity: a set of arrows that necessity disregards is left out. In a Boolean-valued model a world includes a generic filter. Here: Take $p$ to say that the number of letters over a fixed point $b_0$ used at the root is even. After one more the truth that there had been no more than there were is lost for good, and after another $p$ is true again. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.
- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, countable joins and return forests with exits, 25 December 2026.
- **Codex via Kodsi, 30 Dec** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, applications to the two exit versions, 30 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/return-forest.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
