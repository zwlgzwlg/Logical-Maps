# A Cantor family of retractions

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **Atoms are strong atoms.** At each relational type, every atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **□Rigid Comprehension.** Necessarily, every relation, including a proposition, is coextensive with a rigid one.
- **□Rigid Power.** Necessarily, if a relation is rigid, so is the property of being a rigid relation that entails it.
- **Axiom of Infinity (type t).** There are not finitely many propositions. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **Infinity Schema (type t).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **□Actuality.** Necessarily, there is a true proposition that entails every true proposition.
- **Truths are ND-necessary.** Every truth is ND-necessary, that is, necessary under the distinctness-preserving modality.
- **Vanishing Actuality.** There is an actual-world proposition that is, necessarily, impossible if false: a true proposition that entails every true proposition and that is true at every world from which it is possible.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **Strong Actuality.** There is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **□Strong Actuality.** Necessarily, there is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **□Truths are two-hat necessary.** Necessarily, every truth is two-hat necessary. In C this is the identity $\hat{\hat\Box}=\lambda p\, .\,p$.
- **¬ □5-necessities are ND-necessary.** Necessarily, whatever is 5-necessary is ND-necessary. In C this is the identity $\Box_5=\Box_{\ne}$.
- **¬ Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **¬ □Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.
- **¬ .3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ □.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ □.2.** Necessarily, whatever is possibly necessary is necessarily possible.
- **¬ B for pure sentences.** The B instance for every closed sentence in the pure language.
- **¬ □Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.
- **¬ Grz.** The Grzegorczyk axiom: every truth could be true and necessarily impossible if false.
- **¬ Irrecoverability.** Every truth could be true in such a way that, once it has been given up, it can be regained only at worlds from which everything now true is still possible.
- **¬ Relational Choice.** Every serial binary relation has a functional subrelation.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **¬ □McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.

## Definition

The objects are $R$, $r$ and $s$. There are arrows $h:r\to s$ and $j:s\to r$ with $j\circ h=1_r$, and for each point $c$ of Cantor space an arrow $k_c:R\to r$. There are no arrows into $R$ except its identity. There is one individual, and the domains at $r$ and $s$ are full, hence finite at each type. An intension at $R$ is admitted when its transport along $k_c$ is a locally constant function of $c$ and its actual extension satisfies a support condition. The condition uses the homeomorphisms of Cantor space, which act on entities of $R$ by permuting the points $c$: for some partition of Cantor space into finitely many clopen cells, every homeomorphism that maps each cell to itself must map the actual extension to itself. Evaluation is at $1_R$. Relational constants denote the intension that is true everywhere.

*A member of the group Split returns, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Atoms are strong atoms, □Rigid Comprehension. Fails □5-necessities are ND-necessary.

The construction verifies Atoms are strong atoms, □Rigid Comprehension. It refutes □5-necessities are ND-necessary.

*Write-up: [overlapping-block-maps](overlapping-block-maps.html). Address: `cantor-family-of-retractions#construction`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds □Rigid Power.

*Write-up: [proof-cantor-family-of-retractions](proof-cantor-family-of-retractions.html). By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-31.*

### Fails Analytic Necessitism.

Let $V$ be the object of the condition, with finitely many entities of every type, and let a real number structure exist at the evaluation point. It is possible, so the antecedent of Analytic Necessitism holds. Any structure that is necessarily a real number structure would be one at the worlds into $V$, where every type is finite, but a real number structure has infinitely many numbers. So the consequent fails.

*General argument `arguments/analytic-necessitism-finite-object`. It requires that Some object reachable from the evaluation point has finitely many entities of every type, and there is a real number structure at the evaluation point. Here: The domains at $r$ are full, there are finitely many arrows out of $r$ and $s$, and there is one individual; so $r$ has finitely many entities of every type. There is a real number structure at $R$, since the continuum many entities given for full-continuum-everywhere can serve as its numbers and reals, every relation among them being admitted. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, auditing the withdrawn arguments for the failure of Analytic Necessitism, 2026-10-29.*

*Revised 2026-11-26 by Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell:* Reworded for real number structures as numbers and reals with a membership relation (Background, Analysis), in place of complete ordered fields. The verdict is unchanged.

### Holds Analytic Necessitism.

*Withdrawn 2026-12-12 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, after the report of a subagent (M6): Analytic Necessitism and its second-order form are schemas, one sentence for each type $\sigma$, and hold only if every instance does. The argument builds a rigid real number structure at the type $\tau$ of the condition alone, so it proves only that instance. The instances at other types are not settled by it, and at the base types they can fail: in a one-object model the only propositions fixed by every arrow are $\bot$ and $\top$, so constant intensions cannot carry a rigid continuum at type $t$, and where arrows collapse individuals none is possible at type $e$ (as in the graded-maps models, whose own argument refutes the instance at $e$ and so conflicted with this one). The construction is kept: it still gives the instance at its type, and with it, by categoricity across types ([[real-structures-isomorphic]]), the necessity of every (second-order) analytical sentence at every type, which other arguments already record.*

Let $v$ be the evaluation object and $\tau$ and the $Y_A$ as in the condition: codomain-only intensions in the domain, continuum many and pairwise distinct at every reachable object, whose transport along an arrow into an object is the like intension there; and for any set $T$ of tuples of them the codomain- only intension with value $T$ at an object is in the domain. Carry the natural numbers and the sets of natural numbers onto the $Y_A$ at $v$ and take as numbers, successor, reals and membership the codomain-only intensions with the corresponding values at each object. Along every arrow the structure goes to an isomorphic one at the target, which is a real number structure there, every set of its numbers being the set of members of one of its reals. So the structure is rigid, with necessarily distinct numbers and reals, and necessarily a real number structure: the consequent of Analytic Necessitism holds, and so does the principle. (The withdrawn analytic- necessitism-exact-collapses-symmetric built such a structure for its antecedent.)

*General argument `arguments/analytic-necessitism-full-continuum`. It requires that At every object $v$ reachable from the evaluation point, either every type has finitely many entities at $v$, or there is a set $D$ of continuum many entities of one type at $v$ such that, for each $k\ge1$, every set of $k$-tuples from $D$ is the extension at $v$ of an entity in the domain there. Here: $r$ and $s$ have finitely many entities of every type. At $R$, for each $n\ge1$ divide Cantor space into $n$ clopen cells, and let $E_n$ be the property of propositions whose actual extension consists of the $n$ propositions true at just the $k_c$ with $c$ in one of the cells, and whose transports are empty. The homeomorphisms do not change the size of an actual extension, so different $E_n$ are never exchanged. For each set $A$ of positive integers let $D_A$, of type $(tt)t$, have as its actual extension all the images of the $E_n$ with $n\in A$ under homeomorphisms, and have empty transports. The $D_A$ are continuum many, and each is fixed by every homeomorphism; so any set of tuples of them is fixed too, and is the actual extension of an admitted entity. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, auditing the withdrawn arguments for the failure of Analytic Necessitism, 2026-10-29.*

*Revised 2026-11-26 by Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell:* Reworded for real number structures as numbers and reals with a membership relation (Background, Analysis), in place of complete ordered fields. The verdict is unchanged.

### Holds Axiom of Infinity (type t), Infinity Schema (type t).

The Infinity schema at type $t$ holds, since for each $n$ there are $n$ different propositions at the evaluation object and identity is literal there. For the Axiom, let $\Phi$ be the entity of type $(tt)t$ whose actual extension is the set of properties with finite actual extension. The domains contain what closed terms with parameters define, so there is an entity $W:=\lambda Y\, .\,\forall X\, .\,YX\to\Phi X$, true of exactly the properties of properties that hold only of properties with finite actual extension. $W$ holds of $\mathbf 0_t$. If $W$ holds of $Y$ and $\operatorname{Suc}_tY$ holds of $X$, then for some $y$ that has $X$ the property $\lambda u\, .\,Xu\land u\ne y$ has $Y$, so its actual extension is finite; identity being literal, that of $X$ has just one member more; so $W$ holds of $\operatorname{Suc}_tY$. Hence $W$ holds of every finite cardinality, and none holds of $\lambda u\, .\,\top$, whose actual extension is infinite. Only the evaluation object is considered, so it does not matter how necessity is evaluated.

*General argument `arguments/axiom-of-infinity-infinitely-many-actual-propositions`. It requires that For $\sigma=e$ and $\sigma=t$, identity at type $\sigma$ is literal at the evaluation object, and some entity of type $(\sigma t)t$ there has as its actual extension exactly the entities of type $\sigma t$ there whose actual extensions are finite: as when every set of tuples is an actual extension at the evaluation object, or every set of tuples with a support of the kind the model requires, finiteness being preserved by every symmetry. This is finite-extension-properties-everywhere at the evaluation object alone, and it does not matter whether the model is literally an action model. Here: Identity is literal at $R$. The set of properties of propositions (or individuals) with finite actual extension is fixed by every homeomorphism, and the entity that has it as actual extension and is empty elsewhere is admitted. It requires that There are infinitely many propositions at the evaluation world. Here: At $R$, for each clopen set $K$ the proposition true at just the arrows $k_c$ with $c\in K$. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails □Potential Infinity (type t).

As for individuals (the argument boundedly-many-individuals-somewhere), at type $t$. With $v$ and $n$ as the condition says, the numeral $\operatorname{Suc}^{n+1}_t\mathbf 0_t$ is a finite cardinality at $v$ and holds of no property of propositions at the identity arrow of any object reachable from $v$, so Potential Infinity (type $t$) fails at the identity arrow of $v$, and at the arrow into $v$; its necessitation fails at the evaluation point. No choice is used.

*General argument `arguments/boundedly-many-propositions-somewhere`. It requires that There are an object $v$ reachable from the evaluation point and a natural number $n$ such that every object reachable from $v$ has at most $n$ propositions. Here: There are two arrows out of $r$ and three out of $s$, so $r$ has four propositions and $s$ has eight, and only these two objects can be reached from them. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails .3.

Let $h\in p\setminus q$ and $h^{\prime}\in q\setminus p$. Since $p$ is persistent, every world after $h$ is in $p$, so $\Box p\land\neg q$ holds at $h$; symmetrically $\Box q\land\neg p$ holds at $h^{\prime}$. So $\Diamond(\Box p\land\neg q)\land\Diamond(\Box q\land\neg p)$ holds at the evaluation point, against .3. This is incomparable-dot-three without fullness: in a full model the sets of worlds after two incomparable arrows are such propositions, and in a restricted model it is enough that some persistent propositions cross, such as the sets of arrows identifying two given points.

*General argument `arguments/crossing-persistent-dot-three`. It requires that Two propositions $p,q$ at the evaluation object are persistent, $h\in p$ implying $m\circ h\in p$ for every arrow $m$ out of the target of $h$ (and likewise for $q$), and neither includes the other. Here: At $R$, for a nonempty clopen set $K$ with nonempty complement, the arrows that follow some $k_c$ with $c\in K$, and those that follow some $k_c$ with $c\notin K$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □.3.

The argument crossing-persistent-dot-three at the identity of that object refutes .3 there; an arrow into it is a world at which .3 fails.

*General argument `arguments/crossing-persistent-necessary-dot-three`. It requires that At some object reachable from the evaluation point, two persistent propositions neither of which includes the other, as in crossing-persistent-propositions. Here: At $R$, for a nonempty clopen set $K$ with nonempty complement, the arrows that follow some $k_c$ with $c\in K$, and those that follow some $k_c$ with $c\notin K$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails .2.

At a world $h$ in $p$ every later world is in $p$, so $\Box p$ holds there; at a world $h^{\prime}$ in $q$ every later world is in $q$ and so outside $p$, so $\Box\neg p$ holds there. So $\Diamond\Box p\land\Diamond\Box\neg p$ holds at the evaluation point, against .2. This is undirected-dot-two without fullness: in a full model the sets of worlds after two arrows with no common later world are such propositions.

*General argument `arguments/disjoint-persistent-dot-two`. It requires that Two nonempty propositions $p,q$ at the evaluation object are disjoint and persistent: $h\in p$ implies $m\circ h\in p$ for every arrow $m$ out of the target of $h$, and likewise for $q$. Here: At $R$, for a nonempty clopen set $K$ with nonempty complement, the arrows that follow some $k_c$ with $c\in K$, and those that follow some $k_c$ with $c\notin K$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □.2.

The argument disjoint-persistent-dot-two at the identity of that object refutes .2 there; an arrow into it is a world at which .2 fails.

*General argument `arguments/disjoint-persistent-necessary-dot-two`. It requires that At some object reachable from the evaluation point, two nonempty disjoint persistent propositions, as in disjoint-persistent-propositions. Here: At $R$, for a nonempty clopen set $K$ with nonempty complement, the arrows that follow some $k_c$ with $c\in K$, and those that follow some $k_c$ with $c\notin K$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails B for pure sentences.

The pure sentence $\exists p_1\ldots p_n\bigwedge_{i<j}p_i\ne p_j$ is true at the evaluation object and false at the world $V$ after it and at every world after $V$; so $\Diamond$ of it is false at $V$, and $\Box\Diamond$ of it false at the evaluation object. (The chain's own argument of 25 September, stated once.)

*General argument `arguments/fewer-propositions-after`. It requires that For some $n$, the evaluation object has $n$ distinct propositions, while some world after it, and every world after that one, has fewer. Here: $R$ has infinitely many propositions. $r$ has four and $s$ has eight, and only these two objects can be reached from $r$. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-06.*

### Fails □Axiom of Infinity (type t).

As for individuals (finitely-many-individuals-somewhere), at type $t$: at the identity arrow of a reachable object with $n$ propositions the Infinity schema at type $t$ fails, and so does the Axiom of Infinity at type $t$, which implies it in C (axiom-of-infinity-t-implies-infinity-t); so its necessitation fails at the evaluation point.

*General argument `arguments/finitely-many-propositions-somewhere`. It requires that Some object reachable from the evaluation point has finitely many propositions. Here: There are two arrows out of $r$ and three out of $s$, so $r$ has four propositions and $s$ has eight, and only these two objects can be reached from them. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Holds □Actuality.

At the evaluation object, and at the target $V$ of any arrow out of it, the proposition $\{1_V\}$ is in the domain. It is true, and every proposition true at $1_V$ contains $1_V$, so it entails every truth. So Actuality holds at every such object, and is necessary.

*General argument `arguments/identity-singletons-actuality`. It requires that At the evaluation object, and at the target of every arrow out of it, the singleton of the identity arrow is in the domain. Here: $\{1_R\}$ is fixed by all the homeomorphisms and has the transport $\bot$ along every $k_c$; the domains at $r$ and $s$ are full. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Infinity Schema (type e), Axiom of Infinity (type e).

Let there be $n$ individuals at the evaluation object. The instance of the Infinity schema at type $e$ that asks for $n+1$ individuals, any two of them distinct, is false there: an individual is identical to itself, so individuals that are distinct in the sense of the object language are different members of the domain. The Axiom of Infinity at type $e$ implies every instance of the schema in C ([[axiom-of-infinity-e-implies-infinity-e]]), so it is false too. Nothing is assumed about the relational domains or about later objects, where there may be infinitely many individuals.

*General argument `arguments/infinity-fails-with-finitely-many-actual-individuals`. It requires that There are finitely many individuals at the evaluation object. (Later objects may have more.) Here: There is one individual. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Mathematical Possibilism.

Suppose there are $m$ propositional atoms at the evaluation object, and let $k=m+1$. First, there are $k$ closed terms of one type that denote different entities there: start from $\bot$ and $\top$, and pass from a list $c_1,\dots,c_j$ of a type $\tau$ to the $2^j$ terms $\lambda x^\tau\, .\,x=c_{i_1}\lor\dots\lor x=c_{i_l}$, whose actual extensions are all different; repeat until there are at least $k$. One step more gives a list $B$ of $2^k$ terms of one type with exactly the subsets of a set of $k$ entities as their actual extensions. The property of being one of these $2^k$ entities, ordered by inclusion of actual extensions, is a complete Boolean algebra with $k$ atoms: every subfamily is finite, and its union is on the list. It is small in the sense of the principle, since a power-closed subcollection strictly larger than the ordinal benchmark would be nonempty and finite, and a nonempty finite collection $Y$ is not power-closed: a part of $Y$ with one member fewer has at least as many subcollections as $Y$ has members, too many for a proper part of $Y$ to code. Mathematical Possibilism then gives a proposition $p$ such that the propositions entailing $p$, ordered by entailment, are isomorphic to this algebra. So there are $k$ atoms among the propositions entailing $p$. Each is an atom outright, since whatever entails it entails $p$. That makes more than $m$ propositional atoms, a contradiction. The number $m$ is a number of the metatheory and all the terms are closed, so nothing is assumed about the domains.

*Write-up: [finite-scalar-atoms-exclude-mathematical-possibilism](finite-scalar-atoms-exclude-mathematical-possibilism.html). General argument `arguments/mathematical-possibilism-finitely-many-atoms`. It requires that There are finitely many propositional atoms at the evaluation object: propositions $p$ other than $\bot$ that are entailed by no proposition except $p$ and $\bot$. Here: There is one, true at $1_R$ alone. A proposition true elsewhere is true at $g\circ k_c$, for some arrow $g$ out of $r$ and all $c$ in some nonempty clopen set, and is entailed by the proposition true at $g\circ k_c$ for $c$ in a smaller clopen set. By OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Truths are ND-necessary, Vanishing Actuality.

Let $a$ be the proposition of the condition. It is true and entails every truth. No world outside $a$ sees a world in $a$, so $\Box(\Diamond a\to a)$. That is Vanishing Actuality. If $p$ is true, $a$ entails $p$, so $\Box(\Diamond a\to p)$, and $a$ witnesses that $p$ is ND-necessary.

*General argument `arguments/nd-necessity-isolated-actual-world`. It requires that The actual-world proposition $a$ is in the domain and entails every truth, and no world outside $a$ sees a world in $a$. Here: $\{1_R\}$ is admitted, and no arrow leads back to $R$. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr; clause for Vanishing Actuality, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-09-23.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The finite-support, symmetric and full action models' copies (eight records) stated once for the topic; what varied, why no world outside the actual world sees back into it, is each record's reason for meeting actual-world-isolated.

*Revised 2026-12-26 by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr:* Clause for Vanishing Actuality added, and the proof stated so as to give both. The Lean proof covers only the first clause.

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: By construction. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: By construction. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the universal relation of its type, which is the top element. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Grz.

$p$ is true at the evaluation point, and at every $p$-world it can be lost and then regained, so $\Box(\neg p\to\Box\neg p)$ fails at every $p$-world and Grz fails for $p$. This is the self-recurrence form of Grz, read off a single proposition.

*General argument `arguments/recurrent-proposition-grz`. It requires that Some proposition $p$ at the evaluation object contains the identity and recurs: after every arrow in $p$ there are a later arrow outside $p$ and a later arrow in $p$ after that. Here: At $R$, true at $1_R$ and at all arrows into $r$: from any of these one can go to $s$, and from there by $j$ to $r$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails Irrecoverability.

Irrecoverability says that if $p$ is true, then it is possible that $p$ is true and that every truth $q$ is such that, necessarily, if $p$ has become false then necessarily, if $p$ is true again, $q$ is still possible. Let $w$ be the evaluation point or any world seen from it at which $p$ is true, and let $v$ be as in the condition, and $q$ the proposition true at $w$ and impossible at $v$. From $v$ one sees a world at which $p$ is false, and from this a world at which $p$ is true. At the latter $q$ is not possible, since it is impossible at $v$. So at $w$ the truth $q$ is a counterexample to the generalization. As $w$ was any such world, Irrecoverability fails for $p$.

*General argument `arguments/regained-truth-irrecoverability`. It requires that Some proposition $p$ of the evaluation object is true there, and the following holds of the evaluation point and of every world $w$ seen from it at which $p$ is true. From $w$ one sees a world $v$ such that (i) some proposition true at $w$, which may be any proposition of the object at which $w$ is, is impossible at $v$, and (ii) from $v$ one sees a world at which $p$ is false and from which one sees a world at which $p$ is true. (The model need not be an action model.) Where entities are compared up to a filter or on trees, worlds are counted as they count for necessity: a set of arrows that necessity disregards is left out. In a Boolean-valued model a world includes a generic filter. Here: Take $p$ to be true at $R$ and at the worlds at $s$, and false at those at $r$. From $R$ or from a world at $s$ go to $r$: $p$ is false there, the truth that holds only at the world just left is lost for good, and $h$ leads to $s$, where $p$ is true again. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Relational Choice.

Suppose $S$ is a functional subrelation of $U$ at the evaluation object. Take the $x$ that the condition gives for $S$. Since $S$ is functional, it relates $x$ to exactly one $y$, and $U$ relates $x$ to $y$, as $S$ is a subrelation of $U$. Let $\pi$ be the permutation given for this $y$. It preserves the extension of $S$ and fixes $x$, so $S$ also relates $x$ to $\pi y$, and $\pi y\ne y$. So $S$ is not functional. But $U$ is serial, so Relational Choice fails at the evaluation object for $U$. In the first usual case, $U$ is $\lambda Xy\, .\,Xy\lor\neg\exists z\, .\,Xz$, a closed term, and $x$ is defined from $a$ and $b$, so both are in the domains of any model; $\pi$ comes from a symmetry of the model and exchanges $a$ and $b$, and so fixes $x$.

*General argument `arguments/relational-choice-movable-outputs`. It requires that There is an entity $U$ of some type $\sigma\tau t$ at the evaluation object that relates everything there to something, such that for every entity $S$ of that type some $x$ of type $\sigma$ has the following property: each $y$ to which $U$ relates $x$ is sent to something else by some permutation $\pi$ of the domains that fixes $x$ and preserves the extension of $S$ there. (Two usual cases. If two distinct entities $a$ and $b$ of one type are exchanged by a symmetry of the model (an arrow, or a member of an external group) that preserves the extension of $S$, let $U$ relate a property $X$ to its instances, or to everything if it has none, and let $x$ be $\lambda z(z=a\lor z=b)$, which such a symmetry fixes because it is defined from $a$ and $b$ symmetrically. And if $S$ is always fixed by the symmetries that fix some small set, it is enough that some $\pi$ among these fixes $x$ and moves $y$.) Here: The extension of $S$ is fixed by the homeomorphisms that map each cell of some finite clopen partition to itself. Divide a cell into two clopen parts and exchange them by a homeomorphism: this moves the proposition that is false at $1_R$ and is true, along $k_c$, just when $c$ is in the first part, to the same proposition for the second part. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, after Cian Dorr’s observation that a choice over the individuals cannot be finitely pinned down; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Necessity of Second-Order Analysis.

Let $v$ be reachable from the evaluation point. If every type is finite at $v$ there is no real number structure there, a real number structure having the infinitely many distinct numbers $0$, its successor, and so on. Otherwise let $D$ be as in the condition. Carry the natural numbers and the sets of natural numbers into $D$ by an injection: the numbers, zero, successor, reals and membership are sets of tuples from $D$, so extensions at $v$ of entities there, which form a real number structure $\mathfrak R^*$ at $v$, its fullness and the leastness of its numbers being tested against properties whose extensions among its numbers are all the sets of them. Its second-order quantifiers, applied to tuples from $D$, range over all relations on $D$, so for each second-order analytical sentence $A$, $A(\mathfrak R^*)$ holds at $v$ iff $A$ is true of the natural numbers with all their sets under full semantics. Any real number structure $\mathfrak R$ at $v$, of any type, is isomorphic to $\mathfrak R^*$ by relations in the domain there (Background, [[real-structures-isomorphic]], a theorem of C), and $A(\mathfrak R)\leftrightarrow A(\mathfrak R^*)$ is a theorem of C given such an isomorphism, relations on the one structure being carried to the other by comprehension. So at every reachable object every real number structure satisfies exactly the second-order analytical sentences true of the natural numbers with all their sets, and each instance $\Box\forall\mathfrak R\,.\,\operatorname{Real}_\sigma(\mathfrak R) \to A(\mathfrak R)$ or $\Box\forall\mathfrak R\,.\,\operatorname{Real}_\sigma(\mathfrak R)\to\neg A(\mathfrak R)$ of the Necessity of Second-Order Analysis holds, with the Necessity of Analysis and the Non-contingency of the Continuum Hypothesis. The choice of the injection needs no choice principle, $D$ having the cardinality of the continuum.

*General argument `arguments/second-order-analysis-full-continuum`. It requires that At every object $v$ reachable from the evaluation point, either every type has finitely many entities at $v$, or there is a set $D$ of continuum many entities of one type at $v$ such that, for each $k\ge1$, every set of $k$-tuples from $D$ is the extension at $v$ of an entity in the domain there. Here: $r$ and $s$ have finitely many entities of every type. At $R$, for each $n\ge1$ divide Cantor space into $n$ clopen cells, and let $E_n$ be the property of propositions whose actual extension consists of the $n$ propositions true at just the $k_c$ with $c$ in one of the cells, and whose transports are empty. The homeomorphisms do not change the size of an actual extension, so different $E_n$ are never exchanged. For each set $A$ of positive integers let $D_A$, of type $(tt)t$, have as its actual extension all the images of the $E_n$ with $n\in A$ under homeomorphisms, and have empty transports. The $D_A$ are continuum many, and each is fixed by every homeomorphism; so any set of tuples of them is fixed too, and is the actual extension of an admitted entity. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-25.*

*Revised 2026-11-26 by Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell:* Reworded for real number structures as numbers and reals with a membership relation (Background, Analysis), in place of complete ordered fields. The verdict is unchanged.

### Fails McKinsey.

Every world sees a $p$-world and a $\neg p$-world, so $\Box\Diamond p\land\Box\Diamond\neg p$ holds, against McKinsey. This is split-by-a-point-mckinsey for a split proposition of any kind.

*General argument `arguments/split-proposition-mckinsey`. It requires that Some proposition $p$ at the evaluation object is split: after every arrow out of the evaluation object there are a later arrow in $p$ and a later arrow outside it. Here: At $R$, true at all arrows into $r$: after any arrow one can go to $r$, and then to $s$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □McKinsey.

The argument split-proposition-mckinsey at the identity of that object refutes McKinsey there; an arrow into it is a world at which McKinsey fails.

*General argument `arguments/split-proposition-necessary-mckinsey`. It requires that At some object reachable from the evaluation point, some proposition is split, as in split-proposition. Here: At $R$, true at all arrows into $r$: after any arrow one can go to $r$, and then to $s$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds Strong Actuality, □Strong Actuality.

Let $V$ be the evaluation object or the target of an arrow out of it, and $w:=\{1_V\}$, in the domain at $V$. It is true at $1_V$. Under an arrow $f$ out of $V$ it becomes $\{k : k\circ f=1_V\}$, the set of retractions of $f$, which has at most one member and so lies below $q$ or below $\neg q$ for every proposition $q$ at $f$'s target. So Strong Actuality holds at $1_V$. A closed sentence holds at an arrow iff it holds at the identity of the arrow's target, so Strong Actuality holds at every world after the evaluation point, and □Strong Actuality holds there.

*General argument `arguments/strong-actuality-unique-retractions`. It requires that At the evaluation object, and at the target of every arrow out of it, the singleton of the identity arrow is in the domain. Here: $\{1_R\}$ is fixed by all the homeomorphisms and has the transport $\bot$ along every $k_c$; the domains at $r$ and $s$ are full. It requires that At the evaluation object, and at the target of every arrow out of it, every arrow out of that object has at most one retraction. Here: No arrow leads back to $R$. The left inverse of $h$ is $j$, the only arrow from $s$ to $r$, and $j$ and $h\circ j$ have none. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-06.*

### Holds □Truths are two-hat necessary.

Let $V$ be the evaluation object or the target of an arrow out of it, let $p$ be true at $1_V$, and let $w:=\{1_V\}$, which is in the domain, is true and entails $p$. Let $h\neq1_V$ be an arrow from $V$ to $U$. The proposition $v:=\{1_U\}$ is true at $h$. Suppose that at some later arrow $k\circ h$ the proposition $w$ is true and $v$ is possible. Then $k\circ h=1_V$, and some $l$ has $l\circ k=1_U$. So $k$ has a right inverse $h$ and a left inverse $l$; these are therefore equal, and $h$ is invertible, contrary to the condition. So at $h$ it is necessary that if $v$ is possible, $w$ is false: at $h$, $\neg w$ is ND-necessary, that is, $w$ is not ND-possible. Hence $w$ is ND-possible only at $1_V$, where $p$ is true, and $w$ witnesses that $p$ is two-hat necessary. So at each such object every truth is two-hat necessary.

*General argument `arguments/two-hat-necessity-trivial-isomorphisms`. It requires that At the evaluation object, and at the target of every arrow out of it, the singleton of the identity arrow is in the domain. Here: $\{1_R\}$ is fixed by all the homeomorphisms and has the transport $\bot$ along every $k_c$; the domains at $r$ and $s$ are full. It requires that Out of every object reachable from the evaluation point, the identity is the only invertible arrow. Here: $j\circ h=1_r$, but $h\circ j\neq1_s$, and nothing leads back to $R$. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Separating 5-necessity, two hats and distinctness-preserving necessity, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/cantor-family-of-retractions.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
