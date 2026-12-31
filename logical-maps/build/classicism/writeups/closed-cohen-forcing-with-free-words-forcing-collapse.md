# Homogeneous forcing with free words and countable conditions [before the first collapse]

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, 27 November 2026; recorded by OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, 27 November 2026; checked by Two further GPT-6 researchers independently checked the forced profiles, signature witnesses and rigid direct images..</p>

## Package

- **Possibly Witnessed Possibility.** For pure formulas P with free variables among a finite tuple x and distinct matching constants c, a possible witness to P entails that P at those constants is possible. Equivalently, P necessary at the constants is necessary universally.
- **Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **□Vanishing Actuality.** Necessarily, there is an actual-world proposition that is, necessarily, impossible if false.
- **□Truths are ND-necessary.** Necessarily, every truth is ND-necessary. In C this is the identity $\Box_{\ne}=\lambda p\, .\,p$.
- **¬ Non-contingency of the Continuum Hypothesis.** Either necessarily every real number structure satisfies the continuum hypothesis, or necessarily every real number structure falsifies it: that every subproperty of the continuum either injects into the natural numbers or is in bijection with the continuum. One sentence for each type $\sigma$.
- **¬ Rigid Power.** If a relation is rigid, so is the property of being a rigid relation that entails it.
- **¬ Weakly Rigid Power.** If a relation is weakly rigid, so is the property of being a weakly rigid relation that entails it.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.
- **¬ .3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ □.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ □.2.** Necessarily, whatever is possibly necessary is necessarily possible.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **¬ □McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.

## Definition

Let $Q$ consist of the countable partial functions from $\omega_1$ to the ordinal $\kappa$, where $\kappa=\aleph_2$ is the size of the continuum in the universe of the base object; $\kappa$ stays the same at every step. Start at the base object, before any forcing step. The constants of Σ denote possible witnesses pasted on disjoint cylinders of ordinary letters, where the path to a witness may include the forcing letter. Each object is a countable set universe. The arrows are [[words-and-coefficients|words]] in three letters: from each object two ordinary letters preserve the current universe and a forcing letter takes it to any further generic extension. A relation has an independent name for its extension at each finite word, using one forcing factor for each forcing letter. Individuals form a singleton.

*A member of the group Homogeneous forcing with free words, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Possibly Witnessed Possibility. Fails Non-contingency of the Continuum Hypothesis.

The fixed ordinal is the initial continuum. The first generic function maps the first uncountable ordinal onto it without adding a real. To name a tuple first available after forcing, lift it along the witnessing path before pasting the constants on disjoint ordinary cylinders.

*Write-up: [free-words-before-collapse](free-words-before-collapse.html). Address: `closed-cohen-forcing-with-free-words-forcing-collapse#before-collapse`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Fails Rigid Power, Weakly Rigid Power, Infinity Schema (type e).

A new subset of separated labels also gives a rigid subrelation outside the exact image of the old family of all rigid subrelations. The individual carrier always has one member.

*Write-up: [homogeneous-forcing-with-free-words](homogeneous-forcing-with-free-words.html). From the group *Homogeneous forcing with free words*, shared argument `homogeneous-forcing-with-free-words#rigid-power-and-singleton`. By OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, 2026-11-27.*

*Revised 2026-12-01 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr:* The common last two sentences of the members' arguments continuum-and-power, with the verdicts they support; the rest of each is closed-continuum or finite-continuum.

### Holds Analytic Necessitism. Fails Second-Order Analytic Necessitism.

No new subsets of the numbers appear, so rigid continuum labels continue to represent every real. The forcing adds a subset of an omega-one sequence of real labels. No rigid represented power can have a ground member with this new trace.

*Write-up: [homogeneous-forcing-with-free-words](homogeneous-forcing-with-free-words.html). From the group *Homogeneous forcing with free words*, shared argument `homogeneous-forcing-with-free-words#closed-continuum`. By OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, 2026-11-27.*

*Revised 2026-12-01 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr:* The first part of closed-cohen-forcing-with-free-words's argument continuum-and-power.

### Holds □Vanishing Actuality, □Truths are ND-necessary.

At each object in question let $a$ be the proposition of the condition. It is true there and entails every truth. No world outside $a$ sees a world in $a$, so $\Box(\Diamond a\to a)$. That is Vanishing Actuality. If $p$ is true there, $a$ entails $p$, so $\Box(\Diamond a\to p)$, and $a$ witnesses that $p$ is ND-necessary. As this is so at the evaluation object and at the target of every arrow out of it, both principles are necessary.

*General argument `arguments/actual-world-isolated-everywhere`. It requires that At the evaluation object, and at the target of every arrow out of it, some proposition $a$ in the domain is true and entails every truth there, and no world outside $a$ sees a world in $a$: once false, $a$ is false for good. (So it is when the proposition true at the identity alone is in the domain and no arrow but the identity has a left inverse.) In a model that is not literally an action model, the last clause says that, necessarily, $a$ is impossible if false; in a Boolean-valued model, that these claims have value one. Where a model is obtained by compactness, this is asked of the models it is obtained from: no constant of Σ occurs in the principles concerned. Here: A relation has an independent name for its extension at each word, so the proposition true at the empty word alone is available after any history, and a nonempty word cannot be continued to the empty one. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, and GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails .3.

Let $h\in p\setminus q$ and $h^{\prime}\in q\setminus p$. Since $p$ is persistent, every world after $h$ is in $p$, so $\Box p\land\neg q$ holds at $h$; symmetrically $\Box q\land\neg p$ holds at $h^{\prime}$. So $\Diamond(\Box p\land\neg q)\land\Diamond(\Box q\land\neg p)$ holds at the evaluation point, against .3. This is incomparable-dot-three without fullness: in a full model the sets of worlds after two incomparable arrows are such propositions, and in a restricted model it is enough that some persistent propositions cross, such as the sets of arrows identifying two given points.

*General argument `arguments/crossing-persistent-dot-three`. It requires that Two propositions $p,q$ at the evaluation object are persistent, $h\in p$ implying $m\circ h\in p$ for every arrow $m$ out of the target of $h$ (and likewise for $q$), and neither includes the other. Here: The two propositions of disjoint-persistent-propositions. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □.3.

The argument crossing-persistent-dot-three at the identity of that object refutes .3 there; an arrow into it is a world at which .3 fails.

*General argument `arguments/crossing-persistent-necessary-dot-three`. It requires that At some object reachable from the evaluation point, two persistent propositions neither of which includes the other, as in crossing-persistent-propositions. Here: At the evaluation object, as in crossing-persistent-propositions. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails .2.

At a world $h$ in $p$ every later world is in $p$, so $\Box p$ holds there; at a world $h^{\prime}$ in $q$ every later world is in $q$ and so outside $p$, so $\Box\neg p$ holds there. So $\Diamond\Box p\land\Diamond\Box\neg p$ holds at the evaluation point, against .2. This is undirected-dot-two without fullness: in a full model the sets of worlds after two arrows with no common later world are such propositions.

*General argument `arguments/disjoint-persistent-dot-two`. It requires that Two nonempty propositions $p,q$ at the evaluation object are disjoint and persistent: $h\in p$ implies $m\circ h\in p$ for every arrow $m$ out of the target of $h$, and likewise for $q$. Here: For the two ordinary letters $a,b$, the propositions, given at each word by a name for truth or falsity, true at the arrows whose word ends in $a$, and in $b$; a later arrow's word ends in the same letter. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □.2.

The argument disjoint-persistent-dot-two at the identity of that object refutes .2 there; an arrow into it is a world at which .2 fails.

*General argument `arguments/disjoint-persistent-necessary-dot-two`. It requires that At some object reachable from the evaluation point, two nonempty disjoint persistent propositions, as in disjoint-persistent-propositions. Here: At the evaluation object, as in disjoint-persistent-propositions. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is a single individual at every object. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is a single individual at every object. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails McKinsey.

Every world sees a $p$-world and a $\neg p$-world, so $\Box\Diamond p\land\Box\Diamond\neg p$ holds, against McKinsey. This is split-by-a-point-mckinsey for a split proposition of any kind.

*General argument `arguments/split-proposition-mckinsey`. It requires that Some proposition $p$ at the evaluation object is split: after every arrow out of the evaluation object there are a later arrow in $p$ and a later arrow outside it. Here: The propositions, given at each word by a name for truth or falsity, true at the arrows whose word has even length: a later arrow can add one letter or two. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □McKinsey.

The argument split-proposition-mckinsey at the identity of that object refutes McKinsey there; an arrow into it is a world at which McKinsey fails.

*General argument `arguments/split-proposition-necessary-mckinsey`. It requires that At some object reachable from the evaluation point, some proposition is split, as in split-proposition. Here: At the evaluation object, as in split-proposition. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*


## Sources

- **Codex via Kodsi, 27 Nov** — OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, homogeneous forcing with free words, 27 November 2026.
- **Continuum Contingency** — Neil Barton and Zachary Goodsell, Continuum Contingency, sections 5.8 and 5.9.
- **Astra via Kodsi, 26 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Naming witnesses after the collapse, 26 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/closed-cohen-forcing-with-free-words.yaml</code></p>

## Paper references

- **Formulation: Continuum Contingency.** Barton, Neil, and Zachary Goodsell. Continuum Contingency. Draft dated 14 October 2026, 47 pages. Stitches a ground model of set theory to the canonical model of a forcing extension to show that Classicism with □Rigid Comprehension, □Relational Choice and an axiom of infinity is consistent with first- and second-order continuum contingency, together with □Atomicity at type t (Theorem 21) or with Recombination (Theorem 22, which refutes Atomicity at type t, Corollary 23); formalizes the coin-toss argument (Theorem 9). Read directly on 19 October 2026; locators refer to this draft. — Sections 5.8 and 5.9, represented powers
