# Ordinal descent with one mandatory exit [collapse]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **□Atomlessness.** Necessarily, every possible proposition has a possible proposition strictly below it.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **Possibly Witnessed Possibility.** For pure formulas P with free variables among a finite tuple x and distinct matching constants c, a possible witness to P entails that P at those constants is possible. Equivalently, P necessary at the constants is necessary universally.
- **□Tame Rigidity.** Necessarily, every weakly rigid relation, including a proposition, is rigid.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **Finite Weak Inextensibility.** Every weakly inextensible relation, including a proposition, is finite.
- **Truths are ND-necessary.** Every truth is ND-necessary, that is, necessary under the distinctness-preserving modality.
- **□Atoms are self-atoms.** Necessarily, at each relational type, every atom is a self-atom: necessarily, if it is instantiated, it is an atom.
- **□Atoms are strong atoms.** Necessarily, at each relational type, every atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **□Self-atoms are atoms.** Necessarily, at each relational type, every self-atom is an atom.
- **□Self-atoms are strong atoms.** Necessarily, at each relational type, every self-atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **□5-necessities are ND-necessary.** Necessarily, whatever is 5-necessary is ND-necessary. In C this is the identity $\Box_5=\Box_{\ne}$.
- **□5-necessities are two-hat necessary.** Necessarily, whatever is 5-necessary is two-hat necessary. In C this is the identity $\Box_5=\hat{\hat\Box}$.
- **□Two-hat necessities are ND-necessary.** Necessarily, whatever is two-hat necessary is ND-necessary: the distinctness-preserving modality agrees with its hat. In C this is the identity $\hat{\hat\Box}=\Box_{\ne}$.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **¬ Grz.** The Grzegorczyk axiom: every truth could be true and necessarily impossible if false.
- **¬ □Rigid Power.** Necessarily, if a relation is rigid, so is the property of being a rigid relation that entails it.
- **¬ Countable Boolean Completeness (type t).** Every countable property of propositions has a least upper bound, where a property is countable relative to a type $\sigma$ when it injects into the finite cardinalities of properties of type $\sigma$; one instance for each $\sigma$.
- **¬ Self-Atomicity (type t).** Every possible proposition is entailed by a self-atom: a possible proposition that necessarily, if true, is an atom, that is, one that entails that it is the actual world.
- **¬ □Truths are 5-necessary.** Necessarily, every truth is 5-necessary: necessary under every S5 operator. In C this is the identity $\Box_5=\lambda p\, .\,p$.
- **¬ □Truths are two-hat necessary.** Necessarily, every truth is two-hat necessary. In C this is the identity $\hat{\hat\Box}=\lambda p\, .\,p$.
- **¬ □Truths are ND-necessary.** Necessarily, every truth is ND-necessary. In C this is the identity $\Box_{\ne}=\lambda p\, .\,p$.
- **¬ B for pure sentences.** The B instance for every closed sentence in the pure language.

## Definition

At an object of the kind called $R$ there are moves $H_{i,n}$, for a countable ordinal $i$, the *index*, and $n\in\mathbb N$, and a *reset* $J_{i,B}$ for each index $i$ and each closed sentence $B$ of the signature. An entity of relational type is given there by a table, which assigns an extension to each finite word of moves, and which is produced by a system of *states*. Each state has an extension and a countable ordinal *height*, besides any further data mentioned below. Moves of index at least the height change nothing; the others lead to a state whose height is at most their index. After $H_{i,n}$ and then $H_{k,m}$ with $k<i$, the state no longer depends on $n$.

Two tables give the same entity if they agree on a tree that at each of its words keeps, for each $i$, all but finitely many $H_{i,n}$, and keeps every reset and every arrow of any other kind described below. What is true throughout such a tree is necessary, except that exits, where there are any, impose a further condition. So a single $H_{i,n}$ acts on tables but not on entities, and this is not literally an [[action-model|action model]].

The *source* is an object of the kind $R$, like that of [[ordinal-resets]] but without markers, cuts or symmetries. The individuals are the natural numbers, fixed by every move. Any set of tuples may be the extension of a state, and each state also has an arbitrary entity of the exit model, its value at the exit; two tables that give the same entity agree in these values too. What is necessary must also be necessary at the exit from each word of the tree. The exit sends every individual to one fixed individual. Evaluation is at the source, at the empty word. Σ has one constant, of type $t$, [[gluing|glued]] so that each possible pure condition on it is realized after some reset.

The exit leads to [[finite-support-pair-injections-or-collapses]].

*A member of the group Moves that lower an ordinal, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Fails McKinsey, Grz.

The model at the exit refutes both principles ([[finite-support-permutations]] with one individual, and [[finite-support-pair-injections-or-collapses]]). If $r$ is a proposition of that model, let $p$ be true at every world of the source and have the value $r$ at the exit.

Let $r$ be necessarily possible at the exit and not possibly necessary there. Then $p$ is possible at every world of the source, and necessarily possible at the exit, so it is necessarily possible. But at a world of the source it is necessary only if $r$ is necessary at the exit, and so it is not possibly necessary. So the McKinsey axiom fails at the source.

Let $r$ be true at the exit, and let there be no world there at which $r$ is true and necessarily impossible if false. In particular it is not necessarily impossible if false when one arrives at the exit. So $p$, which is true at the source, is never true and necessarily impossible if false, at any world of the source or beyond the exit. So the Grzegorczyk axiom fails at the source.

*Address: `ordinal-portal-3-exit-collapse#carried-up-from-the-exit`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Modal Well-Ordering, □Atomlessness, Necessity of Second-Order Analysis, Possibly Witnessed Possibility.

Use ordinal descent for the common laws. The chosen exit preserves the indicated obstruction when the assignment is transported there.

*Write-up: [ordinal-descent-over-exits](ordinal-descent-over-exits.html). Address: `ordinal-portal-3-exit-collapse#shared-construction`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds □Tame Rigidity, □Axiom of Infinity (type e). Fails □Rigid Power.

At the source Tame Rigidity and Rigid Power follow from Finite Weak Inextensibility. The model at the exit satisfies □Tame Rigidity and refutes Rigid Power. Both have infinitely many individuals, and every set of tuples of entities as an actual extension at the source and at the exit, so the Axiom of Infinity (type $e$) is necessary.

*Write-up: [ordinal-descent-over-exits](ordinal-descent-over-exits.html). Address: `ordinal-portal-3-exit-collapse#case-collapse`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds Finite Weak Inextensibility.

Suppose the extension of $F$ is infinite, and let $b_0,b_1,\dots$ be distinct members of it. Choose countable ordinals $k<j$ greater than the heights of $F$ and of all the $b_n$, and use the relation that omits $b_n$ after $H_{j,n}$. After such a move $F$ still holds of $b_n$, so $F$ does not entail the relation. But a given tuple becomes $b_n$ after $H_{j,n}$ for at most one $n$, or for finitely many when there are cuts: what it becomes after a further move of index $k$ does not depend on $n$, whereas that move leaves each $b_n$ as it was. So every member of the extension of $F$ necessarily has the relation, and $F$ is not weakly inextensible.

*Write-up: [ordinal-resets](ordinal-resets.html). From the group *Moves that lower an ordinal*, shared argument `descending-ordinals#ordinal-omissions`. It requires that Evaluation is at an object of the kind $R$. For any relation $F$ and distinct tuples $b_0,b_1,\dots$ in its extension there is a relation that omits just $b_n$ after $H_{j,n}$, until the next move of lower index, for some $j$ greater than the heights of all of these, and that is full after any exit or switch. Here: By the construction. There are no markers. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Fails Countable Boolean Completeness (type t).

Let $F$ be the property whose actual extension is $\{p_0,p_1,\dots\}$. The relation given with it maps its instances one to one into the numerals, so $F$ is countable. Let $z$ be any upper bound of $F$, that is, a proposition entailed by every $p_n$, and let $r$ be a proposition compatible with $z$ and incompatible with every $p_n$. Then every $p_n$ entails $z\wedge\neg r$, which is therefore an upper bound; and $z$ does not entail it, since $z$ is compatible with $r$. So no upper bound is least.

*General argument `arguments/countable-family-without-join`. It requires that At the evaluation object there are pairwise distinct propositions $p_0,p_1,\dots$ such that every proposition there entailed by all of them is compatible with some proposition $r$ that is incompatible with each of them. Some property in the domain has $\{p_0,p_1,\dots\}$ as its actual extension, and some relation in the domain has as its actual extension a pairing of these propositions with numerals of some type, different propositions being paired with different numerals. (Where a model is obtained by compactness, this is asked of the models it is obtained from: no constant of Σ occurs in the principle.) Here: Divide the numbers $n$ of the moves $H_{0,n}$ into infinitely many infinite sets $D_0,D_1,\dots$, and let $p_k$ be true immediately after those numbered by members of $D_k$ and false elsewhere. In terms of states: the initial state of $p_k$ is false and has height $1$, so that moves of positive index change nothing; $H_{0,n}$ leads to a state of height $0$ that is true just when $n\in D_k$, and a reset of index $0$ to a false one. A proposition $z$ entailed by every $p_k$ is true after all but finitely many of those in each $D_k$; choose the least such $d_k$ in each $D_k$ and let $r$ be true immediately after those numbered $d_0,d_1,\dots$. Then $r$ is compatible with $z$, and is incompatible with $p_k$, since they overlap at one number only and tables that agree at all but finitely many numbers are identified. All these propositions are false at the exit. Any set of tuples may be the actual extension of an admitted entity here, so the property and the pairing with numerals are in the domain. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Finite Weak Inextensibility.

Let $F$ be a relation at the evaluation object $V$ whose actual extension $E$ is infinite, and take $b_n$, $h_n$ and $X$ as the condition provides. By (c) every present instance of $F$ necessarily has $X$. But after each $h_n$ something, namely the tuple $b_n$ itself (not its image), has $F$ and lacks $X$; so by (d) it is not necessary that whatever has $F$ has $X$, that is, not $F\le X$. Hence $F$ is not weakly inextensible. So a weakly inextensible relation has a finite actual extension, and is therefore [[finite-relations|finite]].

The work lies in checking (c), and it is done in one of two ways. In both, $X$ is given by a table that is full except that after $h_n$ it omits $b_n$ alone (or $b_n$ with its finitely many images under the symmetries that $X$ must respect, in which case the $b_n$ are chosen from different orbits, and 'is $b_n$' below means 'is one of those images'); and the filter makes failure after only finitely many of the $h_n$ harmless, so it is enough that a given tuple becomes $b_n$ after $h_n$ for only finitely many $n$. This is applied anew at each point where $X$ is still, or again, in its initial state, to what the tuple has become there; so finitely many moves are discarded at each such point.

*Lower priority.* Moves have a priority and a column, and a move of lower priority overrides those of higher priority. $F$ and all the $b_n$ are unchanged by moves of priority at or above some $k$, and $h_n$ is the move of priority $j>k$ and column $n$. Suppose $a$ becomes $b_n$ after $h_n$ and $b_{n'}$ after $h_{n'}$. Apply next a move of priority $k$ and column $m$. It leaves $b_n$ and $b_{n'}$ as they are, but its effect after $h_n$ is the same as after $h_{n'}$. So for almost all $m$ the results are the same, and $b_n=b_{n'}$. So $a$ meets at most one omission.

*Return.* The move $h_n$, of index $j$ above the bound of $F$, is undone by a return $R_j$ that may follow it. If $R_j$ takes the members of $E$ to infinitely many tuples, choose the $b_n$ to have different images; a tuple $a$ that becomes $b_n$ after $h_n$ is the image of $b_n$ under $R_j$, which fixes $n$. Otherwise $R_j$ takes infinitely many members of $E$ to one tuple $u$, and only $u$ can become one of them after an $h_n$; choose the $b_n$ among them so that $b_n$ is not what $u$ becomes after $h_n$. The table of $X$ omits $b_n$ just when $h_n$ is the only entrance not yet undone, letters of index above $j$ being ignored, and it is full for good after any other letter; so $X$ satisfies the restrictions on tables.

*General argument `arguments/finite-weak-inextensibility-by-fresh-moves-here`. It requires that At the evaluation object $V$, either every type has finitely many entities, or the following holds. Let $F$ be an entity of relational type at $V$ and $E$ an infinite set of members of its actual extension. Then there are distinct members $b_0,b_1,\dots$ of $E$, moves $h_0,h_1,\dots$ from $V$ to itself (each $h_n$ may be a family of moves), and an entity $X$ at $V$, such that: (a) after $h_n$, $F$ holds of $b_n$ itself; (b) after $h_n$, $X$ does not hold of $b_n$ itself; (c) $X$ necessarily holds of every tuple of $V$; (d) nothing that is false after every $h_n$ is necessary at $V$. (Since $h_n$ leads back to $V$, $b_n$ is also a tuple of the object it leads to. In (a) and (b) that tuple is meant, and not what $b_n$ becomes after $h_n$, of which $X$ does hold, by (c).) A single $h_n$ need only act on the tables that represent entities, not on the entities themselves. Where the entities at an object are those of a model of set theory, 'finite', 'infinite' and 'sequence' are understood in that model. Here: Lower priority, with $X$ omitting $b_n$ after the $n$th move of a single priority above all the bounds involved, the heights of countably many states having a countable bound; $X$ is full after a reset and top at the exit. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Truths are ND-necessary.

Let $p$ be true, and let $q$ be a true proposition that entails $p$ and that stays false once false. Wherever $q$ is possible it is true, and so $p$ is true: $\Box(\Diamond q\to p)$. So $q$ witnesses that $p$ is ND-necessary.

*General argument `arguments/lasting-guards`. It requires that Every true proposition at the evaluation object is entailed by a true proposition in the domain that, once false, is false at every later arrow. In a model that is not literally an action model, “arrow” means “world seen”, sets of worlds that necessity disregards are left out, and “false at every later arrow” means “impossible”. Here: Let $p$ be true, given by a system of states whose first state has height $\eta$. Let $q$ be given by two states, a true one of height $\eta$ and a contradictory one of height $0$ with empty value beyond, the first passing to the second at every move of index below $\eta$ and at the exit. This meets the conditions on systems. The moves of index at least $\eta$ do not change the state of $p$, so $q$ entails $p$; and the second state is never left. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Atomlessness, □Atoms are self-atoms, □Atoms are strong atoms, □Self-atoms are atoms, □Self-atoms are strong atoms. Fails Self-Atomicity (type t).

An atom of a relational type at a reachable object would give, by existential projection, an atom of type $t$ there (as in the argument no-actuality-no-self-atoms), which the condition excludes; so no reachable object has an atom of any relational type, nor a self-atom, since a self-atom is an atom where it is instantiated. All four bridge principles therefore hold vacuously at every type and every reachable object, and Self-Atomicity (type t) fails at the evaluation point.

*General argument `arguments/no-atoms-no-self-atoms`. It requires that At every object reachable from the evaluation point, no proposition in the domain is an atom. Here: At the source let $p$ be a proposition that is not bottom, and take two resets whose index is at least the height of $p$. They leave $p$ unchanged. Some proposition is made necessary by one of them and impossible by the other, so its conjunction with $p$ is neither $p$ nor bottom. The model at the exit satisfies □Atomlessness. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, 25 October 2026.*

*Revised 2026-10-29 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr:* Now also gives □Atomlessness, which the condition states: a reachable object with no atom of type $t$ satisfies Atomlessness. The bridge verdicts and the failure of Self-Atomicity are now also consequences of □Atomlessness by recorded results.

### Holds □5-necessities are ND-necessary, □5-necessities are two-hat necessary, □Two-hat necessities are ND-necessary. Fails □Truths are 5-necessary, □Truths are two-hat necessary, □Truths are ND-necessary, B for pure sentences.

[[finite-support-pair-injections-or-collapses]] is seen from this model: What is necessary is necessary at the exit from the empty word, since every tree used in comparing entities contains that word. The exit leads to [[finite-support-pair-injections-or-collapses]]. So every pure sentence necessary here is true there. Not necessary here, since they or their necessitations fail there: [[truth-implies-five-necessity]], [[truth-implies-two-hat-necessity]], [[truths-are-nd-necessary]]. Every pure truth is necessary there, and the two models differ on a pure principle ([[analytic-necessitism]]), so some pure truth here is false there for good. Necessary here, since they are true here and necessary at the evaluation point of each model this one is recorded as seeing, and every other object here belongs to one of those: [[necessary-five-implies-nd-necessity]], [[necessary-five-implies-two-hat-necessity]], [[necessary-two-hat-implies-nd-necessity]].

*Address: `ordinal-portal-3-exit-collapse#sees-finite-support-pair-injections-or-collapses`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, A descending ordinal source with one freely chosen exit, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/ordinal-portal-3.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
