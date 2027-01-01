# Homogeneous priorities with delayed labels and exits [Henkin exits for pure formulas, one individual]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review of the unlabelled construction, 25 December 2026.</p>

## Package

- **Possibility+ (pure).** The strengthened Possibility Maximalism schema for pure C-consistent formulas whose only free variables are the displayed individual variables; include the empty tuple.
- **Finite Weak Inextensibility.** Every weakly inextensible relation, including a proposition, is finite.
- **Two-hat necessities are ND-necessary.** Whatever is two-hat necessary is ND-necessary: the distinctness-preserving modality agrees with its hat.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Relational Choice.** Every serial binary relation has a functional subrelation.
- **¬ Atoms are self-atoms (type t).** Every atom is a self-atom: necessarily, if it is true, it is an atom.
- **¬ Transversal.** There is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.
- **¬ Truths are 5-necessary.** Every truth is 5-necessary: necessary under every S5 operator.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

The model is evaluated at its *main object*. Some of the arrows from this object to itself, the *moves*, carry a *priority* $i$, taken from an ordered set, and a *column* $n\in\mathbb N$. A composite has the priority and the column of the first of its moves that has least priority. An entity of relational type has a table, which assigns to each arrow from the main object to itself a set of tuples of entities, its extension there; the set at the identity is the actual extension, and above some bound the priority and column make no difference. Two tables count as the same when they agree at the arrows that are not moves and, for each priority separately, in almost all columns, in a sense of "almost all" given below. So a single move acts on tables but not on entities, and this is not literally an [[action-model|action model]].

An *exit* is an arrow from the main object into another model. Where there is one, an entity has beside its table a component there, which the moves do not change.

There is one individual. There is an exit for each pure formula that Possibility+ (pure) demands be possible, leading to a Henkin model in which it is true. Relational constants denote top, and every individual constant denotes the single individual, or its image at an exit.

At the *labelled object*, which is the main object unless another is mentioned above, the priorities are the pairs of a countable ordinal and a rational number, ordered lexicographically. An arrow is a finite sequence of letters together with a bit. A letter has a priority $j$, a column $n$, and possibly a label $(b,d)$, where $b$ is a priority below $j$ and $d$ is 0 or 1. The sequence has the same effect as its first letter of least priority, and bits are added modulo 2. No arrow moves the individuals.

An entity of relational type is given by a table, which assigns to each arrow a set of tuples of entities; for each bit, the set must be the same at the identity and at all letters above some priority. Two tables give the same entity when they agree at the identity with each bit and, for each bit, priority and label (or lack of one) separately, in almost all columns according to a fixed nonprincipal ultrafilter. Components at exits are compared exactly.

The symmetries are the order automorphisms of the priorities and, for each priority $b$, the flip that exchanges the labels $(b,0)$ and $(b,1)$. Each set in a table must be fixed by all symmetries that leave alone the priorities up to some bound ([[external-support|support]]). In addition, for each $b$ there must be a priority $v>b$ such that after any letter of priority at most $v$ the table is unchanged by the flip at $b$. A choice between two entities distinguished only by such a pair of labels is therefore impossible. The bit gives an arrow of order two, which serves only to make Truths are 5-necessary fail.

*A member of the group Least priority wins, with exits to other models, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Possibility+ (pure). Fails Infinity Schema (type e).

With one individual only the empty and one-variable pure requests can meet the distinctness guard. Both have witnesses at their exits.

*Write-up: [homogeneous-priority-tables-with-maximalist-exits](homogeneous-priority-tables-with-maximalist-exits.html). Address: `homogeneous-priority-tables-with-maximalist-exits-construction-pure-exits#pure`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds Finite Weak Inextensibility.

Omit distinct current members on one fresh ordinary row. At a lower fresh priority every fixed tuple forgets the column of entry, so it can meet only one omission. At a labelled site the omitted tuples are supported below the row.

*Write-up: [homogeneous-priority-tables-with-maximalist-exits](homogeneous-priority-tables-with-maximalist-exits.html). Address: `homogeneous-priority-tables-with-maximalist-exits-construction-pure-exits#fresh-row`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Fails Relational Choice.

On propositions marking a single ordinary priority, request a later one. Above any support, order symmetries fixing the input can move every output. This works already without labels.

*Write-up: [homogeneous-priority-tables-with-maximalist-exits](homogeneous-priority-tables-with-maximalist-exits.html). Address: `homogeneous-priority-tables-with-maximalist-exits-construction-pure-exits#later-priority`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Fails Atoms are self-atoms (type t).

The ultrafilter makes a single ordinary row an atom, using just one group bit when there are two. Shifting to its own row makes it true and divisible.

*Write-up: [homogeneous-priority-tables-with-maximalist-exits](homogeneous-priority-tables-with-maximalist-exits.html). Address: `homogeneous-priority-tables-with-maximalist-exits-construction-pure-exits#split`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Fails Transversal, Truths are 5-necessary.

A transversal would supply an order-invariant name at a fresh base. Move a priority fixing the name into its delay interval. This forces invariance under the flip that moves the named set. Testing both group bits gives an S5 operator that rejects a current truth.

*Write-up: [homogeneous-priority-tables-with-maximalist-exits](homogeneous-priority-tables-with-maximalist-exits.html). Address: `homogeneous-priority-tables-with-maximalist-exits-construction-pure-exits#labels`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds Two-hat necessities are ND-necessary.

*Write-up: [proof-two-hats-at-maximalist-exits](proof-two-hats-at-maximalist-exits.html). By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2027-01-01.*

### Holds Finite Weak Inextensibility.

Let $F$ be a relation at the evaluation object $V$ whose actual extension $E$ is infinite, and take $b_n$, $h_n$ and $X$ as the condition provides. By (c) every present instance of $F$ necessarily has $X$. But after each $h_n$ something, namely the tuple $b_n$ itself (not its image), has $F$ and lacks $X$; so by (d) it is not necessary that whatever has $F$ has $X$, that is, not $F\le X$. Hence $F$ is not weakly inextensible. So a weakly inextensible relation has a finite actual extension, and is therefore [[finite-relations|finite]].

The work lies in checking (c), and it is done in one of two ways. In both, $X$ is given by a table that is full except that after $h_n$ it omits $b_n$ alone (or $b_n$ with its finitely many images under the symmetries that $X$ must respect, in which case the $b_n$ are chosen from different orbits, and 'is $b_n$' below means 'is one of those images'); and the filter makes failure after only finitely many of the $h_n$ harmless, so it is enough that a given tuple becomes $b_n$ after $h_n$ for only finitely many $n$. This is applied anew at each point where $X$ is still, or again, in its initial state, to what the tuple has become there; so finitely many moves are discarded at each such point.

*Lower priority.* Moves have a priority and a column, and a move of lower priority overrides those of higher priority. $F$ and all the $b_n$ are unchanged by moves of priority at or above some $k$, and $h_n$ is the move of priority $j>k$ and column $n$. Suppose $a$ becomes $b_n$ after $h_n$ and $b_{n'}$ after $h_{n'}$. Apply next a move of priority $k$ and column $m$. It leaves $b_n$ and $b_{n'}$ as they are, but its effect after $h_n$ is the same as after $h_{n'}$. So for almost all $m$ the results are the same, and $b_n=b_{n'}$. So $a$ meets at most one omission.

*Return.* The move $h_n$, of index $j$ above the bound of $F$, is undone by a return $R_j$ that may follow it. If $R_j$ takes the members of $E$ to infinitely many tuples, choose the $b_n$ to have different images; a tuple $a$ that becomes $b_n$ after $h_n$ is the image of $b_n$ under $R_j$, which fixes $n$. Otherwise $R_j$ takes infinitely many members of $E$ to one tuple $u$, and only $u$ can become one of them after an $h_n$; choose the $b_n$ among them so that $b_n$ is not what $u$ becomes after $h_n$. The table of $X$ omits $b_n$ just when $h_n$ is the only entrance not yet undone, letters of index above $j$ being ignored, and it is full for good after any other letter; so $X$ satisfies the restrictions on tables.

*General argument `arguments/finite-weak-inextensibility-by-fresh-moves-here`. It requires that At the evaluation object $V$, either every type has finitely many entities, or the following holds. Let $F$ be an entity of relational type at $V$ and $E$ an infinite set of members of its actual extension. Then there are distinct members $b_0,b_1,\dots$ of $E$, moves $h_0,h_1,\dots$ from $V$ to itself (each $h_n$ may be a family of moves), and an entity $X$ at $V$, such that: (a) after $h_n$, $F$ holds of $b_n$ itself; (b) after $h_n$, $X$ does not hold of $b_n$ itself; (c) $X$ necessarily holds of every tuple of $V$; (d) nothing that is false after every $h_n$ is necessary at $V$. (Since $h_n$ leads back to $V$, $b_n$ is also a tuple of the object it leads to. In (a) and (b) that tuple is meant, and not what $b_n$ becomes after $h_n$, of which $X$ does hold, by (c).) A single $h_n$ need only act on the tables that represent entities, not on the entities themselves. Where the entities at an object are those of a model of set theory, 'finite', 'infinite' and 'sequence' are understood in that model. Here: Lower priority, with $X$ omitting $b_n$ after the $n$th move of a single priority above all the bounds involved, using the letters with no label; $X$ is top at the exits. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Relational Choice, maximalist exits and tagged returns, 25 December 2026.
- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, A splitting priority atom, 25 December 2026.
- **Astra via Kodsi, 25 Dec (labels)** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, delayed labels on priority rows, 25 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/homogeneous-priority-tables-with-maximalist-exits.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
