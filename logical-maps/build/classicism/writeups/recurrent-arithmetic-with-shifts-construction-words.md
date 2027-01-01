# Recurrent arithmetic with shifts [finite words, evaluated at the negative world]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi.</p>

## Package

- **B for pure sentences.** The B instance for every closed sentence in the pure language.
- **Possibly Witnessed Possibility.** For pure formulas P with free variables among a finite tuple x and distinct matching constants c, a possible witness to P entails that P at those constants is possible. Equivalently, P necessary at the constants is necessary universally.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **¬ Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.

## Definition

The basic construction, which each member uses or modifies as described below, is this. There are two kinds of world, positive and negative, and each can see the other. $A$ is a set universe; $B$ is another, a set structure in $A$, which denies an arithmetical sentence true in $A$; and $T$ is an elementary copy of $A$, a set structure in $B$ that $B$ regards as countably saturated. The individuals are the natural numbers of $A$ at a positive world and those of $B$ at a negative one, except where another domain is specified. A relation at a negative world consists of an extension there, from $B$, and an entire relation of $T$, its *return part*. The arrow back to a positive world identifies $T$ with $A$ and reads the return part. A relation at a positive world consists of an extension there and enough information to compute its extension at the negative worlds, coded by reals of $B$; its return part there is its own image in $T$. So going to a negative world and back acts as an elementary map of $A$, and saturation makes the interpretation of every term denote. Names are interpreted by zero and by relations true of everything at every world.

There is one individual at every world. The universes of the basic model are used, with the return folded onto the positive universe. Each universe has its own version of a certain monoid, coded by numbers, and at each world the arrows to itself are the *shifts* by its members. A relation at a world has an extension there for each shift. At the negative world it also has a return part, and at the positive world a program that computes its extensions at the negative world. Shifting by $u$ takes the relation whose extension at each $v$ is $X_v$ to the one whose extension at $v$ is $X_{uv}$, and shifts the return part by the image of $u$. The actual extension is that for the identity of the monoid. The monoid is that of finite words of zeros and ones. Evaluation point: negative. For each pure condition that some entities could satisfy, the constants of Σ are interpreted so that after some shift, or some shift at a positive world, they satisfy it: different conditions are assigned incompatible words, and a constant is what it should be at the words extending the word for a condition. For infinitely many conditions the compactness theorem is used, so that the model is then not itself the one described but one that satisfies the same requirements.

*A member of the group Recurrent worlds with changing arithmetic, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds B for pure sentences. Fails Necessity of Arithmetic.

From any world one can return to either world. At each world the propositions true after just one shift, one for each number, with zero and successor, satisfy the Peano axioms. So arithmetic at type $t$ is that of $A$ at the positive world and that of $B$ at the negative one, and these disagree.

*Write-up: [recurrent-arithmetic-with-shifts](recurrent-arithmetic-with-shifts.html). Address: `recurrent-arithmetic-with-shifts-construction-words#numerical-shifts`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Holds Possibly Witnessed Possibility.

A pure sentence, or condition, is possible at either world if it holds of some entities at either. If it holds of some entities at the negative world, the constants are what these entities are after the shift by the word assigned to the condition; if at the positive world, after going there and shifting by such a word.

*Write-up: [recurrent-arithmetic-with-shifts](recurrent-arithmetic-with-shifts.html). Address: `recurrent-arithmetic-with-shifts-construction-words#disjoint-prefixes`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Holds □Axiom of Infinity (type t).

*Write-up: [proof-singleton-recurrent](proof-singleton-recurrent.html). By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-31.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at every world. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at every world. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*


## Sources

- **Astra via Kodsi, 26 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Recurrent arithmetic with shifts, 26 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/recurrent-arithmetic-with-shifts.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
