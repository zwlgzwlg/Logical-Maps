# Replicated leaves [coalescing paths, one stage earlier]

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi.</p>

## Package

- **□Self-Atomicity.** Necessarily, at each relational type, every possible entity (one distinct from bottom) is entailed by a self-atom: a possible entity that necessarily, if instantiated, is an atom.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **□Boolean Completeness.** Necessarily, every property of entities of a relational type has a greatest lower bound in that type.
- **□Atomicity.** Necessarily, every non-bottom entity of each relational type has an atom below it.
- **□Weak Rigid Comprehension.** Necessarily, every relation, including a proposition, is coextensive with a weakly rigid one.
- **□Rigid Power.** Necessarily, if a relation is rigid, so is the property of being a rigid relation that entails it.
- **Rigid Comprehension.** Every relation, including a proposition, is coextensive with a rigid one.
- **Weakly Rigid Power.** If a relation is weakly rigid, so is the property of being a weakly rigid relation that entails it.
- **□Inextensible Comprehension.** Necessarily, every relation, including a proposition, is coextensive with an inextensible one.
- **□Vanishing Actuality.** Necessarily, there is an actual-world proposition that is, necessarily, impossible if false.
- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **Transversal Choice.** Every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **□Transversal Choice.** Necessarily, every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **□Relational Choice.** Necessarily, every serial binary relation has a functional subrelation.
- **¬ □Strong Atomicity (type t).** Necessarily, every possible proposition is entailed by a strong atom, one that is possible and necessarily entails every proposition or its negation.
- **¬ BF (type t).** If every proposition necessarily has a property, then necessarily every proposition has it.
- **¬ Strong Atomicity (type t).** Every possible proposition is entailed by a strong atom, one that is possible and necessarily entails every proposition or its negation.
- **¬ □Tame Rigidity.** Necessarily, every weakly rigid relation, including a proposition, is rigid.
- **¬ □Potential Infinity (type e).** Necessarily, for every natural number there could be at least that many individuals.
- **¬ □Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.

## Definition

Start with a cone at $s$ and arrows $g_c:s\to t_c$. Add a root $o$ with $h:o\to s$ and separate replicas $d_{c,i}:o\to t_c$, retaining all continuations. Evaluate at $o$ unless a stage is prepended. There is one individual throughout and relational constants denote top.

Use profiles of extensions with restriction along arrows. At $o$ allow any current extension, any value $A$ at $h$ and values at $d_{c,i}$ agreeing with $g_c A$ for large sets of $i$ separately for each $c$. Agreement is of whole values. Thus finitely many parameters agree simultaneously on a large set, giving identical abstracts there even on new arguments. Use full profiles in the original cone unless specified otherwise.

Use $s\to z\rightrightarrows t$ with both composites equal to $g$, $t$ terminal and a free ultrafilter on $\mathbb N$. As in [[limit-fan]], prepend a stage $a$ with one arrow to $o$ and all its continuations. Evaluate at $a$. Allow any current extension and any $o$ value constant across replicas. This equality too survives abstraction.

*A member of the group Fans with a limit arrow, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Self-Atomicity, Modal Well-Ordering.

At $o$ every nonzero profile contains a singleton on a free row, since an occupied limit has occupied replicas. In the finite cones single rows give self-atoms since instantiation leaves just the tuple at the identity. For Cantor space one may have to keep the tuple on a clopen patch of terminals, again a self-atom. The central entrance already has strong atomicity throughout. At the optional earlier stage $a$ all terminal rows count as one coordinate, instantiated only at terminals. Repeat one well-order per type per object on all rows with that target.

Rigidity is equivalent to exact images of the current field. Test weak inextensibility by deleting a tuple at $h$ or one replica, then use rigidity there. The same test works on immediate children in the branches, and on every row of the full cones. For the central entrance use its exactness lemma. Conversely direct images compose.

*Address: `replicated-leaves-copies-earlier#rows`. By GPT-6.3 Astra and Codex (GPT-6) (OpenAI), prompted by Daniel Kodsi, 2026-12-30.*

### Holds □Boolean Completeness, □Atomicity, □Weak Rigid Comprehension.

Terminal domains are finite at each type. Take unions on the free rows and recompute the ultralimits at $g_c h$. Monotonicity gives leastness. For Weak Rigid Comprehension take direct images on the free rows and recompute. Each tuple's image persists by agreement. Any necessary test of the members contains the free rows and hence the limits. Later profiles are full. At the optional $a$ take unions and direct images on the free coordinates, counting all terminal rows as one.

*Address: `replicated-leaves-copies-earlier#limits`. By GPT-6.3 Astra and Codex (GPT-6) (OpenAI), prompted by Daniel Kodsi, 2026-12-30.*

### Holds □Rigid Power.

To lift a rigid part of a transported rigid relation choose one preimage per member of its field. Take the exact profile of the selection. Within full cones this always works. In the central entrance every subset of a rigid field inherits its settling bound, as proved there. In the Cantor family a lift to $s$ from further down is finite, so local constancy holds by finite intersection of neighbourhoods.

At $o$ the selected tuples agree through $g_c h$ and on the replicas simultaneously on a large set. There are finitely many for coalescing paths and at most $\kappa$ otherwise. Their exact profiles at $h$ and the replicas are admitted by the same arguments. In the one remaining case, an infinite lift from $s$ in the Cantor family, its profile at $h$ is the prescribed part itself. At the optional $a$ each tuple agrees on all replicas, hence so does every selection, even after transport to $o$. Hence the rigid power has exact images throughout.

*Address: `replicated-leaves-copies-earlier#bounded-exceptions`. By GPT-6.3 Astra and Codex (GPT-6) (OpenAI), prompted by Daniel Kodsi, 2026-12-30.*

### Fails □Strong Atomicity (type t), BF (type t).

The scalar singleton of $g$ at $s$ splits at $z$ into the two parallel arrows. Reject at the $z$ row just the scalar true only on the first arrow. Accept everything elsewhere. All scalars from the evaluation point necessarily pass since their two bits agree.

*Address: `replicated-leaves-copies-earlier#fork`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-30.*

### Holds Rigid Comprehension, Weakly Rigid Power, □Inextensible Comprehension, □Vanishing Actuality. Fails Strong Atomicity (type t), □Tame Rigidity.

Current-only rows give Inextensible Comprehension and Vanishing Actuality. The common terminal bit is an atom at $a$ but splits at $o$. Every field at $a$ has an exact profile by agreement, as does every subset of its image anywhere. Thus even weakly rigid parts of its transports are exact by uniqueness of weakly rigid coextension. The same lifting proof gives Weakly Rigid Power.

At $o$ take the weakly rigid copy of the set of scalar replica singletons. At $h$ it contains only bottom, but at $gh$ it contains both bits by the ultralimit. So at $h$ it fails weak inextensibility against the singleton of bottom.

*Address: `replicated-leaves-copies-earlier#earlier`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-30.*

### Holds Arithmetic Necessitism.

The numbers at a type $\sigma$ are the instances of $\mathbb N_\sigma$, the least property containing $\mathbf 0_\sigma$ and closed under $\operatorname{Suc}_\sigma$ (Background); the numerals $\mathbf 0_\sigma$, $\operatorname{Suc}_\sigma\mathbf 0_\sigma,\ldots$ are closed terms, so each denotes at every object, and transport along an arrow carries its denotation at the source to its denotation at the target. At any object $v$ reachable from the evaluation point, extensional fullness gives a property whose extension at $v$ is exactly the numerals there; it contains $\mathbf 0_\sigma$ and is closed under successor, so the numbers at $v$ are exactly the numerals, every numeral being an instance of every inductive property. Persistence of $\mathbb N_\sigma$ and, given $\Box I^*_\sigma$, the necessary distinctness of the numbers are theorems of C (the proof of necessary-rigid-comprehension-implies-arithmetic-necessitism). Inextensibility, $\Box\forall X\,.\,(\forall n\,.\,\mathbb N_\sigma n\to\Box Xn)\to\mathbb N_\sigma\le X$: at a reachable $v$ and for an arrow $j$ from $v$ to $u$, the numbers at $u$ are the numerals there, which are the transports along $j$ of the numbers at $v$, so any $X$ that necessarily holds of the numbers at $v$ holds at $u$ of the numbers there. So $\mathbb N_\sigma$ is rigid, and Arithmetic Necessitism holds at every type. No choice is used.

*General argument `arguments/arithmetic-necessitism-extensionally-full`. It requires that The model is an action model, its domains perhaps restricted, that is extensionally full at every object: every set of tuples from the domains at an object is the extension, at the identity arrow, of an element of the domain of the matching relational type there. (A model whose tables are compared only up to a filter is not an action model: what is necessary need not hold at any one arrow, and the arguments that use this condition can fail.) Here: Only rows away from the identity are constrained. By Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-23.*

### Holds Arithmetic Necessitism. Fails □Potential Infinity (type e), □Potential Infinity (type t).

Arithmetic Necessitism holds, but vacuously, and at every type $\sigma$. Let $v$ be the reachable object at which every type has finitely many entities. If $I^*_\sigma$ were true at $v$, the operation $\operatorname{Suc}_\sigma$ would be one-to-one on the finite cardinalities at $\sigma$, which it maps into themselves, and $\mathbf 0_\sigma$ would not be one of its values; so there would be infinitely many finite cardinalities, different entities of the finite type $(\sigma t)t$ at $v$. So $I^*_\sigma$ is false at $v$, and $\Box I^*_\sigma$, the antecedent of the instance at $\sigma$, is false at the evaluation point. Potential Infinity at $\sigma$ is equivalent to $I^*_\sigma$ in C ([[potential-infinity-forms]]), so it is false at $v$ as well, and its necessitation is false at types $e$ and $t$.

*General argument `arguments/arithmetic-necessitism-finite-types-somewhere`. It requires that At some object reachable from the evaluation point every type has finitely many entities: as when the object is an extensionalist sink with finitely many individuals, or when it and every object reachable from it have finitely many individuals and finitely many arrows out. What is true at that object is possible at the evaluation point. Here: Each terminal has one individual and only its identity. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Necessity of Arithmetic.

At each type $\sigma$. At any object $v$ reachable from the evaluation point the numbers at $\sigma$ are the numerals there, as in the argument arithmetic-necessitism-extensionally-full. If the numerals are pairwise distinct at $v$, as they are when $\sigma$ has infinitely many entities there, the $n$th being the cardinality of the properties with $n$ instances, then $\operatorname{Sum}_\sigma$ and $\operatorname{Prod}_\sigma$ are the least relations closed under their clauses, and by extensional fullness the relations whose extensions are the graphs of addition and multiplication on the numerals are present and closed under them, so the two are standard. So an arithmetical sentence $A$ at $\sigma$ has at $v$ its truth value in the standard model. If two numerals coincide at $v$, then $I^*_\sigma$ fails at $v$, since zero is a numeral other than every successor and successor is injective on the numerals only when they are pairwise distinct; and then $I_\sigma=\Diamond I^*_\sigma$ is false at $v$ too, $I^*_\sigma$ being true if possible (Background, [[potential-infinity-forms]]). So $\Box(I_\sigma\to A)$ holds when $A$ is true in the standard model and $\Box(I_\sigma\to\neg A)$ when it is false. No choice is used.

*General argument `arguments/necessity-of-arithmetic-extensionally-full`. It requires that The model is an action model, its domains perhaps restricted, that is extensionally full at every object: every set of tuples from the domains at an object is the extension, at the identity arrow, of an element of the domain of the matching relational type there. (A model whose tables are compared only up to a filter is not an action model: what is necessary need not hold at any one arrow, and the arguments that use this condition can fail.) Here: Only rows away from the identity are constrained. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-30.*

*Revised 2026-11-24 by Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell:* The case of a type with finitely many entities at $v$ had argued that two numerals then coincide at every object $v$ sees, the type being finite at each by the condition finite-types-stay-finite. That needs a finite bound on those objects, not only that each is finite: in [[full-omega-chain-new-individuals]] every object has finitely many individuals and the numerals at type $e$ are pairwise distinct at each. The cases are now divided by whether the numerals are pairwise distinct at $v$, and the condition is no longer required: where they coincide $I^*_\sigma$ fails, and with it $I_\sigma$, which is Potential Infinity at $\sigma$.

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual throughout. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual throughout. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Holds Necessity of Second-Order Analysis.

Let $v$ be any object reachable from the evaluation point and $\mathfrak R$ a real number structure at $v$ (Background, Analysis). Its clauses are tested against the properties present at $v$, and by extensional fullness every set of entities of its type there is the extension at the identity of one of them. So the extension of $N$, the least property containing $0$ and closed under $S$, is the closure of $0$ under successor, that set being the extension of a property, and the numbers with $0$ and $S$ are a copy of the natural numbers. Every set of numbers is the set of members of exactly one real, each such set being the extension of a property, so the reals with membership are a copy of the sets of natural numbers. The structure's sum and product are those of the natural numbers, the relations that define them being all the relations on the numbers. A second-order analytical sentence $A(\mathfrak R)$ quantifies over the relations among entities of the structure's type at $v$, applied to the structure's numbers and reals, and their extensions at the identity are all the relations on these, again by extensional fullness. So $A(\mathfrak R)$ holds at $v$ exactly when $A$ holds of the natural numbers with all their sets under full semantics, which depends neither on $v$ nor on $\mathfrak R$. Hence $\Box\forall\mathfrak R\,.\,\operatorname{Real}_\sigma(\mathfrak R)\to A(\mathfrak R)$ holds when $A$ is true of them and $\Box\forall\mathfrak R\,.\,\operatorname{Real}_\sigma(\mathfrak R)\to\neg A(\mathfrak R)$ when it is false: every instance of the Necessity of Second-Order Analysis holds, and with it the Necessity of Analysis and the Non-contingency of the Continuum Hypothesis, as recorded. No choice is used.

*General argument `arguments/second-order-analysis-extensionally-full`. It requires that The model is an action model, its domains perhaps restricted, that is extensionally full at every object: every set of tuples from the domains at an object is the extension, at the identity arrow, of an element of the domain of the matching relational type there. (A model whose tables are compared only up to a filter is not an action model: what is necessary need not hold at any one arrow, and the arguments that use this condition can fail.) Here: Only rows away from the identity are constrained. By Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-23.*

*Revised 2026-11-26 by Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell:* Reworded for real number structures as numbers and reals with a membership relation (Background, Analysis), in place of complete ordered fields. The verdict is unchanged. Huntington's theorem is no longer used: the structure is standard because its numbers are the closure of zero under successor and its reals correspond to all the sets of them.

### Holds Countable Boolean Completeness.

*Withdrawn 2026-10-16 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction: Countable Boolean Completeness now measures countability at every type, not only by the finite cardinalities of individuals. The argument shows only the instance counting at $e$; at a type with infinitely many entities a countable property may have infinitely many instances, so the verdict no longer follows.*

The natural numbers are the finite cardinalities at type $e$ (Background, after Goodsell), and with a single individual there are three: $\mathbf{0}_e$, true of the empty property; $\operatorname{Suc}_e\mathbf{0}_e$, true of the universal one; and the empty cardinality, which is $\operatorname{Suc}_e$ of the second and of itself. By extensional fullness the property of being one of these three is in the domain, so it bounds natural numberhood. A countable property therefore has at most three members in its extension, and their join is its least upper bound.

*General argument `arguments/three-numbers`. It requires that There is exactly one individual, at every world. Here: There is one individual throughout. It requires that The model is an action model, its domains perhaps restricted, that is extensionally full at every object: every set of tuples from the domains at an object is the extension, at the identity arrow, of an element of the domain of the matching relational type there. (A model whose tables are compared only up to a filter is not an action model: what is necessary need not hold at any one arrow, and the arguments that use this condition can fail.) Here: Only rows away from the identity are constrained. By Claude Opus 5.5 (Anthropic), on Cian Dorr's question whether the failure of Boolean Completeness at type $t$ refutes its countable form here, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Holds Transversal Choice, □Transversal Choice, □Relational Choice.

Take any object reachable from the evaluation point. For an equivalence relation there, a transversal of its extension, chosen in the metatheory, is by extensional fullness the extension of an element of the domain. For a serial relation there, so is a function, chosen in the metatheory, that picks for each input one of its outputs. The equivalence, transversal, serial and functional conditions contain no modal operator, so extensions at the object are all that matters. The condition is about every object, so both principles hold necessarily.

*General argument `arguments/transversal-choice-extensionally-full`. It requires that The model is an action model, its domains perhaps restricted, that is extensionally full at every object: every set of tuples from the domains at an object is the extension, at the identity arrow, of an element of the domain of the matching relational type there. (A model whose tables are compared only up to a filter is not an action model: what is necessary need not hold at any one arrow, and the arguments that use this condition can fail.) Here: Only rows away from the identity are constrained. By Cian Dorr (observation); recorded by Claude Fable 5.1 (Anthropic), on a question of Zachary Goodsell, after an observation of Christopher Sun, 2026-09-25.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The Relational Choice and Transversal Choice arguments merged into one, stated for every extensionally full model.

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic. Its first sentence, deriving extensional fullness from ideal fullness, is now the group's reason for meeting extensionally-full.

*Revised 2026-12-26 by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr:* The necessary forms added: the condition is about every object, and so is the argument.


## Sources

- **Codex via Kodsi, 30 Dec** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, lifting rigid subrelations through replicated leaves, 30 December 2026.
- **Astra via Kodsi, 30 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, replicas over two further cones, 30 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/replicated-leaves.yaml</code></p>
