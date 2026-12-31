# Well-ordered priorities with exits to other models [range gap]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **Finite Weak Inextensibility.** Every weakly inextensible relation, including a proposition, is finite.
- **Axiom of Infinity (type t).** There are not finitely many propositions. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **Transversal Choice.** Every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **□.2.** Necessarily, whatever is possibly necessary is necessarily possible.
- **□Grz.** Necessarily, every truth could be true and necessarily impossible if false.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **Truths are ND-necessary.** Every truth is ND-necessary, that is, necessary under the distinctness-preserving modality.
- **Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **□Tame Rigidity.** Necessarily, every weakly rigid relation, including a proposition, is rigid.
- **□Transversal.** Necessarily, there is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.
- **¬ Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **¬ Self-Atomicity (type t).** Every possible proposition is entailed by a self-atom: a possible proposition that necessarily, if true, is an atom, that is, one that entails that it is the actual world.
- **¬ Functional Choice.** Every serial binary relation admits a selecting operation. Its output type is relational, as required by the type system.
- **¬ Countable Boolean Completeness.** Every countable property of entities of a relational type has a least upper bound in that type, where a property is countable relative to a type $\sigma$ when it injects into the finite cardinalities of properties of type $\sigma$; one instance for each $\sigma$.
- **¬ □Finite Rigidity.** Necessarily, every rigid relation, including a proposition, is finite.
- **¬ □Weakly Rigid Power.** Necessarily, if a relation is weakly rigid, so is the property of being a weakly rigid relation that entails it.
- **¬ □Rigid Power.** Necessarily, if a relation is rigid, so is the property of being a rigid relation that entails it.
- **¬ □Atomicity (type t).** Necessarily, every non-bottom proposition has an atom below it.
- **¬ □Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **¬ Countable Boolean Completeness (type t).** Every countable property of propositions has a least upper bound, where a property is countable relative to a type $\sigma$ when it injects into the finite cardinalities of properties of type $\sigma$; one instance for each $\sigma$.
- **¬ Boolean Completeness (type t).** Every property of propositions has a greatest lower bound.
- **¬ Atomicity (type t).** Every non-bottom proposition has an atom below it.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.
- **¬ □.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.

## Definition

The model is evaluated at its *main object*. Some of the arrows from this object to itself, the *moves*, carry a *priority* $i$, taken from an ordered set, and a *column* $n\in\mathbb N$. A composite has the priority and the column of the first of its moves that has least priority. An entity of relational type has a table, which assigns to each arrow from the main object to itself a set of tuples of entities, its extension there; the set at the identity is the actual extension, and above some bound the priority and column make no difference. Two tables count as the same when they agree at the arrows that are not moves and, for each priority separately, in almost all columns, in a sense of "almost all" given below. So a single move acts on tables but not on entities, and this is not literally an [[action-model|action model]].

An *exit* is an arrow from the main object into another model. Where there is one, an entity has beside its table a component there, which the moves do not change.

The priorities are the countable ordinals. Every arrow from the main object to itself is the identity or a move, so a finite sequence of moves has the effect of its first one of least priority. No move changes the individuals. Any set of tuples may occur in a table. "Almost all" is taken in the sense of a fixed nonprincipal ultrafilter on the columns. The evaluation point is the identity. An entity's component at an exit is independent of its table. An exit leads to the base object of the one-individual version of [[symmetric-range-gap]]. Every relational constant denotes the top element of its type, and an individual constant denotes one individual, sent along the exit.

*A member of the group Least priority wins, with exits to other models, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Finite Weak Inextensibility, Axiom of Infinity (type t), Transversal Choice. Fails Analytic Necessitism, Self-Atomicity (type t), Functional Choice, Countable Boolean Completeness.

The two-priority test uses a full extension at every exit. Current fullness supplies Transversal Choice. Equal exit values rule out the required functional selection.

*Write-up: [priority-handoff](priority-handoff.html). Address: `priority-handoff-target-range-gap#construction`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.*

### Holds □.2. Fails □Finite Rigidity, □Weakly Rigid Power.

The compulsory exit transfers the modal law and transmits the two failures of necessity.

*Write-up: [priority-handoff](priority-handoff.html). Address: `priority-handoff-target-range-gap#single-exit`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds □Grz, □Axiom of Infinity (type t), Mathematical Possibilism. Fails □Rigid Power, □Atomicity (type t), □Axiom of Infinity (type e), Countable Boolean Completeness (type t).

*Write-up: [priority-handoff](priority-handoff.html). Address: `priority-handoff-target-range-gap#case-range-gap`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.*

### Holds Necessity of Second-Order Analysis.

At the exit a common finite pin of a real number structure fixes its standard numbers and then its reals pointwise. Every invariant relation on these sorts has a spelling using its translates on the permutation arrows and empty rows elsewhere. This gives the same full second-order theory as unrestricted current extensions at the priority site.

*Write-up: [priority-handoff](priority-handoff.html). Address: `priority-handoff-target-range-gap#full-relations-on-the-two-sorts`. By OpenAI API researchers, prompted by Daniel Kodsi, 2026-12-24.*

### Fails Boolean Completeness (type t).

Consider the property that holds of the propositions true at just one priority, a successor ordinal, and false at every exit. Every set of propositions is an actual extension, so there is such a property. An upper bound is true at every successor ordinal; being constant from some priority on, it is true at all priorities from some countable ordinal on, and at the identity. Make it false at one limit ordinal beyond that point. The result is admitted, is still an upper bound, and is strictly below the first. So there is no least upper bound.

*Address: `priority-handoff-target-range-gap#removable-priorities`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Atomicity (type t).

At the exit some proposition $c\ne\bot$ has no atom below it, since Atomicity at type $t$ fails there. The proposition that is false at every letter and has component $c$ at the exit is not $\bot$. Any proposition below it is given by its component, which may be any proposition of the other model below $c$; so no atom is below it.

*Address: `priority-handoff-target-range-gap#atomless-part-of-the-exit`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Analytic Necessitism.

*Withdrawn 2026-12-12 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, after the report of a subagent (M6): Analytic Necessitism and its second-order form are schemas, one sentence for each type $\sigma$, and hold only if every instance does. The argument builds a rigid real number structure at the type $\tau$ of the condition alone, so it proves only that instance. The instances at other types are not settled by it, and at the base types they can fail: in a one-object model the only propositions fixed by every arrow are $\bot$ and $\top$, so constant intensions cannot carry a rigid continuum at type $t$, and where arrows collapse individuals none is possible at type $e$ (as in the graded-maps models, whose own argument refutes the instance at $e$ and so conflicted with this one). The construction is kept: it still gives the instance at its type, and with it, by categoricity across types ([[real-structures-isomorphic]]), the necessity of every (second-order) analytical sentence at every type, which other arguments already record.*

Let $v$ be the evaluation object and $\tau$ and the $Y_A$ as in the condition: codomain-only intensions in the domain, continuum many and pairwise distinct at every reachable object, whose transport along an arrow into an object is the like intension there; and for any set $T$ of tuples of them the codomain- only intension with value $T$ at an object is in the domain. Carry the natural numbers and the sets of natural numbers onto the $Y_A$ at $v$ and take as numbers, successor, reals and membership the codomain-only intensions with the corresponding values at each object. Along every arrow the structure goes to an isomorphic one at the target, which is a real number structure there, every set of its numbers being the set of members of one of its reals. So the structure is rigid, with necessarily distinct numbers and reals, and necessarily a real number structure: the consequent of Analytic Necessitism holds, and so does the principle. (The withdrawn analytic- necessitism-exact-collapses-symmetric built such a structure for its antecedent.)

*General argument `arguments/analytic-necessitism-full-continuum`. It requires that At every object $v$ reachable from the evaluation point, either every type has finitely many entities at $v$, or there is a set $D$ of continuum many entities of one type at $v$ such that, for each $k\ge1$, every set of $k$-tuples from $D$ is the extension at $v$ of an entity in the domain there. Here: At the new object, checked for tables compared in almost all columns: every set of tuples is an actual extension, and the propositions true just at the letters of finite priority in a given set are continuum many. In the models to which the exits lead in the versions `stationary`, `finite-pair` and `infinite-pair`, every set of tuples is an actual extension, and either every type is finite, or there are infinitely many propositions and so at least continuum many properties of propositions. In the other three versions the exit leads to a symmetric model with finite pins. Let $\sigma$ be $e$ in the version `new-individual` and $t$ in the versions `range-gap` and `finite-image`: there are infinitely many entities of type $\sigma$ at each object of that model. For a set $S$ of natural numbers let $p_S$ hold, at every arrow, of those entities of type $\sigma t$ that have exactly $n$ instances for some $n$ in $S$. Every finite set of entities of type $\sigma$ is the extension of an admitted property, so at each object the $p_S$ are continuum many. Each depends only on the target of the arrow and is fixed by the symmetries, so the same is true of the relation that holds at every arrow of a given set of $k$-tuples of them, and it is admitted. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, auditing the withdrawn arguments for the failure of Analytic Necessitism, 2026-10-29.*

*Revised 2026-11-26 by Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell:* Reworded for real number structures as numbers and reals with a membership relation (Background, Analysis), in place of complete ordered fields. The verdict is unchanged.

### Holds Finite Weak Inextensibility.

Let $F$ be a relation at the evaluation object $V$ whose actual extension $E$ is infinite, and take $b_n$, $h_n$ and $X$ as the condition provides. By (c) every present instance of $F$ necessarily has $X$. But after each $h_n$ something, namely the tuple $b_n$ itself (not its image), has $F$ and lacks $X$; so by (d) it is not necessary that whatever has $F$ has $X$, that is, not $F\le X$. Hence $F$ is not weakly inextensible. So a weakly inextensible relation has a finite actual extension, and is therefore [[finite-relations|finite]].

The work lies in checking (c), and it is done in one of two ways. In both, $X$ is given by a table that is full except that after $h_n$ it omits $b_n$ alone (or $b_n$ with its finitely many images under the symmetries that $X$ must respect, in which case the $b_n$ are chosen from different orbits, and 'is $b_n$' below means 'is one of those images'); and the filter makes failure after only finitely many of the $h_n$ harmless, so it is enough that a given tuple becomes $b_n$ after $h_n$ for only finitely many $n$. This is applied anew at each point where $X$ is still, or again, in its initial state, to what the tuple has become there; so finitely many moves are discarded at each such point.

*Lower priority.* Moves have a priority and a column, and a move of lower priority overrides those of higher priority. $F$ and all the $b_n$ are unchanged by moves of priority at or above some $k$, and $h_n$ is the move of priority $j>k$ and column $n$. Suppose $a$ becomes $b_n$ after $h_n$ and $b_{n'}$ after $h_{n'}$. Apply next a move of priority $k$ and column $m$. It leaves $b_n$ and $b_{n'}$ as they are, but its effect after $h_n$ is the same as after $h_{n'}$. So for almost all $m$ the results are the same, and $b_n=b_{n'}$. So $a$ meets at most one omission.

*Return.* The move $h_n$, of index $j$ above the bound of $F$, is undone by a return $R_j$ that may follow it. If $R_j$ takes the members of $E$ to infinitely many tuples, choose the $b_n$ to have different images; a tuple $a$ that becomes $b_n$ after $h_n$ is the image of $b_n$ under $R_j$, which fixes $n$. Otherwise $R_j$ takes infinitely many members of $E$ to one tuple $u$, and only $u$ can become one of them after an $h_n$; choose the $b_n$ among them so that $b_n$ is not what $u$ becomes after $h_n$. The table of $X$ omits $b_n$ just when $h_n$ is the only entrance not yet undone, letters of index above $j$ being ignored, and it is full for good after any other letter; so $X$ satisfies the restrictions on tables.

*General argument `arguments/finite-weak-inextensibility-by-fresh-moves-here`. It requires that At the evaluation object $V$, either every type has finitely many entities, or the following holds. Let $F$ be an entity of relational type at $V$ and $E$ an infinite set of members of its actual extension. Then there are distinct members $b_0,b_1,\dots$ of $E$, moves $h_0,h_1,\dots$ from $V$ to itself (each $h_n$ may be a family of moves), and an entity $X$ at $V$, such that: (a) after $h_n$, $F$ holds of $b_n$ itself; (b) after $h_n$, $X$ does not hold of $b_n$ itself; (c) $X$ necessarily holds of every tuple of $V$; (d) nothing that is false after every $h_n$ is necessary at $V$. (Since $h_n$ leads back to $V$, $b_n$ is also a tuple of the object it leads to. In (a) and (b) that tuple is meant, and not what $b_n$ becomes after $h_n$, of which $X$ does hold, by (c).) A single $h_n$ need only act on the tables that represent entities, not on the entities themselves. Where the entities at an object are those of a model of set theory, 'finite', 'infinite' and 'sequence' are understood in that model. Here: Lower priority, with $X$ omitting $b_n$ after the $n$th move of a single priority above all the bounds involved; $X$ is top at the exits. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Truths are ND-necessary.

Let $p$ be true, and let $q$ be a true proposition that entails $p$ and that stays false once false. Wherever $q$ is possible it is true, and so $p$ is true: $\Box(\Diamond q\to p)$. So $q$ witnesses that $p$ is ND-necessary.

*General argument `arguments/lasting-guards`. It requires that Every true proposition at the evaluation object is entailed by a true proposition in the domain that, once false, is false at every later arrow. In a model that is not literally an action model, “arrow” means “world seen”, sets of worlds that necessity disregards are left out, and “false at every later arrow” means “impossible”. Here: Let $p$ be true. Above some priority $\beta$ its extensions are its actual one. Let $q$ be true at the identity and at the moves of priority above $\beta$, and false at those of priority up to $\beta$, and empty at every exit; the components are independent of the table, and the empty one is allowed in every setting. It entails $p$. A composite has the least priority met, so once $q$ is false no move makes it true again. Nothing returns from an exit. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Necessity of Arithmetic, Necessity of Second-Order Analysis.

Fix a reachable object $v$, and argue in $M_v$, where "set", "finite" and "number" have the sense of $M_v$. For any finite number of entities at $v$ some subgroup $H$ in the family fixes them all. If a relation is fixed by $H$ then so is its actual extension, and a set of tuples each of whose members is fixed by $H$ is an actual extension, as are all its subsets.

*Arithmetic.* Let $H$ fix the entities $\mathbf 0_\sigma$ and $\lambda YZ\, .\,Z=\operatorname{Suc}_\sigma Y$. The second relates each $Y$ to $\operatorname{Suc}_\sigma Y$ alone, identity being literal, so if $H$ fixes $Y$ it fixes $\operatorname{Suc}_\sigma Y$. The recursion $s_0=\mathbf 0_\sigma$, $s_{n+1}=\operatorname{Suc}_\sigma s_n$ is carried out in $M_v$, since the actual extension of that relation is a set of $M_v$, and by induction $H$ fixes every $s_n$. So the set of all $s_n$ is an actual extension; it contains $\mathbf 0_\sigma$ and is closed under $\operatorname{Suc}_\sigma$, and it is included in every actual extension with these two properties. It is therefore the extension of $\mathbb N_\sigma$ at $v$. All relations among the $s_n$ are actual extensions too, so $\operatorname{Sum}_\sigma$ and $\operatorname{Prod}_\sigma$ are given by the recursions of $M_v$. If $I_\sigma$ is true at $v$, then so is $I^*_\sigma$ ([[potential-infinity-forms]]), the $s_n$ are all different, and an arithmetical sentence at $\sigma$ is true at $v$ just in case it is true of the natural numbers of $M_v$. An arithmetical sentence is in particular an analytical one, so all the $M_v$ agree about it. Hence it is true at every reachable object where $I_\sigma$ is true, or false at every such object, and the Necessity of Arithmetic holds.

*Analysis.* Let $(N,0,S,X,E)$ be a real number structure at type $\sigma$ at $v$, and let $H$ fix its five members. Since $S$ gives each number one successor, $H$ fixes each term of the sequence that starts from $0$ and follows $S$; the set of these terms is an actual extension, so by leastness it is all of $N$. If $x$ is in $X$ and $h\in H$, then $hx$ is in $X$ and has the same members as $x$, so $hx=x$ by extensionality. Every set of numbers is an actual extension, so by fullness $X$ has exactly one member for each set, in $M_v$, of its numbers. The structure is thus isomorphic to the natural numbers of $M_v$ with all their sets. And every set in $M_v$ of tuples from $N$ and $X$ is an actual extension, so the second-order quantifiers of an analytical sentence range over all relations among the elements of the structure that $M_v$ contains. So the sentence is true of the structure at $v$ just in case it is true of the real numbers of $M_v$, whatever the structure and its type, and all the $M_v$ agree. So the Necessity of Second-Order Analysis holds. No choice is used, in the universe or in the $M_v$.

*General argument `arguments/mathematics-fixed-by-supported-extensions`. It requires that For each object $v$ reachable from the evaluation point there is a model $M_v$ of Zermelo set theory, which may be the universe of sets itself or an internal, even nonstandard, one, such that identity is literal at $v$ and, for any finite number of types, the domains of those types at $v$ are sets of $M_v$ and $M_v$ contains a group acting on them, and a nonempty family of its subgroups any two of which include a third, for which: (a) application at $v$ is preserved, $\bar x$ being in the actual extension of $R$ just in case $g\bar x$ is in that of $gR$; (b) every entity in these domains is fixed by all members of some subgroup in the family; (c) actual extensions are sets of $M_v$, and every set in $M_v$ of tuples from the domains that is fixed by all members of some subgroup in the family is the actual extension of an entity at $v$. Any two of the $M_v$ verify the same second-order analytical sentences of their own real numbers. The simplest case has the universe itself for every $M_v$ and a trivial group: every set of tuples is an actual extension at every reachable object. A closed sentence that is true at every reachable object is necessary at the evaluation point; in a model that is not literally an action model the reachable objects are to be so understood. Here: Take the universe itself at each object. A table with the same entry everywhere is admitted at the new object, so every set of tuples is an actual extension there. The exits lead to models of these kinds: a full action model, or [[ordinal-priority-cofinite-full]], where the same holds; or a symmetric ideally-full model ([[one-new-individual-upper-point]], [[symmetric-range-gap]], [[symmetric-finite-image-target]]), where at each object the group is the symmetry group, with the subgroups fixing the members of a pin, and a set $X$ fixed by the symmetries that fix each member of $N$ is the actual extension of the entity whose extension is $gX$ at an arrow to the same object agreeing on $N$ with a symmetry $g$, and is empty elsewhere. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: Every object, exits included, has one individual. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: Every object, exits included, has one individual. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Necessity of Second-Order Analysis.

Let $v$ be reachable from the evaluation point. If every type is finite at $v$ there is no real number structure there, a real number structure having the infinitely many distinct numbers $0$, its successor, and so on. Otherwise let $D$ be as in the condition. Carry the natural numbers and the sets of natural numbers into $D$ by an injection: the numbers, zero, successor, reals and membership are sets of tuples from $D$, so extensions at $v$ of entities there, which form a real number structure $\mathfrak R^*$ at $v$, its fullness and the leastness of its numbers being tested against properties whose extensions among its numbers are all the sets of them. Its second-order quantifiers, applied to tuples from $D$, range over all relations on $D$, so for each second-order analytical sentence $A$, $A(\mathfrak R^*)$ holds at $v$ iff $A$ is true of the natural numbers with all their sets under full semantics. Any real number structure $\mathfrak R$ at $v$, of any type, is isomorphic to $\mathfrak R^*$ by relations in the domain there (Background, [[real-structures-isomorphic]], a theorem of C), and $A(\mathfrak R)\leftrightarrow A(\mathfrak R^*)$ is a theorem of C given such an isomorphism, relations on the one structure being carried to the other by comprehension. So at every reachable object every real number structure satisfies exactly the second-order analytical sentences true of the natural numbers with all their sets, and each instance $\Box\forall\mathfrak R\,.\,\operatorname{Real}_\sigma(\mathfrak R) \to A(\mathfrak R)$ or $\Box\forall\mathfrak R\,.\,\operatorname{Real}_\sigma(\mathfrak R)\to\neg A(\mathfrak R)$ of the Necessity of Second-Order Analysis holds, with the Necessity of Analysis and the Non-contingency of the Continuum Hypothesis. The choice of the injection needs no choice principle, $D$ having the cardinality of the continuum.

*General argument `arguments/second-order-analysis-full-continuum`. It requires that At every object $v$ reachable from the evaluation point, either every type has finitely many entities at $v$, or there is a set $D$ of continuum many entities of one type at $v$ such that, for each $k\ge1$, every set of $k$-tuples from $D$ is the extension at $v$ of an entity in the domain there. Here: At the new object, checked for tables compared in almost all columns: every set of tuples is an actual extension, and the propositions true just at the letters of finite priority in a given set are continuum many. In the models to which the exits lead in the versions `stationary`, `finite-pair` and `infinite-pair`, every set of tuples is an actual extension, and either every type is finite, or there are infinitely many propositions and so at least continuum many properties of propositions. In the other three versions the exit leads to a symmetric model with finite pins. Let $\sigma$ be $e$ in the version `new-individual` and $t$ in the versions `range-gap` and `finite-image`: there are infinitely many entities of type $\sigma$ at each object of that model. For a set $S$ of natural numbers let $p_S$ hold, at every arrow, of those entities of type $\sigma t$ that have exactly $n$ instances for some $n$ in $S$. Every finite set of entities of type $\sigma$ is the extension of an admitted property, so at each object the $p_S$ are continuum many. Each depends only on the target of the arrow and is fixed by the symmetries, so the same is true of the relation that holds at every arrow of a given set of $k$-tuples of them, and it is admitted. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-25.*

*Revised 2026-11-26 by Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell:* Reworded for real number structures as numbers and reals with a membership relation (Background, Analysis), in place of complete ordered fields. The verdict is unchanged.

### Holds □Tame Rigidity, □Transversal. Fails □.3.

[[symmetric-range-gap-individuals-singleton]] is seen from this model: Every entity has a component at the exit, compared exactly and unchanged by the letters, so whatever is necessary is true at the exit. The exit leads to the evaluation point of [[symmetric-range-gap]] with one individual. So every pure sentence necessary here is true there. Not necessary here, since they or their necessitations fail there: [[modal-dot-three]]. Necessary here, since they are true here and necessary at the evaluation point of each model this one is recorded as seeing, and every other object here belongs to one of those: [[necessary-tame-rigidity-r]], [[necessary-transversal-r]].

*Address: `priority-handoff-target-range-gap#sees-symmetric-range-gap-individuals-singleton`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.
- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, The algebra visible before an exit, 25 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/priority-handoff.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
