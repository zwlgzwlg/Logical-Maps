# Changing support [three stages]

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi.</p>

## Package

- **□Rigid Comprehension.** Necessarily, every relation, including a proposition, is coextensive with a rigid one.
- **□Strong Atomicity (type t).** Necessarily, every possible proposition is entailed by a strong atom, one that is possible and necessarily entails every proposition or its negation.
- **□BF (type t).** Necessarily, if every proposition necessarily has a property, then necessarily every proposition has it.
- **Atomicity.** Every non-bottom entity of each relational type has an atom below it.
- **¬ □Atomicity.** Necessarily, every non-bottom entity of each relational type has an atom below it.
- **¬ □Rigid Power.** Necessarily, if a relation is rigid, so is the property of being a rigid relation that entails it.
- **¬ Possible Infinity (type t).** Possibly there are not finitely many propositions: the Axiom of Infinity at this type, under a diamond.
- **¬ Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.

## Definition

Each member is built from a full action model by cutting down its domains by support under a group $G$ that acts on it from outside its category. $G$ acts on the individuals at each object, and on the objects and arrows (in most members trivially), commuting with composition and with the arrows' action on the individuals; so a symmetry changes no accessibility. $G$ then acts on the entities of the full action model, type by type, commuting with transport. An entity is supported by a set $P$ of support points if every member of $G$ that fixes $P$ pointwise fixes it. The domains hold the entities with a small support (finite unless the member says otherwise), the support being required in some members only of an entity's extensions at certain arrows, subject to any further restriction the member gives. In a few members $G$, or what counts as a small support, varies from object to object. Unlike the [[symmetric-ideally-full|symmetric ideally-full models]], where a symmetry $g$ is itself an arrow and sends a tagged tuple $\langle\bar x,h\rangle$ to $\langle g\bar x,g\circ h\rangle$, here a symmetry that fixes the objects moves a tuple without moving the arrow it is tagged at.

There is one arrow between accessible stages. Relabellings fix the stages and act on the individuals. Relational constants denote top.

Admit a profile of extensions on local tuples if its stabilizer contains an allowed subgroup. The groups are abelian. Allowed subgroups are closed under finite intersection and remain sufficient at later stages. Thus restriction gives transport and the common stabilizer of finitely many parameters fixes their abstract, since relabelling preserves quantification and accessibility.

On either integer line evaluate at zero. A copy of the integers indexed by $k$ appears just after stage $k$ and stays. Use the direct sum of the translation groups of the blocks, writing $H_i$ for the subgroup on coordinates $k\ge i$.

At $0<1<2$ keep one fixed individual and add the integers at 2. Under translations require invariance at 0, finite orbit at 1 and nothing at 2. Evaluate at 0.

*A member of the group Action models supported under an external group, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Rigid Comprehension, □Strong Atomicity (type t), □BF (type t).

The profile of direct images of the current extension has the same support. It is rigid since direct images compose. Conversely weak rigidity forces equality with this profile by persistence and testing against it for weak inextensibility. Scalar rows are unrestricted. Single stages give strong atoms and restriction is onto.

*Address: `changing-support-stages-three#images`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-12-30.*

### Fails □Atomicity, □Rigid Power.

At a finite-orbit stage just before a new integer block appears, take the property supported just on that block at the next stage. Every nonempty admitted part splits by doubling a period. For the power, take the exact profile of the set of predicates selecting one residue class there, empty elsewhere, for all moduli and residues. The set is invariant. At the next stage keep only residue zero for every modulus and take its exact profile. This rigid subrelation has no rigid lift below the original. The predicates remain distinct and the selected set has infinite translation orbit. Thus the power lacks exact images.

*Address: `changing-support-stages-three#periods`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-12-30.*

### Holds Atomicity.

At 0 keep one orbit of tuples on one occupied row. It is invariant and has no proper nonempty invariant part.

*Address: `changing-support-stages-three#invariant`. By GPT-6.3 Astra and Codex (GPT-6) (OpenAI), prompted by Daniel Kodsi, 2026-12-30.*

### Fails Possible Infinity (type t).

At a world with $n$ propositions, the numeral $\operatorname{Suc}^n_t\mathbf{0}_t$, a finite cardinality, holds of the universal property of propositions, so the Axiom of Infinity at type $t$ fails there. It fails at every world, so Possible Infinity at type $t$ fails.

*General argument `arguments/finitely-many-propositions-everywhere`. It requires that There are finitely many propositions at every object reachable from the evaluation point. Here: At most eight subsets of stages. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-06.*

### Fails Mathematical Possibilism.

Suppose there are $m$ propositional atoms at the evaluation object, and let $k=m+1$. First, there are $k$ closed terms of one type that denote different entities there: start from $\bot$ and $\top$, and pass from a list $c_1,\dots,c_j$ of a type $\tau$ to the $2^j$ terms $\lambda x^\tau\, .\,x=c_{i_1}\lor\dots\lor x=c_{i_l}$, whose actual extensions are all different; repeat until there are at least $k$. One step more gives a list $B$ of $2^k$ terms of one type with exactly the subsets of a set of $k$ entities as their actual extensions. The property of being one of these $2^k$ entities, ordered by inclusion of actual extensions, is a complete Boolean algebra with $k$ atoms: every subfamily is finite, and its union is on the list. It is small in the sense of the principle, since a power-closed subcollection strictly larger than the ordinal benchmark would be nonempty and finite, and a nonempty finite collection $Y$ is not power-closed: a part of $Y$ with one member fewer has at least as many subcollections as $Y$ has members, too many for a proper part of $Y$ to code. Mathematical Possibilism then gives a proposition $p$ such that the propositions entailing $p$, ordered by entailment, are isomorphic to this algebra. So there are $k$ atoms among the propositions entailing $p$. Each is an atom outright, since whatever entails it entails $p$. That makes more than $m$ propositional atoms, a contradiction. The number $m$ is a number of the metatheory and all the terms are closed, so nothing is assumed about the domains.

*Write-up: [finite-scalar-atoms-exclude-mathematical-possibilism](finite-scalar-atoms-exclude-mathematical-possibilism.html). General argument `arguments/mathematical-possibilism-finitely-many-atoms`. It requires that There are finitely many propositional atoms at the evaluation object: propositions $p$ other than $\bot$ that are entailed by no proposition except $p$ and $\bot$. Here: There are just the three stage singletons. By OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Codex via Kodsi, 30 Dec** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, changing support, 30 December 2026.
- **Astra via Kodsi, 30 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, invariant blocks, 30 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/changing-support.yaml</code></p>
