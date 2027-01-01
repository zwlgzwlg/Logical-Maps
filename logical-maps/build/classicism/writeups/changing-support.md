# Changing support

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi.</p>

## Package

- **□Rigid Comprehension.** Necessarily, every relation, including a proposition, is coextensive with a rigid one.
- **□Strong Atomicity (type t).** Necessarily, every possible proposition is entailed by a strong atom, one that is possible and necessarily entails every proposition or its negation.
- **□BF (type t).** Necessarily, if every proposition necessarily has a property, then necessarily every proposition has it.
- **No Pure Contingency.** Each closed sentence of the pure language, if true, is necessary. This is a sentence schema, not a quantifier over propositions.
- **□.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **.3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **Atoms are strong atoms.** At each relational type, every atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **No Contingency (signature Σ).** Each closed sentence of the language of the fixed signature Sigma, if true, is necessary. A sentence schema, standing to No Pure Contingency as Possibility Maximalism (signature Σ) stands to Possibility Maximalism (pure).
- **B for sentences of Σ.** The B instance for every closed sentence of the language of the fixed signature Sigma.
- **¬ □Atomicity.** Necessarily, every non-bottom entity of each relational type has an atom below it.
- **¬ □Rigid Power.** Necessarily, if a relation is rigid, so is the property of being a rigid relation that entails it.
- **¬ BF (relational types).** The Barcan Formula at every relational type, that is, at every type other than e.
- **¬ Intensional Choice.** If a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.

## Definition

Each member is built from a full action model by cutting down its domains by support under a group $G$ that acts on it from outside its category. $G$ acts on the individuals at each object, and on the objects and arrows (in most members trivially), commuting with composition and with the arrows' action on the individuals; so a symmetry changes no accessibility. $G$ then acts on the entities of the full action model, type by type, commuting with transport. An entity is supported by a set $P$ of support points if every member of $G$ that fixes $P$ pointwise fixes it. The domains hold the entities with a small support (finite unless the member says otherwise), the support being required in some members only of an entity's extensions at certain arrows, subject to any further restriction the member gives. In a few members $G$, or what counts as a small support, varies from object to object. Unlike the [[symmetric-ideally-full|symmetric ideally-full models]], where a symmetry $g$ is itself an arrow and sends a tagged tuple $\langle\bar x,h\rangle$ to $\langle g\bar x,g\circ h\rangle$, here a symmetry that fixes the objects moves a tuple without moving the arrow it is tagged at.

There is one arrow between accessible stages. Relabellings fix the stages and act on the individuals. Relational constants denote top.

Admit a profile of extensions on local tuples if its stabilizer contains an allowed subgroup. The groups are abelian. Allowed subgroups are closed under finite intersection and remain sufficient at later stages. Thus restriction gives transport and the common stabilizer of finitely many parameters fixes their abstract, since relabelling preserves quantification and accessibility.

On either integer line evaluate at zero. A copy of the integers indexed by $k$ appears just after stage $k$ and stays. Use the direct sum of the translation groups of the blocks, writing $H_i$ for the subgroup on coordinates $k\ge i$.

At $i$ require finite orbit under $H_i$.

*A member of the group Action models supported under an external group, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Rigid Comprehension, □Strong Atomicity (type t), □BF (type t).

The profile of direct images of the current extension has the same support. It is rigid since direct images compose. Conversely weak rigidity forces equality with this profile by persistence and testing against it for weak inextensibility. Scalar rows are unrestricted. Single stages give strong atoms and restriction is onto.

*Address: `changing-support#images`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-12-30.*

### Fails □Atomicity, □Rigid Power.

At a finite-orbit stage just before a new integer block appears, take the property supported just on that block at the next stage. Every nonempty admitted part splits by doubling a period. For the power, take the exact profile of the set of predicates selecting one residue class there, empty elsewhere, for all moduli and residues. The set is invariant. At the next stage keep only residue zero for every modulus and take its exact profile. This rigid subrelation has no rigid lift below the original. The predicates remain distinct and the selected set has infinite translation orbit. Thus the power lacks exact images.

*Address: `changing-support#periods`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-12-30.*

### Holds No Pure Contingency, □.3, .3. Fails BF (relational types), Intensional Choice.

Shifting stage and block indices identifies all cones, and linearity gives .3. At the next stage reject precisely the singleton predicates of the new block. Accept everything elsewhere. This invariant test necessarily accepts every old predicate since a singleton has infinite orbit. This refutes BF. For Intensional Choice require membership in that block there and allow all individuals elsewhere. A unique refinement would again select a singleton of infinite orbit.

*Address: `changing-support#translations`. By GPT-6.3 Astra and Codex (GPT-6) (OpenAI), prompted by Daniel Kodsi, 2026-12-30.*

### Holds Atoms are strong atoms.

An atom has just one nonempty row, at some $j\ge i$, stabilized by a finite-index $K\le H_i$. For a tuple $x$ there, $H_i/\operatorname{Stab}(x)$ is finitely generated abelian since $H_j x$ is finite and only finitely many coordinates intervene. If $Kx$ is nonsingleton a finite quotient separating two points gives a proper nonempty suborbit of finite index, an admitted part. Thus the singleton is admitted and the atom consists of it alone. Restriction keeps it or gives bottom.

*Address: `changing-support#line`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-12-30.*

### Holds No Contingency (signature Σ), B for sentences of Σ.

Let $P$ be a true closed sentence of the language of Σ. Replace each relational constant by a closed pure term denoting the same entity, and each individual constant by a variable $x$, to get a pure formula $P'$. The identities used are true, hence necessary, so at every world $P$ has the truth value of $P'$ with $x$ denoting the sole individual. If there are no individual constants, $P'$ is a closed pure sentence, and is necessary by No Pure Contingency, so $\Box P$. Otherwise there is just one individual, $a$, so the closed pure sentence $\exists x\, .\,(\forall y\, .\,y=x)\land P'$ is true, and by No Pure Contingency it is necessary. That there is exactly one individual is therefore necessary too, and that individual is always $a$, which exists at every world; so $P'$ is necessarily true of $a$, that is, $\Box P$. B for sentences of Σ follows, since $P\to\Box P$ for every closed $P$ gives $P\to\Box\Diamond P$.

*General argument `arguments/pure-names-no-pure-contingency`. It requires that Every relational constant of Σ denotes the same entity as some closed pure term of its type; and either Σ has no individual constants or there is exactly one individual at the evaluation object. Here: Only relational constants occur, all denoting top. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Codex via Kodsi, 30 Dec** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, changing support, 30 December 2026.
- **Astra via Kodsi, 30 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, invariant blocks, 30 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/changing-support.yaml</code></p>
