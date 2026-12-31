# Principal entrances with countable-ideal returns [countable ideal with Cantor rotations]

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi; recorded by OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi; checked by Two independent GPT-6 researchers checked the generic partition argument, the bound on inextensible extensions, the missing rigid subproperty and the analytic representations..</p>

## Package

- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **ND.** Distinct things of any type are necessarily distinct.
- **□Atomlessness.** Necessarily, every possible proposition has a possible proposition strictly below it.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **¬ Rigid Power.** If a relation is rigid, so is the property of being a rigid relation that entails it.
- **¬ Weakly Rigid Power.** If a relation is weakly rigid, so is the property of being a weakly rigid relation that entails it.
- **¬ Tame Rigidity.** Every weakly rigid relation, including a proposition, is rigid.
- **¬ Inextensible Comprehension.** Every relation, including a proposition, is coextensive with a inextensible one.
- **¬ BF (type t).** If every proposition necessarily has a property, then necessarily every proposition has it.

## Definition

Start with two kinds of [[core-and-stages|stage]], [[roots-and-entrances|roots]] and *ordinary sites*, the targets of the principal [[roots-and-entrances|entrances]] from a root. A root relation has its actual extension and one independent extension at the site for each principal entrance, which that entrance evaluates. In the rotation setting each such extension, and the actual extension at either kind of stage, is a table of extensions indexed by rotations, evaluated at the identity. Outside that setting an *entrance address* is the proposition whose only true coordinate is its bit at one principal entrance. A site relation has its actual extension and a return coordinate, a sequence of entire root entities indexed by $K=\lambda^+$, for the $\lambda$ given below, sequences agreeing outside at most $\lambda$ indices being identified. The returns are all the generic ultrapowers by the corresponding quotient of $\mathcal P(K)$. An ordinary entrance remembers the entire root entity in the return coordinate, by a constant [[reduced-returns|germ]] or a constant value. Take $\lambda=\aleph_0$, one principal entrance and $\omega_1$ individuals at both stages. Allow Cantor group translations at both stages. Each table depends on finitely many bits. In a return germ require one finite set of bits for every table of every entry of some representative of the sequence. Rotate all those entries together. Iterate along finite histories, starting from a countable ground structure with standard natural numbers (unless said otherwise, a countable elementary substructure of a sufficiently large regular $H_\theta$), and evaluate at the initial root.

*A member of the group Principal entrances with reduced returns, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Modal Well-Ordering, ND. Fails Rigid Power, Weakly Rigid Power, Tame Rigidity, Inextensible Comprehension, BF (type t).

Entrances are injective and completed excursions from a root preserve distinctions and well-orders. A variable return tag refutes Barcan. For a field fixed pointwise under any rotations the cutoff argument applies unchanged. Above the cutoff an omitted tuple prevents inextensibility. At the cutoff the tester excludes a different rigid subrelation at each index.

*Write-up: [principal-entrances-over-cardinal-ideals](principal-entrances-over-cardinal-ideals.html). From the group *Principal entrances with reduced returns*, shared argument `principal-entrances#cutoff`. By OpenAI Codex (GPT-6.2 Astra) and GPT-6.3 Astra (OpenAI) in New R-to-T, prompted by Daniel Kodsi, 2026-12-25.*

### Holds □Atomlessness.

Split on a fresh bit. Even a nonzero return germ can be split using a single bit, since one finite set supports the entire sequence of tables.

*Write-up: [principal-entrances-over-cardinal-ideals](principal-entrances-over-cardinal-ideals.html). From the group *Principal entrances with reduced returns*, shared argument `principal-entrances#rotating-scalars`. By GPT-6.3 Astra (OpenAI) in New R-to-T, prompted by Daniel Kodsi, 2026-12-25.*

### Holds □Axiom of Infinity (type e).

At a reachable object let $R$ be the relation given by the condition, a one-to-one function from a set of individuals into that set less its member $a$. The properties $F:=\lambda x\, .\,\exists y\, .\,Rxy$ and $F':=\lambda y\, .\,\exists x\, .\,Rxy$ are in the domain, $F'$ is a subproperty of $F$ that $a$ lacks, and $R$ is a bijection between them. No finite property is in bijection with a subproperty that omits one of its instances, and every subproperty of a finite property is finite, both by theorems of C ([[finite-subrelations-and-minimal-instances]], parts 2 and 1). So $F$ is not finite in the sense of the object language, and therefore neither is the property of being an individual: the Axiom of Infinity at type $e$ is true at this object. As this holds at every reachable object, the Axiom is necessary. The argument uses only what the model itself says about finiteness, so it covers models whose numbers are nonstandard, where a property with infinitely many instances may be finite in the model's sense.

*General argument `arguments/necessary-axiom-of-infinity-dedekind-infinite-individuals`. It requires that At every object reachable from the evaluation point identity at type $e$ is literal, and some binary relation between individuals in the domain has as its actual extension a one-to-one function from a set of individuals into that set less one of its members. (The set need not contain every individual, and it may be infinite only from inside the model, as when the individuals are the natural numbers of a nonstandard universe and the function is successor.) A closed sentence that is true at every reachable object is necessary at the evaluation point; in a model that is not literally an action model the reachable objects are to be so understood. Here: The individuals at every stage are the first uncountable ordinal, or its image in a generic ultrapower. The relation of $n$ to $n+1$, for natural numbers $n$, is an entity at each stage: its tables do not depend on the bits, and at a site its return coordinate is the constant sequence. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Codex via Kodsi** — OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, principal entrances with generic returns and retractions over cardinal ideals, 27 November 2026.
- **Astra via Kodsi 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Cantor rotations on both sides of a return, 25 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/principal-entrances-over-cardinal-ideals.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — Appendices D and E, action models and intensional extensionality.
