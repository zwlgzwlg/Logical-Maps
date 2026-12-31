# Atoms are self-atoms (type t) ∧ Finite Rigidity ∧ Potential Infinity (type t) ⇒ Axiom of Infinity (type t)

<p class='cert'>Result — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; presentation by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; checked by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026.</p>

## Premises

- **Atoms are self-atoms (type t).** Every atom is a self-atom: necessarily, if it is true, it is an atom.
- **Finite Rigidity.** Every rigid relation, including a proposition, is finite.
- **Potential Infinity (type t).** For every natural number, there could be at least that many propositions: each number counted at type $t$ possibly holds of some property of propositions.

## Conclusion

- **Axiom of Infinity (type t).** There are not finitely many propositions. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.

## Proof

Suppose that the Axiom of Infinity (type $t$) fails, so that there are finitely many propositions. We derive Finitude, which is incompatible with Potential Infinity (type $t$) ([[finitude-and-potential-infinity-t-incompatible]]).

- [[actuality|Actuality]] holds ([[finitely-many-truths]]).
- [[atomicity-t|Atomicity (type t)]] holds: if $p$ is possible, then the possible propositions that entail $p$ are finitely many, so one of them is minimal in the order $\le$ ([[finite-subrelations-and-minimal-instances]]), and it is an atom.
- Since atoms are self-atoms, [[self-atomicity-t|Self-Atomicity (type t)]] holds.
- So two-hat necessities are ND-necessary ([[self-atomicity-t-implies-two-hat-implies-nd]]). By Actuality, 5-necessities are two-hat necessary ([[actuality-implies-five-implies-two-hat]]). So 5-necessities are ND-necessary.
- With Actuality, this gives [[inextensible-comprehension-r|Inextensible Comprehension]] ([[actuality-and-five-implies-nd-necessity-imply-inextensible-comprehension]]), and with Finite Rigidity that gives Finitude ([[inextensible-comprehension-and-finite-rigidity-imply-finitude]]).

## Sources

- **Astra via Kodsi, 31 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, At a point with finitely many propositions, 31 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/atoms-are-self-atoms-t-finite-rigidity-and-potential-infinity-t-imply-axiom-of-infinity-t.yaml</code></p>
