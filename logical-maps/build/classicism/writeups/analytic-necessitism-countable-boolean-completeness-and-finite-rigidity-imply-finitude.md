# Analytic Necessitism ∧ Countable Boolean Completeness ∧ Finite Rigidity ⇒ Finitude

<p class='cert'>Result — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; presentation by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; checked by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026.</p>

## Premises

- **Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **Countable Boolean Completeness.** Every countable property of entities of a relational type has a least upper bound in that type, where a property is countable relative to a type $\sigma$ when it injects into the finite cardinalities of properties of type $\sigma$; one instance for each $\sigma$.
- **Finite Rigidity.** Every rigid relation, including a proposition, is finite.

## Conclusion

- **Finitude.** Every type is finite: for every tuple of types, including a single type, the universal relation is finite.

## Proof

(1) Suppose that zero is not a successor and successor is injective on the numbers counted at a type $\sigma$, that is, that $I^*_\sigma$ holds. Then Countable Boolean Completeness gives a real number structure at the type $\tau:=((\sigma t)t)t$. The proof of [[analytic-necessitism-and-countable-boolean-completeness-imply-arithmetic-necessitism]] constructs one: its numbers are the haecceities $H_n$ of the numbers $n$, and its reals the least upper bounds $J_A$ of $\lambda w\, .\,\exists n\, .\,\mathbb N_\sigma n\land An\land w=H_n$, for the properties $A$ of numbers. That proof uses $\Box I^*_\sigma$ only to show that $\neg J_Am$ when $m$ is a number and $\neg Am$, and $I^*_\sigma$ is enough. If $\mathbb N_\sigma n$ and $An$, then $n\ne m$, so $\Box(I^*_\sigma\to n\ne m)$ by Lemma 4 in the write-up of [[countable-boolean-completeness-implies-necessity-of-arithmetic]]. So $H_n\le\lambda x\, .\,I^*_\sigma\to x\ne m$ for each such $n$, and hence $J_A\le\lambda x\, .\,I^*_\sigma\to x\ne m$. As $I^*_\sigma$ is true, $\neg J_Am$.

(2) By the proof of [[finite-rigidity-excludes-a-necessary-real-structure]], Analytic Necessitism and Finite Rigidity imply that there could not be a real number structure at any type: otherwise there would be a rigid one, with finitely many numbers, though its successor is a bijection between them and a subproperty that omits zero.

(3) If there were infinitely many entities of type $\sigma$, then $I^*_\sigma$ would hold ([[potential-infinity-forms]]), and (1) would contradict (2). So every single type is finite. For a tuple of types $\bar\sigma$, haecceities inject the tuples into the entities of type $\bar\sigma t$, so there are finitely many tuples too ([[finite-subrelations-and-minimal-instances]]).

## Notes

Part (1) is a theorem of C under Countable Boolean Completeness alone, and is used again in [[analytic-necessitism-countable-boolean-completeness-and-potential-infinity-t-imply-necessary-potential-infinity-t]]. With Transversal in place of Countable Boolean Completeness, the first section of the write-up of [[analytic-necessitism-and-transversal-imply-arithmetic-necessitism]] does the work of part (1).

## Sources

- **Astra via Kodsi, 31 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, A guard for the numerical codes, 31 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/analytic-necessitism-countable-boolean-completeness-and-finite-rigidity-imply-finitude.yaml</code></p>
