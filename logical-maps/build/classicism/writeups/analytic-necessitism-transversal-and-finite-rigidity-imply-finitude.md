# Analytic Necessitism ∧ Transversal ∧ Finite Rigidity ⇒ Finitude

<p class='cert'>Result — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; presentation by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026; recorded by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026; checked by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026.</p>

## Premises

- **Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **Transversal.** There is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.
- **Finite Rigidity.** Every rigid relation, including a proposition, is finite.

## Conclusion

- **Finitude.** Every type is finite: for every tuple of types, including a single type, the universal relation is finite.

## Proof

The proof is that of [[analytic-necessitism-countable-boolean-completeness-and-finite-rigidity-imply-finitude]], except that Transversal takes over in part (1). Suppose that $I^*_\sigma$ holds, that is, that zero is not a successor and successor is injective on the numbers counted at $\sigma$. Then Transversal gives a real number structure at the type $((\sigma t)t)t$, by the first section of the write-up of [[analytic-necessitism-and-transversal-imply-arithmetic-necessitism]]. (That section assumes $\Box I^*_\sigma$, but uses only $I^*_\sigma$.) Parts (2) and (3) use only Analytic Necessitism and Finite Rigidity: there could not be a real number structure at any type, so there are finitely many entities of each type, and finitely many tuples of each sequence of types.

## Sources

- **Astra via Kodsi, 31 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, A guard for the numerical codes, 31 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/analytic-necessitism-transversal-and-finite-rigidity-imply-finitude.yaml</code></p>
