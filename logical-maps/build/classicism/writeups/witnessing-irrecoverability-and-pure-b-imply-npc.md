# Irrecoverability ∧ B for pure sentences ∧ Witnessed Possibility ⇒ No Pure Contingency

<p class='cert'>Result — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; presentation by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; checked by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026.</p>

## Premises

- **Irrecoverability.** Every truth could be true in such a way that, once it has been given up, it can be regained only at worlds from which everything now true is still possible.
- **B for pure sentences.** The B instance for every closed sentence in the pure language.
- **Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.

## Conclusion

- **No Pure Contingency.** Each closed sentence of the pure language, if true, is necessary. This is a sentence schema, not a quantifier over propositions.

## Proof

Write $\mathrm B$ for the closed pure sentence $\forall p^t\, .\,p\to\Box\Diamond p$. Since $\mathrm B$ is incompatible with Witnessed Possibility ([[modal-b-implies-signature-b-r]], [[signature-b-and-witnessed-possibility-incompatible]]), it is enough to derive $\mathrm B$ from Irrecoverability, B for pure sentences, and a failure of No Pure Contingency.

*Claim.* If $S$ is a true closed pure sentence and $\Diamond\neg S$, then $\Diamond(S\land\mathrm B)$. By B for pure sentences, in its 5 form, $\Box\Diamond S$ and $\Box\Diamond\neg S$. By Irrecoverability it is possible that $$ S\land\forall q^t\, .\,q\to\Box(\neg S\to\Box(S\to\Diamond q)). $$ Suppose this is so; we show that $\mathrm B$ is then true. If not, some truth $q$ has $\Diamond\Box\neg q$. So, by 4 and $\Box\Diamond\neg S$, it is possible that $\Box\neg q$ and $\neg S$. In that case $\Box(S\to\Diamond q)$, and also $\Diamond S$, so $\Diamond\Diamond q$, and hence $\Diamond q$. This contradicts $\Box\neg q$.

Now let $S$ be a true closed pure sentence that is not necessary. By the claim, $\Diamond\mathrm B$. If $\mathrm B$ were false, then $\neg\mathrm B$ would be a true closed pure sentence with $\Diamond\neg\neg\mathrm B$, and the claim would give $\Diamond(\neg\mathrm B\land\mathrm B)$, which is absurd. So $\mathrm B$ is true.

## Sources

- **Astra via Kodsi, 31 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Witnessed Possibility and returns, 31 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/witnessing-irrecoverability-and-pure-b-imply-npc.yaml</code></p>
