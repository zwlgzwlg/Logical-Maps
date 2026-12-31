# BF (type t) ∧ B for pure sentences ∧ Witnessed Possibility ⇒ Axiom of Infinity (type t)

<p class='cert'>Result — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; presentation by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026, who also replaced the submitted proof by a shorter one; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; checked by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026.</p>

## Premises

- **BF (type t).** If every proposition necessarily has a property, then necessarily every proposition has it.
- **B for pure sentences.** The B instance for every closed sentence in the pure language.
- **Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.

## Conclusion

- **Axiom of Infinity (type t).** There are not finitely many propositions. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.

## Proof

Suppose that the Axiom of Infinity fails at $t$, so that there are finitely many propositions. By the first part of the proof of [[finitude-self-atomicity-and-pure-b-imply-necessary-b]], which uses no more than this, there is a proposition $q$ such that $\Diamond q$, $q\le\Box q$, and $q\le\Box\neg p\lor\Box\Diamond p$ for every $p$. By BF at $t$, $$ \Box\forall p^t\, .\,q\to\Box\neg p\lor\Box\Diamond p. $$ So $q$ entails that every truth is necessarily possible, that is, $q$ entails B. As $q\le\Box q$, it entails $\Box$B, and so $\Diamond\Box$B. B is a closed pure sentence, so B holds, by Pure B in its dual form. But B is incompatible with Witnessed Possibility ([[modal-b-implies-signature-b-r]], [[signature-b-and-witnessed-possibility-incompatible]]).

## Sources

- **Astra via Kodsi, 31 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Two constant markers, 31 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/barcan-t-pure-b-and-witnessed-possibility-imply-axiom-of-infinity-t.yaml</code></p>
