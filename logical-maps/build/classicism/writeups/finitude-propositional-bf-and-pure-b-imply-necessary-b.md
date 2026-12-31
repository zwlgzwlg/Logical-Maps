# Finitude ∧ BF (type t) ∧ B for pure sentences ⇒ □B

<p class='cert'>Result — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; presentation by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; checked by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026.</p>

## Premises

- **Finitude.** Every type is finite: for every tuple of types, including a single type, the universal relation is finite.
- **BF (type t).** If every proposition necessarily has a property, then necessarily every proposition has it.
- **B for pure sentences.** The B instance for every closed sentence in the pure language.

## Conclusion

- **□B.** Necessarily, every true proposition is necessarily possible.

## Proof

Finitude implies □Actuality ([[finitude-implies-necessary-rigid-comprehension]], [[necessary-rigid-comprehension-r-implies-necessary-actuality]]), which with BF at $t$ gives Self-Atomicity at $t$ ([[barcan-t-and-necessary-actuality-imply-self-atomicity-t]]). Now apply [[finitude-self-atomicity-and-pure-b-imply-necessary-b]].

BF can also be used directly. Write $\mathrm B$ for $\forall p^t\, .\,p\to\Box\Diamond p$. The lemma in the proof of that result gives a $q$ with $\Diamond q$, $q\le\Box q$, and $q\le\Box\neg p\lor\Box\Diamond p$ for every $p$. By BF at $t$, $\Box\forall p\, .\,q\to\Box\neg p\lor\Box\Diamond p$. So $q\le\mathrm B$, and that proof ends as before: $\Diamond\Box\Box\mathrm B$, and so $\Box\mathrm B$ by B for pure sentences.

## Sources

- **Codex via Kodsi, 30 Dec** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, settling finitely many propositions, 30 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/finitude-propositional-bf-and-pure-b-imply-necessary-b.yaml</code></p>
