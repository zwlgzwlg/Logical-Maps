# Finitude ∧ Self-Atomicity (type t) ∧ B for pure sentences ⇒ □B

<p class='cert'>Result — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi.</p>

## Premises

- **Finitude.** Every type is finite: for every tuple of types, including a single type, the universal relation is finite.
- **Self-Atomicity (type t).** Every possible proposition is entailed by a self-atom: a possible proposition that necessarily, if true, is an atom, that is, one that entails that it is the actual world.
- **B for pure sentences.** The B instance for every closed sentence in the pure language.

## Conclusion

- **□B.** Necessarily, every true proposition is necessarily possible.

## Proof

Put $B=\forall p^t\,(p\to\Box\Diamond p)$. As in [[finitude-propositional-bf-and-pure-b-imply-necessary-b]], Finitude gives a possible persistent $q$ entailing $\Box\neg p\lor\Box\Diamond p$ for every present proposition $p$. If $q\land\neg B$ is possible, take a present self-atom $p$ below it. Where $p$ holds, $\Box\Diamond p$ holds and $p$ is an atom. Hence $p$ entails every truth there, by intersection, so each is necessarily possible. This contradicts $\neg B$. Thus $q$ entails $B$, giving $\Diamond\Box B$ by persistence. Pure B for $\neg\Box B$ gives $\Box B$ by contraposition and 4.

## Sources

- **Astra via Kodsi, 30 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, settling with self-atoms, 30 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/finitude-self-atomicity-and-pure-b-imply-necessary-b.yaml</code></p>
