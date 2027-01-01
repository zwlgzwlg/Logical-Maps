# Finitude ∧ BF (type t) ∧ B for pure sentences ⇒ □B

<p class='cert'>Result — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi.</p>

## Premises

- **Finitude.** Every type is finite: for every tuple of types, including a single type, the universal relation is finite.
- **BF (type t).** If every proposition necessarily has a property, then necessarily every proposition has it.
- **B for pure sentences.** The B instance for every closed sentence in the pure language.

## Conclusion

- **□B.** Necessarily, every true proposition is necessarily possible.

## Proof

Put $B=\forall p^t\,(p\to\Box\Diamond p)$ and $D(p)=\Box\neg p\lor\Box\Diamond p$. By S4, $D(p)$ persists and is always possible. For each finite property of propositions there is a possible persistent $q$ entailing $D(p)$ for each member $p$. Induct on its Frege cardinality, uniformly in the property. Start with $\top$. At a successor remove one member $p$, obtain $q$ for the rest and take $q\land D(p)$, possible by persistence of $q$. Apply this to all propositions. BF at $t$ gives $\Box\forall p\,(q\to D(p))$. Thus $q$ entails $\Box B$ and $\Diamond\Box B$ holds. The pure B instance for $\neg\Box B$ now gives $\Box B$ by contraposition and 4.

## Sources

- **Codex via Kodsi, 30 Dec** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, settling finitely many propositions, 30 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/finitude-propositional-bf-and-pure-b-imply-necessary-b.yaml</code></p>
