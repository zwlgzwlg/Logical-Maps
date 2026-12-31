# B for pure sentences ∧ Arithmetic Necessitism ∧ Finite Rigidity ⇒ Finitude

<p class='cert'>Result — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; presentation by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; checked by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026.</p>

## Premises

- **B for pure sentences.** The B instance for every closed sentence in the pure language.
- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **Finite Rigidity.** Every rigid relation, including a proposition, is finite.

## Conclusion

- **Finitude.** Every type is finite: for every tuple of types, including a single type, the universal relation is finite.

## Proof

Suppose that there are infinitely many entities of some type $\sigma$. Then Potential Infinity holds at $\sigma$: every number counted at $\sigma$ could hold of some property ([[potential-infinity-forms]]). Write $P$ for this closed pure sentence. By B for pure sentences, $\Box\Diamond P$. But $\Diamond P\to P$ is a theorem of C (the same lemma), so it is necessary, and hence $\Box P$. This is the argument of [[potential-infinity-t-and-pure-b-imply-necessary-potential-infinity-t]], which applies at every type.

$\Box P$ is equivalent to $\Box I^*_\sigma$, the antecedent of Arithmetic Necessitism at $\sigma$. So $\mathbb N_\sigma$ is rigid, and by Finite Rigidity it is finite. But $I^*_\sigma$ holds, so $\operatorname{Suc}_\sigma$ is a bijection between $\mathbb N_\sigma$ and a subproperty of it that omits $\mathbf 0_\sigma$, which is impossible for a finite property ([[finite-subrelations-and-minimal-instances]]).

So there are finitely many entities of each type. For a tuple of types $\bar\sigma$, haecceities inject the tuples into the entities of type $\bar\sigma t$, so there are finitely many tuples too (the same lemma).

## Sources

- **Astra via Kodsi, 31 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Pure B and the finiteness of every type, 31 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/pure-b-arithmetic-necessitism-and-finite-rigidity-imply-finitude.yaml</code></p>
