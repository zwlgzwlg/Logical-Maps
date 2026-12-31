# Arithmetic Necessitism ∧ □Potential Infinity (type e) ∧ Potential Infinity (type t) ⇒ Possible Infinity (type t)

<p class='cert'>Result — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; simplified proof and presentation by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; checked by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026.</p>

## Premises

- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **□Potential Infinity (type e).** Necessarily, for every natural number there could be at least that many individuals.
- **Potential Infinity (type t).** For every natural number, there could be at least that many propositions: each number counted at type $t$ possibly holds of some property of propositions.

## Conclusion

- **Possible Infinity (type t).** Possibly there are not finitely many propositions: the Axiom of Infinity at this type, under a diamond.

## Proof

We show that $\mathbb N_t$ is weakly inextensible. Potential Infinity (type $t$) then gives Possible Infinity (type $t$), by [[potential-infinity-and-possible-infinity]].

Let $M$ be the least relation that holds between $\mathbf 0_e$ and $\mathbf 0_t$, and between $\operatorname{Suc}_em$ and $\operatorname{Suc}_tn$ whenever $(Mm)n$. □Potential Infinity (type $e$) says that necessarily zero is not a successor and successor is injective on $\mathbb N_e$ ([[potential-infinity-forms]]). So the following hold necessarily.

- $M$ holds only between numbers, and each number counted at $e$ bears it to exactly one number counted at $t$, by induction on $\mathbb N_e$: whenever $(Mm)n$, either $m$ and $n$ are both zero, or they are successors of some $m^\prime$ and $n^\prime$ with $(Mm^\prime)n^\prime$, and $m$ determines which case holds and what $m^\prime$ is.
- Each number counted at $t$ is borne $M$ by a number counted at $e$, by induction on $\mathbb N_t$.

Also, if $(Mm)n$ then $\Box(Mm)n$, since the relation $\lambda m\,n\, .\,\Box(Mm)n$ satisfies the two closure conditions that define $M$.

Now suppose that $\Box Zn$ for every $n$ in $\mathbb N_t$. Let $m$ be in $\mathbb N_e$, and let $(Mm)n$. Then $\Box(Mm)n$ and $\Box Zn$, and necessarily $m$ bears $M$ to nothing else, so $\Box\forall k\, .\,(Mm)k\to Zk$. By Arithmetic Necessitism $\mathbb N_e$ is rigid, so $\Box\forall m\in\mathbb N_e\, .\,\forall k\, .\,(Mm)k\to Zk$. Since necessarily every number counted at $t$ is borne $M$ by a number counted at $e$, $\mathbb N_t\le Z$.

## Notes

The premises that make $\mathbb N_t$ weakly inextensible are necessary if true, so Arithmetic Necessitism and □Potential Infinity (type $e$) make $\mathbb N_t$ rigid, with no assumption about how many propositions there could be. The same argument applies to the numbers counted at any type.

## Sources

- **Astra via Kodsi, 31 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, At a point with finitely many propositions, 31 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/arithmetic-necessitism-necessary-potential-infinity-e-and-potential-infinity-t-imply-possible-infinity-t.yaml</code></p>
