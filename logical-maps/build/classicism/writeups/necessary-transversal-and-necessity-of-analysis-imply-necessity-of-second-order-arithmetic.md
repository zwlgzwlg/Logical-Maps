# □Transversal ∧ Necessity of Analysis ⇒ Necessity of Second-Order Arithmetic

<p class='cert'>Result — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi.</p>

## Premises

- **□Transversal.** Necessarily, there is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.
- **Necessity of Analysis.** Every first-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each first-order analytical sentence.

## Conclusion

- **Necessity of Second-Order Arithmetic.** At each type, all possible Peano structures agree on each sentence of second-order arithmetic, with sets of numbers read directly as properties.

## Proof

At a world with Transversal, let $\mathfrak N$ be a Peano structure at $\sigma$. Build a real number structure at $\sigma t$. Take the singleton properties of the numbers as numbers, carrying zero and successor across by the singleton map. Induction holds by pulling back each property of the copies. As reals take those members of the transversal whose current instances are all numbers of $\mathfrak N$. Let the copy of $n$ belong to $P$ just when $Pn$. Each property on the copies pulls back to a property of the original numbers, extended by false elsewhere, so has just one representative. Thus fullness and extensionality hold. By [[peano-property-invariance]], each second-order arithmetical sentence agrees with the first-order analytical sentence reading its set variables as reals. This local comparison uses just Transversal at $\sigma$. Necessitate the discharged implication and apply K with □Transversal. Necessity of Analysis at the fixed type $\sigma t$ now gives the required disjunction at $\sigma$.

## Notes

This extends [[necessary-transversal-and-necessity-of-analysis-imply-necessity-of-arithmetic]] to the set quantifiers. The representative need only work at the world in question.

## Sources

- **Codex via Kodsi, 26 Dec** — Representing sets of numbers by a transversal, OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/necessary-transversal-and-necessity-of-analysis-imply-necessity-of-second-order-arithmetic.yaml</code></p>
