# Analytic Necessitism ∧ □Potential Infinity (type e) ∧ Potential Infinity (type t) ⇒ □Potential Infinity (type t)

<p class='cert'>Result — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; presentation by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; checked by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026.</p>

## Premises

- **Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **□Potential Infinity (type e).** Necessarily, for every natural number there could be at least that many individuals.
- **Potential Infinity (type t).** For every natural number, there could be at least that many propositions: each number counted at type $t$ possibly holds of some property of propositions.

## Conclusion

- **□Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.

## Proof

Suppose, for a contradiction, that Potential Infinity (type $t$) could fail. Necessarily, if it fails, so does the Axiom of Infinity (type $t$) ([[axiom-of-infinity-t-implies-potential-infinity-t]]); and Potential Infinity (type $e$) is necessary. So, by part (1) of the proof of [[analytic-necessitism-finite-rigidity-and-potential-infinity-e-imply-axiom-of-infinity-t]], there could be a real number structure at the type $((et)t)t$. By Analytic Necessitism there is one; let $D$ be its numbers, $X$ its reals and $E$ its membership relation.

This structure can be copied to the type $((tt)t)t$. By Potential Infinity (type $t$), zero is not a successor and successor is injective on $\mathbb N_t$ ([[potential-infinity-forms]]). So some relation $f$ is a bijection between $\mathbb N_t$ and $D$ that takes zero to zero and successors to successors, as in the proof of [[real-structures-isomorphic]]. For $x$ in $X$ put $A_x:=\lambda n\, .\,\exists d\, .\,(fn)d\land(Ed)x$. Take as numbers the haecceities $H_n$ of the numbers $n$ in $\mathbb N_t$, with zero $H_{\mathbf 0}$ and with $H_{\operatorname{Suc}n}$ the successor of $H_n$; take as reals the $A_x$, and let $H_n$ be a member of $A_x$ when $A_xn$. The conditions on the numbers carry over from $\mathbb N_t$. If $A_x$ and $A_y$ have the same members, then so do $x$ and $y$, so $x=y$. For any property $Y$, some $x$ in $X$ has as members just the $d$ with $\exists n\, .\,(fn)d\land YH_n$, and then the members of $A_x$ are just the $H_n$ with $YH_n$.

So there is a real number structure at $((tt)t)t$. By Analytic Necessitism, now at this type, there is a rigid one that is necessarily a real number structure. As the type is built from $t$ alone, □Potential Infinity (type $t$) follows, as in the second paragraph of the proof of [[analytic-necessitism-countable-boolean-completeness-and-potential-infinity-t-imply-necessary-potential-infinity-t]].

## Sources

- **Astra via Kodsi, 31 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, At a point with finitely many propositions, 31 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/analytic-necessitism-necessary-potential-infinity-e-and-potential-infinity-t-imply-necessary-potential-infinity-t.yaml</code></p>
