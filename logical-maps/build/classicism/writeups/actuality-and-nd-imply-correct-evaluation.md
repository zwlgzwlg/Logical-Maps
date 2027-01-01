# Actuality ∧ ND ⇒ Actuality Operator

<p class='cert'>Result — Source: Misc.; produced by OpenAI Codex, prompted by Daniel Kodsi, 22 October 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi.</p>

## Premises

- **Actuality.** There is a true proposition that entails every true proposition.
- **ND.** Distinct things of any type are necessarily distinct.

## Conclusion

- **Actuality Operator.** There is an operator ‘actually’ such that ‘actually $p$’ is necessarily true if $p$ is true here and necessarily false if $p$ is false here.

## Proof

Take a witness $w$ to Actuality and put $A=\lambda p^t\, .\,w\le p$. Since $w$ is true it differs from $\bot$, and ND at $t$ keeps it distinct from $\bot$ at every accessible world. If $p$ is true, $w\le p$ holds and persists by 4, giving $Ap=\top$. If $p$ is false, $w\le\neg p$ holds and persists. Then $w\le p$ cannot hold anywhere accessible, since that would give $w=\bot$ there. Thus $Ap=\bot$.

## Revisions

- **2027-01-01** (OpenAI Codex (GPT-6), prompted by Daniel Kodsi) — (minor) Matched the notation and terminology of Actuality Operator.

## Sources

- **Codex via Kodsi, 22 Oct** — OpenAI Codex, prompted by Daniel Kodsi, A strict hierarchy of actual-truth evaluators, 22 October 2026.

<p class='cert'>Record: <code>topics/classicism/results/actuality-and-nd-imply-correct-evaluation.yaml</code></p>
