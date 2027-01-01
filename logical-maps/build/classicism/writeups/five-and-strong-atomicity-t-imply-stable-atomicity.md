# 5 ∧ Strong Atomicity (type t) ⇒ Stable Atomicity

<p class='cert'>Result — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi.</p>

## Premises

- **5.** Every possible proposition is necessarily possible.
- **Strong Atomicity (type t).** Every possible proposition is entailed by a strong atom, one that is possible and necessarily entails every proposition or its negation.

## Conclusion

- **Stable Atomicity.** Every possible proposition is entailed by a proposition that is necessarily an atom.

## Proof

Given a possible $p$, take a strong atom $w\le p$. By 5, $\Diamond w$ gives $\Box\Diamond w$. The other clause of [[strong-atoms|strong atomicity]] already says that $w$ necessarily decides every proposition. Thus necessarily $w$ is possible and decides every proposition, which gives $\Box\operatorname{Atom}_t(w)$. Only the witness's own instance of 5 is used.

## Notes

Related argument in [[five-and-strong-atomicity-t-imply-necessary-b]], from Cian Dorr's observation that 5 preserves the possibility of the strong atom.

## Sources

- **Codex via Kodsi, 26 Dec** — Keeping the witness to Strong Atomicity possible, OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/five-and-strong-atomicity-t-imply-stable-atomicity.yaml</code></p>
