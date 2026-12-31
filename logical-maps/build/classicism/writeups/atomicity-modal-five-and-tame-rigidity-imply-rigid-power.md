# Atomicity ∧ 5 ∧ Tame Rigidity ⇒ Rigid Power

<p class='cert'>Result — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; presentation by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; checked by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026.</p>

## Premises

- **Atomicity.** Every non-bottom entity of each relational type has an atom below it.
- **5.** Every possible proposition is necessarily possible.
- **Tame Rigidity.** Every weakly rigid relation, including a proposition, is rigid.

## Conclusion

- **Rigid Power.** If a relation is rigid, so is the property of being a rigid relation that entails it.

## Proof

Let $F^{\bar\sigma t}$ be rigid, and put $P:=\lambda X^{\bar\sigma t}\, .\,\operatorname{Rigid}(X)\land X\le F$. The proof of [[atomicity-and-rigid-comprehension-imply-rigid-power]] (Steps 0–3 of its write-up) shows that $P$ is rigid. It uses Rigid Comprehension in only two places, and 5 and Tame Rigidity can take over there.

*In Step 1*, $W$ is an atom of type $(\bar\sigma t)t$ with $W\le P$, and what is needed is a rigid relation coextensive with $Q:=\lambda\bar x\, .\,F[\bar x]\land D[\bar x]$, where $D:=\lambda\bar x\, .\,\Box\forall Y\, .\,WY\to Y[\bar x]$. By 5, $Q$ is itself rigid. For any $\bar x$, 4 and 5 give $\Box D[\bar x]\lor\Box\neg D[\bar x]$, and this disjunction is necessary if true, by 4. So by the weak inextensibility of $F$, $F\le\lambda\bar x\, .\,\Box D[\bar x]\lor\Box\neg D[\bar x]$. Hence the following hold necessarily. First, $Q$ is weakly persistent, since $F$ is persistent and $D[\bar x]\to\Box D[\bar x]$ by 4. Secondly, $Q$ is weakly inextensible. For suppose $\forall\bar x\, .\,Q[\bar x]\to\Box Z[\bar x]$, and let $F[\bar x]$. If $\Box D[\bar x]$, then $Q[\bar x]$, so $\Box Z[\bar x]$; otherwise $\Box\neg D[\bar x]$. Either way $\Box(D[\bar x]\to Z[\bar x])$. By the inextensibility of $F$, $F\le\lambda\bar x\, .\,D[\bar x]\to Z[\bar x]$, so $Q\le Z$.

*In Step 3*, $P$ has been shown to be weakly rigid, using Atomicity at $(\bar\sigma t)t$ in Step 2, and Rigid Comprehension serves only to give Tame Rigidity at $(\bar\sigma t)t$, which is now a premise.

## Notes

With [[nd-tame-rigidity-and-rigid-power-imply-weakly-rigid-power]] the same premises give Weakly Rigid Power, since 5 implies ND. (Astra's write-up also proved that directly.)

## Sources

- **Astra via Kodsi, 31 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Pulling back a rigid part with just one atom, 31 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/atomicity-modal-five-and-tame-rigidity-imply-rigid-power.yaml</code></p>
