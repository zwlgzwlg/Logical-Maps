# Atomicity (type t) ∧ □Rigid Comprehension ∧ Rigid Power ⇒ Atomicity

<p class='cert'>Result — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; presentation by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; checked by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026.</p>

## Premises

- **Atomicity (type t).** Every non-bottom proposition has an atom below it.
- **□Rigid Comprehension.** Necessarily, every relation, including a proposition, is coextensive with a rigid one.
- **Rigid Power.** If a relation is rigid, so is the property of being a rigid relation that entails it.

## Conclusion

- **Atomicity.** Every non-bottom entity of each relational type has an atom below it.

## Proof

Let $P^{\bar\sigma t}\ne\bot$. By Atomicity (type $t$) let $w$ be an atom with $w\le\exists\bar x\, .\,P[\bar x]$. By Rigid Comprehension at $(\bar\sigma t)t$ let $A$ be rigid and coextensive with $\lambda X^{\bar\sigma t}\, .\,\top$; so $\Box AX$ for every $X$. For $Z^{(\bar\sigma t)t}$ put $D_Z:=\lambda\bar x\, .\,w\land P[\bar x]\land\forall X\, .\,AX\to(ZX\leftrightarrow X[\bar x])$.

*If $D_Z\ne\bot$, then $D_Z$ is an atom below $P$.* Let $X^{\bar\sigma t}$. As $w$ is an atom, $w\le ZX$ or $w\le\neg ZX$. Since $\Box AX$, $D_Z\le X$ in the first case and $D_Z\le\neg X$ in the second.

*Some $Z$ has $D_Z\ne\bot$.* Put $B:=\lambda Z\, .\,\operatorname{Rigid}(Z)\land Z\le A$, which is rigid by Rigid Power at $(\bar\sigma t)t$. Since $\Diamond w$, possibly $w$ is true and $P[\bar y]$ for some $\bar y$. Suppose so. By □Rigid Comprehension some rigid $Z$ is coextensive with $\lambda X\, .\,AX\land X[\bar y]$. As $A$ is persistent, the inextensibility of $Z$ gives $Z\le A$. So $BZ$, and $D_Z[\bar y]$. This shows that $\Diamond\exists Z\, .\,BZ\land\exists\bar x\, .\,D_Z[\bar x]$. Now if $D_Z=\bot$ for every $Z$ with $BZ$, then $\forall Z\, .\,BZ\to\Box\neg\exists\bar x\, .\,D_Z[\bar x]$, and the weak inextensibility of $B$ gives $\Box\forall Z\, .\,BZ\to\neg\exists\bar x\, .\,D_Z[\bar x]$, a contradiction.

## Sources

- **Astra via Kodsi, 31 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, An atom from a rigid part, 31 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/atomicity-t-necessary-rigid-comprehension-and-rigid-power-imply-atomicity.yaml</code></p>
