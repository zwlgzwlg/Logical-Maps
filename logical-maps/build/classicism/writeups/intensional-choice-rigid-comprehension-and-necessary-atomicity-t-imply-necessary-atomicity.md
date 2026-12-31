# Intensional Choice ∧ Rigid Comprehension ∧ □Atomicity (type t) ⇒ □Atomicity

<p class='cert'>Result — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; presentation by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; checked by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026.</p>

## Premises

- **Intensional Choice.** If a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **Rigid Comprehension.** Every relation, including a proposition, is coextensive with a rigid one.
- **□Atomicity (type t).** Necessarily, every non-bottom proposition has an atom below it.

## Conclusion

- **□Atomicity.** Necessarily, every non-bottom entity of each relational type has an atom below it.

## Proof

Fix a relational type $\bar\sigma t$. By Rigid Comprehension at $(\bar\sigma t)t$ let $D$ be rigid and coextensive with $\lambda X^{\bar\sigma t}\, .\,\Box U(X)$, where $U(X):=\forall\bar x\,\bar y\, .\,X[\bar x]\land X[\bar y]\to\bar x=\bar y$. By 4 and the weak inextensibility of $D$, $\Box\forall X\, .\,DX\to\Box U(X)$.

(a) $\Box\forall\bar x\, .\,\exists X\, .\,DX\land X[\bar x]$. Let $M:=\lambda\bar x\, .\,\neg\exists X\, .\,DX\land X[\bar x]$. Necessarily, some $\bar x$ is such that $M[\bar x]$ if anything is, so Intensional Choice (polyadic form) gives a necessarily uniquely instantiated $G\le\lambda\bar x\, .\,(\exists\bar y\, .\,M[\bar y])\to M[\bar x]$. Then $\Box U(G)$, so $DG$, and $\Box DG$. If possibly $M$ is instantiated, then possibly the instance $\bar x$ of $G$ has $M[\bar x]$, although $DG\land G[\bar x]$: a contradiction.

(b) Since $\Box\operatorname{Rigid}(D)$ and (a) begins with $\Box$, it now suffices to derive Atomicity at $\bar\sigma t$ from (a), the rigidity of $D$, $\forall X\, .\,DX\to\Box U(X)$ and Atomicity (type $t$), and to necessitate the derivation. Let $F^{\bar\sigma t}\ne\bot$. Some $X$ with $DX$ has $X\land F\ne\bot$. Otherwise the weak inextensibility of $D$ gives $\Box\forall X\, .\,DX\to\neg\exists\bar x\, .\,X[\bar x]\land F[\bar x]$, and then $F=\bot$ by (a). Let $w$ be an atom with $w\le\exists\bar x\, .\,X[\bar x]\land F[\bar x]$, and put $V:=\lambda\bar x\, .\,w\land X[\bar x]\land F[\bar x]$. Then $\bot\ne V\le F$. For any $Y^{\bar\sigma t}$, $w$ entails $\exists\bar x\, .\,V[\bar x]\land Y[\bar x]$ or its negation. In the first case $V\le Y$, since $\Box U(X)$ makes the instance of $V$ necessarily unique; in the second $V\le\neg Y$. So $V$ is an atom.

## Notes

The argument shows more: Intensional Choice and Rigid Comprehension imply that necessarily, if Atomicity (type $t$) holds, then so does Atomicity. The unboxed version needs no Rigid Comprehension: [[atomicity-t-and-intensional-choice-imply-atomicity]].

## Sources

- **Astra via Kodsi, 31 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Partial singletons and binary partitions, 31 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/intensional-choice-rigid-comprehension-and-necessary-atomicity-t-imply-necessary-atomicity.yaml</code></p>
