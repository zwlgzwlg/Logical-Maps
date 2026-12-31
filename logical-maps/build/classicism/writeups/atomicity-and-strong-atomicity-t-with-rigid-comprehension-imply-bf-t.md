# Atomicity ∧ Strong Atomicity (type t) ∧ Rigid Comprehension ⇒ BF (type t)

<p class='cert'>Result — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; presentation by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; checked by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026.</p>

## Premises

- **Atomicity.** Every non-bottom entity of each relational type has an atom below it.
- **Strong Atomicity (type t).** Every possible proposition is entailed by a strong atom, one that is possible and necessarily entails every proposition or its negation.
- **Rigid Comprehension.** Every relation, including a proposition, is coextensive with a rigid one.

## Conclusion

- **BF (type t).** If every proposition necessarily has a property, then necessarily every proposition has it.

## Proof

We prove the dual form of BF (type $t$). Let $G^{tt}$ be such that $\Diamond\exists p\, .\,Gp$. By Atomicity at $tt$ let $W$ be an atom with $W\le G$. By Rigid Comprehension at $tt$ let $C_1$ and $C_2$ be rigid and coextensive with $\lambda v\, .\,W\le(\lambda p\, .\,v\le p)$ and $\lambda v\, .\,W\le(\lambda p\, .\,v\le\neg p)$ respectively, and put $q_i:=\exists v\, .\,C_iv\land v$.

(a) $\Box(q_1\lor q_2)$. Let $v$ be a strong atom. Then $\Box\forall p\, .\,v\le p\lor v\le\neg p$, so if $W$ does not entail $\lambda p\, .\,v\le p$, then, being an atom, it entails $\lambda p\, .\,v\le\neg p$. Hence $C_1v$ or $C_2v$. Since $C_1$ and $C_2$ are persistent, $v\le q_1$ or $v\le q_2$. So every strong atom entails $q_1\lor q_2$, and the dual form of Strong Atomicity (type $t$) gives (a).

(b) $W\le\lambda p\, .\,p=q_1$. If $C_1v$, then $W\le\lambda p\, .\,v\le p$, which is necessary by 4. So the weak inextensibility of $C_1$ gives $\Box\forall v\, .\,C_1v\to\forall p\, .\,Wp\to v\le p$, and likewise $\Box\forall v\, .\,C_2v\to\forall p\, .\,Wp\to v\le\neg p$. Now suppose, possibly, that $Wp$. Then every $v$ with $C_1v$ has $\Box(v\to p)$, so by the inextensibility of $C_1$, $\Box\forall v\, .\,C_1v\to(v\to p)$, that is, $q_1\le p$. Likewise $q_2\le\neg p$. With (a), $p=q_1$.

Since $W\ne\bot$, $\Diamond Wq_1$ by (b), and so $\Diamond Gq_1$.

## Notes

Atomicity and Rigid Comprehension are used only at type $tt$. The same argument shows, for any relational type $\tau$, that Strong Atomicity at $\tau$ with Atomicity and Rigid Comprehension at $\tau t$ gives BF at $\tau$.

## Sources

- **Astra via Kodsi, 31 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Atomic answers at a higher type, 31 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/atomicity-and-strong-atomicity-t-with-rigid-comprehension-imply-bf-t.yaml</code></p>
