# Vicinity ∧ Truths are two-hat necessary ⇒ Actuality

<p class='cert'>Result — Source: Misc.; produced by Cian Dorr, 31 December 2026 (the claim and the witness, which is Christopher Sun's, 19 October 2026); Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, the written proof; recorded by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026.</p>

## Premises

- **Vicinity.** There is a true proposition that entails the possibility of each true proposition.
- **Truths are two-hat necessary.** Every truth is two-hat necessary.

## Conclusion

- **Actuality.** There is a true proposition that entails every true proposition.

## Proof

Let $v$ witness [[vicinity]], and let $s:=v\land\forall r\, .\,r\to v\le\Diamond r$, the proposition that $v$ witnesses Vicinity. So $s$ is true; we show that it witnesses [[actuality]]. Let $p$ be true. Since truths are two-hat necessary, there is a true $q$ with $\Diamond_{\ne}q\le p$, so it is enough to show that $s\le\Diamond_{\ne}q$. By the definition of $\Box_{\ne}$, $\Diamond_{\ne}q$ is $\forall r\, .\,r\to\Diamond(q\land\Diamond r)$. Now $q\land v$ is true, so $v\le\Diamond(q\land v)$, and hence $s\le\Diamond(q\land v)$. Also, by the definition of $s$, $s\le\forall r\, .\,r\to\Box(v\to\Diamond r)$. Since $\Diamond(q\land v)$ and $\Box(v\to\Diamond r)$ together entail $\Diamond(q\land\Diamond r)$, it follows that $s\le\forall r\, .\,r\to\Diamond(q\land\Diamond r)$, as required.

## Notes

Without the hypothesis on truths, the proof shows that $s$ entails every two-hat necessary proposition, which is the two-hat necessity form of [[vicinity]]. This result replaces one of 24 December 2026 by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, which had Truths are 5-necessary in place of Truths are two-hat necessary. That result follows from this one, since the two premises are equivalent given Vicinity: see [[vicinity-implies-five-implies-two-hat]] and [[five-implies-two-hat-and-truth-implies-five-imply-truth-implies-two-hat]].

## Sources

- **Dorr 31 Dec** — Cian Dorr, observation of 31 December 2026.
- **Sun 19 Oct** — Christopher Sun, argument sent to Cian Dorr on 19 October 2026, for the 5-necessity form of Vicinity, whose witness is used.
- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Vicinity and 5-necessity of truths imply Actuality, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/vicinity-and-truths-are-two-hat-necessary-imply-actuality.yaml</code></p>

## Paper references

- **Background: The Bounds of Possibility.** Dorr, Cian, John Hawthorne, and Juhani Yli-Vakkuri (2021). The Bounds of Possibility. Oxford University Press. Appendix D, Narrower Modalities in Higher-Order S4, pp. 400–409; locators follow the OUP corrected proof dated 9 May 2024. Its background logic HS4 (a primitive S4 operator over higher-order logic) is read into C by interpreting the primitive box as $\lambda p\, .\,p=\top$, under which every theorem of HS4 is a theorem of C. — Appendix D, pp. 400–409. Definition of the hat operation.
