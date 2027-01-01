# Uniform Rigid Comprehension ⇒ ND

<p class='cert'>Result — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi.</p>

## Premises

- **Uniform Rigid Comprehension.** At each relational type, one operation assigns to every relation a rigid relation with the same current extension.

## Conclusion

- **ND.** Distinct things of any type are necessarily distinct.

## Proof

Take the operation $R$ just at $t$. By [[rigidity-predicates|persistence]], a true rigid proposition is necessary. By inextensibility a false rigid proposition entails $\bot$. Hence $R$ sends truths to $\top$ and falsehoods to $\bot$. For distinct $a,b$ of any type put $p=(a=b)$. The identities $Rp=\bot$ and $R\top=\top$ persist by [[identity-necessary-r|NI]]. If $a=b$ ever held, it would be necessary there by NI, making $p=\top$ there by Intensionality. This would give $\bot=\top$. Thus $\Box(a\ne b)$.

## Sources

- **Codex via Kodsi, 26 Dec** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, uniform version of Rigid Comprehension, 26 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/uniform-rigid-comprehension-implies-nd.yaml</code></p>
