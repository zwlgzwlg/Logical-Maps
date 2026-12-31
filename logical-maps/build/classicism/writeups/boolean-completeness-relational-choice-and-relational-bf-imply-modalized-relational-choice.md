# Boolean Completeness ∧ Relational Choice ∧ BF (relational types) ⇒ Modalized Relational Choice

<p class='cert'>Result — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; presentation by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; checked by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026.</p>

## Premises

- **Boolean Completeness.** Every property of entities of a relational type has a greatest lower bound in that type.
- **Relational Choice.** Every serial binary relation has a functional subrelation.
- **BF (relational types).** The Barcan Formula at every relational type, that is, at every type other than e.

## Conclusion

- **Modalized Relational Choice.** Every necessarily serial relation is entailed by a necessarily functional relation.

## Proof

The proof is that of [[boolean-completeness-relational-choice-and-intensional-choice-imply-modalized-relational-choice]], which uses Intensional Choice only to show that if $\Diamond\exists y^\tau\, .\,Py$, then some $G^{\tau t}$ necessarily has at most one instance and $\Diamond\exists y\, .\,Py\land Gy$. This follows from BF at $\tau t$, a relational type even if $\tau$ is $e$. Let $\operatorname{Uniq}(Q):=\forall y\,z\, .\,Qy\land Qz\to y=z$. Necessarily, if $Py$, then the haecceity $H_y$ has $\operatorname{Uniq}(H_y)\land\exists z\, .\,Pz\land H_yz$. So by BF some $Q^{\tau t}$ has $\Diamond(\operatorname{Uniq}(Q)\land\exists z\, .\,Pz\land Qz)$. Put $G:=\lambda y\, .\,Qy\land\operatorname{Uniq}(Q)$.

## Sources

- **Codex via Kodsi, 30 Dec** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, maximal partial selections, 30 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/boolean-completeness-relational-choice-and-relational-bf-imply-modalized-relational-choice.yaml</code></p>
