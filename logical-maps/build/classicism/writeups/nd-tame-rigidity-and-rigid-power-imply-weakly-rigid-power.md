# ND ∧ Tame Rigidity ∧ Rigid Power ⇒ Weakly Rigid Power

<p class='cert'>Result — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; presentation by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; checked by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026.</p>

## Premises

- **ND.** Distinct things of any type are necessarily distinct.
- **Tame Rigidity.** Every weakly rigid relation, including a proposition, is rigid.
- **Rigid Power.** If a relation is rigid, so is the property of being a rigid relation that entails it.

## Conclusion

- **Weakly Rigid Power.** If a relation is weakly rigid, so is the property of being a weakly rigid relation that entails it.

## Proof

Let $F^{\bar\sigma t}$ be weakly rigid. By Tame Rigidity it is rigid. Put $P_F:=\lambda X\, .\,\operatorname{WeaklyRigid}(X)\land X\le F$ and $R_F:=\lambda X\, .\,\operatorname{Rigid}(X)\land X\le F$. The write-up of [[distinctness-necessary-t-and-inextensible-comprehension-imply-weakly-rigid-power]] contains two lemmas that do not use its comprehension premise. By its Lemma 3, which uses ND at type $t$, distinct instances of the weakly rigid $F$ are necessarily distinct, and this holds necessarily. By its Lemma 6, a theorem of C about rigid relations with that property, necessarily every weakly rigid $X\le F$ is rigid. The converse holds by T, so $P_F$ and $R_F$ are necessarily coextensive, and $P_F=R_F$ by [[intensionality-r|Intensionality]]. Rigid Power says that $R_F$ is rigid. So $P_F$ is rigid, and in particular weakly rigid.

## Notes

ND is used only at type $t$, Tame Rigidity and Rigid Power only at the type of $F$. Without ND the implication fails: see [[tame-rigidity-and-rigid-power-imply-weakly-rigid-power]].

## Sources

- **Astra via Kodsi, 31 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Rigid fields and weakly rigid parts, 31 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/nd-tame-rigidity-and-rigid-power-imply-weakly-rigid-power.yaml</code></p>
