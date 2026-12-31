# Atomicity (type t) ∧ Boolean Completeness ∧ Intensional Choice ⇒ □Transversal

<p class='cert'>Result — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; presentation by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; checked by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026.</p>

## Premises

- **Atomicity (type t).** Every non-bottom proposition has an atom below it.
- **Boolean Completeness.** Every property of entities of a relational type has a greatest lower bound in that type.
- **Intensional Choice.** If a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.

## Conclusion

- **□Transversal.** Necessarily, there is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.

## Proof

Fix $\sigma$ and put $\rho:=\sigma t$. By Boolean Completeness at $\rho t$, let $J$ be the least upper bound of the properties $D_{a,U}:=\lambda V^\rho\, .\,a\land V=U$, where $a$ is an atom of type $t$ and $U^\rho\le\lambda x\, .\,a$. It is enough to show that necessarily every property of type $\rho$ is coextensive with exactly one instance of $J$.

*At most one.* First, necessarily, coextensive instances of $D_{a,U}$ and $D_{b,V}$ are identical. Distinct atoms are incompatible, so we may suppose that $a=b$. If $\Diamond(a\land U\equiv V)$, then $a\le(U\equiv V)$, as $a$ is an atom. Since $U$ and $V$ are necessarily empty if $a$ is false, $U=V$ by [[intensionality-r|Intensionality]], and necessarily so. The same now holds of $J$ and each $D_{b,V}$, since $\lambda X\, .\,\forall Y\, .\,D_{b,V}Y\land X\equiv Y\to X=Y$ is an upper bound of the properties joined. For the same reason, it holds of $J$ and $J$.

*At least one.* Let $\operatorname{Miss}(V):=\neg\exists W\, .\,JW\land W\equiv V$, and suppose that $\Diamond\exists V\, .\,\operatorname{Miss}(V)$. By Atomicity at $t$ some atom $a$ entails $\exists V\, .\,\operatorname{Miss}(V)$. So $\lambda V\, .\,a\to\operatorname{Miss}(V)$ is necessarily instantiated. Intensional Choice at $\rho$ gives a $G$ that entails it and is necessarily uniquely instantiated. Put $U:=\lambda x\, .\,a\land\exists V\, .\,GV\land Vx$. As $D_{a,U}\le J$, $\Box(a\to JU)$. But necessarily, if $a$, then $U$ is coextensive with the one instance $V$ of $G$, and $\operatorname{Miss}(V)$. So $a$ is impossible, a contradiction.

## Sources

- **Astra via Kodsi, 31 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Joins and the choice of representatives, 31 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/atomicity-t-boolean-completeness-and-intensional-choice-imply-necessary-transversal.yaml</code></p>
