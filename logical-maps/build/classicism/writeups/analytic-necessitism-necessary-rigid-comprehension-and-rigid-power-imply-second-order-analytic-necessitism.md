# Analytic Necessitism ∧ □Rigid Comprehension ∧ Rigid Power ⇒ Second-Order Analytic Necessitism

<p class='cert'>Result — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; presentation by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; checked by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026.</p>

## Premises

- **Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **□Rigid Comprehension.** Necessarily, every relation, including a proposition, is coextensive with a rigid one.
- **Rigid Power.** If a relation is rigid, so is the property of being a rigid relation that entails it.

## Conclusion

- **Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.

## Proof

Suppose that there could be a real number structure at $\sigma$. By Analytic Necessitism there is a rigid one $\mathfrak R=(N,0,S,X,E)$ with $\Box\operatorname{Real}_\sigma(\mathfrak R)$. It is enough to find a represented power of each arity $k$. Put $D:=\lambda u\, .\,Nu\lor Xu$ and $D^k:=\lambda\bar u\, .\,\bigwedge_{i\le k}Du_i$.

*$D^k$ is rigid.* $D$ is a union of two rigid properties, so it is rigid, and necessarily so ([[rigid-necessary]]). So $D^k$ is persistent. For inextensibility, argue necessarily, and suppose that $\forall\bar u\, .\,D^k[\bar u]\to\Box Z[\bar u]$. If $u_1,\ldots,u_{k-1}$ are instances of $D$, then $\Box\forall u_k\, .\,Du_k\to Z[\bar u]$, by the weak inextensibility of $D$. Repeating this for $u_{k-1},\ldots,u_1$ in turn gives $D^k\le Z$.

*The power.* Put $\mathcal P_k:=\lambda Q\, .\,\operatorname{Rigid}(Q)\land Q\le D^k$. By Rigid Power, $\mathcal P_k$ is rigid. Its instances are rigid relations that hold only of numbers and reals of $\mathfrak R$. It remains to show that, necessarily, every $k$-ary relation $R$ agrees with an instance of $\mathcal P_k$ on the numbers and reals. By □Rigid Comprehension, necessarily some rigid $Q$ is coextensive with $\lambda\bar u\, .\,D^k[\bar u]\land R[\bar u]$. Every instance of $Q$ is an instance of $D^k$, and necessarily one, as $D^k$ is persistent. So $Q\le D^k$ by the weak inextensibility of $Q$. So $\mathcal P_kQ$, and $Q$ agrees with $R$ on the instances of $D^k$.

## Sources

- **Astra via Kodsi, 31 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Real carriers and rigid powers, 31 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/analytic-necessitism-necessary-rigid-comprehension-and-rigid-power-imply-second-order-analytic-necessitism.yaml</code></p>
