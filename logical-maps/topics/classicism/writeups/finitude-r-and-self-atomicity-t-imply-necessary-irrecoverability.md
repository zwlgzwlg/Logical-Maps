# Two applications of internally finite families of propositions

## 1. A finite cover by propositions witnessing Vicinity gives necessary Irrecoverability

**Map consequence.** Local Finitude and local Self-Atomicity at $t$ imply necessary Irrecoverability. Even finiteness of the proposition sort suffices in place of Finitude at all types.

**Short proof from the map.** With Finitude, [[rigid-comprehension-and-self-atomicity-t-imply-necessary-self-atomicity-t|the propositional result]] gives necessary Self-Atomicity at $t$ via Rigid Comprehension. Thus necessarily each atom is a self-atom, since a nonzero self-atom below an atom equals it. The [[finitude-and-atoms-are-self-atoms-t-imply-irrecoverability|local theorem of Dorr]] now applies at every accessible point. Necessitate its conditional and use the [[finitude-r|necessitated form of Finitude]] on each required instance. For the stronger proposition-sort-only claim use the following argument.

In particular, if $t$ is finite and every atom at $t$ is strong, each
possible proposition has an atom below it by
[[finite-subrelations-and-minimal-instances|finite minimization]].
Each such atom is a self-atom, so the following argument covers this
case too. GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, proved this
case on 24 December 2026 using the
[stable cover lemma](strong-atomicity-and-rigid-comprehension-imply-necessary-strong-atomicity.html).

**General rule.** Put
$$
G(x)=\Box\bigl(x\to\forall q\,(q\to x\le\Diamond q)\bigr),\qquad
C(F,p)=\forall b\bigl((\forall x\,(Fx\to x\le b))\to p\le b\bigr).
$$
Here $x,p,q,b$ are propositions, $F$ has type $tt$ and $x\le b$ means $\Box(x\to b)$. Assume just one finite $F$ with $C(F,\top)$ and $\forall x(Fx\to G(x))$. Then
$$
\Box\forall p\Bigl(\Diamond p\to
\Diamond\bigl(p\land\forall q\,(q\to\Box(p\to\Diamond q))\bigr)\Bigr).
$$
This strengthens [[irrecoverability|necessary Irrecoverability]] by T and 4. Each self-atom satisfies $G$ since wherever it holds it entails every local truth. If $t$ is finite and Self-Atomicity holds, take $F$ to consist of the self-atoms. Any upper bound other than top would miss a self-atom below its complement.

**Local induction.** Induct on the count of $F$, universally over $F,p$ with $C(F,p)$, all members satisfying $G$, and $\Diamond p$. The goal is the displayed consequent of $\Diamond p$ without moving to another evaluation point first. For the empty family bottom is an upper bound, impossible. In the successor step remove the witnessing $x$ and set $p'=p\land\Box(p\to\neg x)$.

* If $\Diamond p'$, the smaller family covers $p'$. Indeed for any upper bound $b$ of that family, $b\lor x$ bounds $F$, so $p\le b\lor x$ and $p'\le b$. Induction supplies the desired possibility for $p'$. Where $p'$ holds, 4 gives $\Box(p\to p')$, so the same witness works for $p$.
* Otherwise $\Box(p\to\Diamond(p\land x))$. By $\Diamond p$ and transitivity we can visit $p\land x$, where the displayed box still holds. Every truth $q$ there satisfies $x\le\Diamond q$ by $G(x)$. Thus $\Box(p\to\Diamond q)$ by 4. This uses $q$ only where it is quantified.

**Preserving the cover.** Choose a rigid $A$ currently coextensive with $F$. The [[rigidity|finite representative lemma]] gives $\Box\mathrm{Fin}(A)$. Weak inextensibility against $G$ gives $\Box\forall x(Ax\to G(x))$ because $G(x)\to\Box G(x)$. Every current $F$-member entails $U=\exists x(Ax\land x)$ by persistence of $A$, so $C(F,\top)$ gives $\Box U$. At any accessible point, for **any** local upper bound $b$ of the current $A$-members, weak inextensibility there against $\lambda x.(x\to b)$ gives $\Box\forall x(Ax\to(x\to b))$. With $\Box U$ this yields $\Box b$. Hence the local induction applies at every such point. This transfer allows the family and its bound to have fresh members and parameters.

## 2. Potential infinity anywhere forces infinitely many propositions under Finite Weak Inextensibility

**Map consequences.** For each $\sigma=e,t$, Finite Weak Inextensibility and Potential Infinity at $\sigma$ imply the Axiom of Infinity at $t$. Boxing both premises gives the boxed conclusion. The local proof uses only the instance of Finite Weak Inextensibility for unary predicates on $\nu_\sigma=(\sigma t)t$.

If the universal property of propositions were finite, its subproperty of truths would be finite. Every finite property of truths has a true lower bound. Induct internally on the count, using top at zero and meeting the previous bound with the removed truth at a successor. Thus some true $a$ entails every truth.

For **any** sort $\nu$ the property $F=\lambda u^\nu.a$ is weakly inextensible. Indeed a qualifying test $Z$ gives $\forall u\,\Box Zu$, hence the current truth $\forall u\,Zu$. The lower bound $a$ entails that entire truth, giving $F\le Z$ without Barcan. So the corresponding finite-weak-inextensibility instance makes the whole $\nu$ domain finite by current coextension.

For $\nu=\nu_\sigma$ its [[arithmetic|number subfield]] is therefore finite. Potential Infinity gives an injective successor on it missing zero, contrary to [[finitude-and-potential-infinity-e-incompatible|internal Dedekind finiteness]]. This proves the local implication. Necessitate the conditional and apply K for the boxed one. With both boxes, nowhere accessible can there be a true atom, since it would serve as $a$ there. Any relational self-atom has a possible instance and at such an instance its [[atoms|instance proposition]] is a true atom.

This yields the quantified Axiom of Infinity. The external schema asserting arbitrarily large standard finite subfields is weaker. No step boxes merely local assumptions.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.
