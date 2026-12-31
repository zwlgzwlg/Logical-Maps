# BF (type t) ∧ Self-atoms are atoms (type t) ∧ Witnessed Possibility ⇒ □Axiom of Infinity (type t)

<p class='cert'>Result — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; presentation by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; checked by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026.</p>

## Premises

- **BF (type t).** If every proposition necessarily has a property, then necessarily every proposition has it.
- **Self-atoms are atoms (type t).** Every self-atom is an atom.
- **Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.

## Conclusion

- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.

## Proof

We show that Actuality is impossible. It follows that necessarily the Axiom of Infinity holds at $t$, by the necessitation of [[finitely-many-truths]].

Suppose that Actuality is possible. Let $c$ be a constant of $\Sigma$ of a relational type, and let $p$ be the proposition $\exists c$ that it is instantiated, or $c$ itself at type $t$. The formula $\Diamond(\Box\exists X\land\exists u^t\, .\,u\land\operatorname{Atom}_t(u))$ is pure, and $\lambda\bar x\, .\,\top$ satisfies it. So Witnessed Possibility and 4 give $\Diamond\exists u\, .\,\Box p\land u\land\operatorname{Atom}_t(u)$. In the same way, using $\lambda\bar x\, .\,\bot$, $\Diamond\exists v\, .\,\Box\neg p\land v\land\operatorname{Atom}_t(v)$. By BF at $t$, in its dual form, there are propositions $u$ and $v$ such that $$ A:=\Box p\land u\land\operatorname{Atom}_t(u)\qquad\text{and}\qquad B:=\Box\neg p\land v\land\operatorname{Atom}_t(v) $$ are both possible.

Necessarily, if $A$ is true, then it is not $\bot$ and it entails the atom $u$, so $A=u$ and $A$ is an atom. Also $\Box\Box p$ by 4, so $B=\bot$ and $A\lor B=A$. In the same way, necessarily, if $B$ is true, then $A\lor B=B$ and is an atom. So $A\lor B$ is a self-atom, and by the second premise it is an atom. Since $A$ and $B$ are possible and entail it, both are identical to it. But $A$ and $B$ are incompatible, so this is absurd.

## Sources

- **Astra via Kodsi, 31 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Two constant markers, 31 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/barcan-t-self-atoms-are-atoms-t-and-witnessed-possibility-imply-necessary-axiom-of-infinity-t.yaml</code></p>
