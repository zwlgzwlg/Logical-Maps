# Rigid Comprehension ∧ Self-atoms are atoms (type t) ∧ Strong Atomicity (type t) ⇒ □.3

<p class='cert'>Result — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; presentation by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; checked by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026.</p>

## Premises

- **Rigid Comprehension.** Every relation, including a proposition, is coextensive with a rigid one.
- **Self-atoms are atoms (type t).** Every self-atom is an atom.
- **Strong Atomicity (type t).** Every possible proposition is entailed by a strong atom, one that is possible and necessarily entails every proposition or its negation.

## Conclusion

- **□.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.

## Proof

Lemma 1 in the write-up of [[strong-atomicity-and-rigid-comprehension-imply-necessary-strong-atomicity]], at type $t$, gives a rigid $A^{tt}$ whose instances are the strong atoms and $\bot$, such that (a) $\Box\forall w\, .\,Aw\to\forall p\, .\,w\le p\lor w\le\neg p$ and (b) $\Box\exists w\, .\,Aw\land w$.

(c) $\Box\forall u\,\forall v\, .\,Au\land Av\to u\le\Diamond v\lor v\le\Diamond u$. Strong Atomicity (type $t$) implies [[strong-atomicity-t-implies-self-atomicity-t|Self-Atomicity (type t)]], which with the second premise implies .3 ([[self-atomicity-t-and-self-atoms-are-atoms-t-imply-modal-dot-three]]). For any $u$ and $v$, .3 applied to $\neg v$ and $\neg u$ gives $\Box(\Box\neg v\to\neg u)\lor\Box(\Box\neg u\to\neg v)$, that is, $u\le\Diamond v\lor v\le\Diamond u$. This disjunction is necessary if true, by 4. So (c) follows by two uses of the weak inextensibility of $A$: first for each fixed $u$ with $Au$, on $v$, and then on $u$.

The rigidity of $A$ and (a)–(c) are necessary, by 4. So it suffices to derive .3 from them, and to necessitate the derivation. First, every possible $p$ is entailed by some $w\ne\bot$ with $Aw$. For if $w\le\neg p$ for every $w$ with $Aw$, the weak inextensibility of $A$ gives $\Box\forall w\, .\,Aw\to(w\to\neg p)$, so $\Box\neg p$ by (b). So some $w$ with $Aw$ does not entail $\neg p$; then $w\ne\bot$, and $w\le p$ by (a). Now suppose that .3 fails: for some $p$ and $q$, both $\Box p\land\neg q$ and $\Box q\land\neg p$ are possible. Then there are possible $u$ and $v$ with $Au$, $Av$, $u\le\Box p\land\neg q$ and $v\le\Box q\land\neg p$. So $\Diamond v$ entails $\Diamond\neg p$, and $u$ entails $\Box p$; hence $u\le\Diamond v$ would give $u=\bot$. Likewise $v\le\Diamond u$ is false. This contradicts (c).

## Notes

Given Strong Atomicity (type $t$), the second premise is equivalent to .3, by the results cited and [[modal-dot-three-implies-self-atoms-are-atoms-r]]. With [[necessary-modal-dot-three-implies-necessary-self-atoms-are-atoms-r]] the conclusion gives □Self-atoms are atoms at every relational type.

## Sources

- **Astra via Kodsi, 31 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Persistent comparison of atoms, 31 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/strong-atomicity-t-rigid-comprehension-and-self-atoms-are-atoms-t-imply-necessary-dot-three.yaml</code></p>
