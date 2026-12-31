# BF (relational types) ∧ .3 ∧ □Self-Atomicity (type t) ⇒ □BF (relational types)

<p class='cert'>Result — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; presentation by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; checked by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026.</p>

## Premises

- **BF (relational types).** The Barcan Formula at every relational type, that is, at every type other than e.
- **.3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **□Self-Atomicity (type t).** Necessarily, every possible proposition is entailed by a self-atom: a possible proposition that necessarily, if true, is an atom, that is, one that entails that it is the actual world.

## Conclusion

- **□BF (relational types).** Necessarily, BF holds at every relational type.

## Proof

Let $\sigma$ be a relational type, and suppose that BF at $\sigma$ could fail. By BF at $\sigma t$, in its dual form, some $Y^{\sigma t}$ has $\Diamond d$, where $$d:=(\forall x^\sigma\, .\,\Box Yx)\land\Diamond\exists y\, .\,\neg Yy.$$ By Self-Atomicity some self-atom $u$ entails $d$.

(1) $\Box\forall y\, .\,\neg Yy\to\Diamond u$. For every $y$, $u\le\Box Yy$ and $\Diamond u$, so $\Diamond(\Box Yy\land u)$. By .3, in its no-branching form at $Yy$ and $\neg u$, not also $\Diamond(\Box\neg u\land\neg Yy)$. So $\Box(\neg Yy\to\Diamond u)$. Apply BF at $\sigma$.

Since $\Diamond u$, it is enough to derive a contradiction from $u$, using otherwise only what is necessary. Suppose $u$. Then $d$, so by □Self-Atomicity some self-atom $v$ entails $\exists y\, .\,\neg Yy$. As $u$ is a true atom and $\Diamond v$, $u\le\Diamond v$ ([[true-atoms]]).

Now it is possible that $v$. Suppose $v$. Then some $z$ has $\neg Yz$, and as $v$ is a true atom, $v\le\neg Yz$. By (1), $\Diamond u$. But $u$ is impossible: necessarily, if $u$, then $\Box Yz$, by $d$, while $\Diamond v$ and $v\le\neg Yz$, so that $\Diamond\neg Yz$. So $v$ is impossible after all, a contradiction.

The order matters: $v$ is chosen given $u$, and $z$ only given $v$, since there may be no such $z$ otherwise.

## Sources

- **Astra via Kodsi, 31 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Barcan on a line of self-atoms, 31 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/relational-barcan-dot-three-and-necessary-self-atomicity-imply-necessary-relational-barcan.yaml</code></p>
