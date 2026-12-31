# BF (relational types) ∧ .3 ∧ □BF (type t) ⇒ □BF (relational types)

<p class='cert'>Result — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; presentation by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; checked by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026.</p>

## Premises

- **BF (relational types).** The Barcan Formula at every relational type, that is, at every type other than e.
- **.3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **□BF (type t).** Necessarily, if every proposition necessarily has a property, then necessarily every proposition has it.

## Conclusion

- **□BF (relational types).** Necessarily, BF holds at every relational type.

## Proof

Let $\sigma$ be a relational type, and suppose that BF at $\sigma$ could fail. By BF at $\sigma t$, in its dual form, some $Y^{\sigma t}$ has $\Diamond(r\land\Diamond\exists y\, .\,\neg Yy)$, where $r:=\forall x^\sigma\, .\,\Box Yx$. For a proposition $p$ put $$v(p):=p\land\exists y\, .\,\Box(p\to\neg Yy).$$ Necessarily, if $\neg Yy$, then $v(\neg Yy)$. So $\Diamond(r\land\Diamond\exists p\, .\,v(p))$. By BF at $t$, used first under the outer possibility, where □BF (type $t$) supplies it, and then as it stands, some $p$ has $\Diamond s$, where $s:=r\land\Diamond v(p)$. Fix this $p$.

(1) $\Box(v(p)\to\Box\neg s)$. Necessarily, if $v(p)$, then some $y$ has $\Box\Box(p\to\neg Yy)$, by 4. It is then impossible that $s$: given $s$, $\Box Yy$ by $r$, so $\Box\neg p$, although $\Diamond v(p)$.

(2) $\Box(v(p)\to Yx)$, for every $x$. Since $s$ is possible and entails $r$, $\Diamond(\Box Yx\land s)$. By .3, in its no-branching form at $Yx$ and $\neg s$, not also $\Diamond(\Box\neg s\land\neg Yx)$. So $\Box(\Box\neg s\to Yx)$. Apply (1).

By (2) and BF at $\sigma$, $\Box\forall x\, .\,v(p)\to Yx$. But necessarily, if $v(p)$, then $p$ and so $\exists y\, .\,\neg Yy$. So $v(p)$ is impossible. But $\Diamond s$, and $s$ entails $\Diamond v(p)$, so by 4 $\Diamond v(p)$, a contradiction.

## Sources

- **Astra via Kodsi, 31 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Carrying an omission by a proposition, 31 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/barcan-relational-dot-three-and-necessary-barcan-t-imply-necessary-barcan-relational.yaml</code></p>
