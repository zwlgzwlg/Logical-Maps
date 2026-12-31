# Finitude ∧ Self-Atomicity (type t) ∧ B for pure sentences ⇒ □B

<p class='cert'>Result — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; presentation by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; checked by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026.</p>

## Premises

- **Finitude.** Every type is finite: for every tuple of types, including a single type, the universal relation is finite.
- **Self-Atomicity (type t).** Every possible proposition is entailed by a self-atom: a possible proposition that necessarily, if true, is an atom, that is, one that entails that it is the actual world.
- **B for pure sentences.** The B instance for every closed sentence in the pure language.

## Conclusion

- **□B.** Necessarily, every true proposition is necessarily possible.

## Proof

Write $\mathrm B$ for the closed pure sentence $\forall p^t\, .\,p\to\Box\Diamond p$, and put $D(p):=\Box\neg p\lor\Box\Diamond p$. Necessarily, for every $p$: $D(p)\to\Box D(p)$ by 4, and $\Diamond D(p)$, since either $\Diamond\Box\neg p$ or $\Box\Diamond p$.

*Lemma.* If there are finitely many propositions, then some $q$ has $\Diamond q$, $q\le\Box q$, and $q\le D(p)$ for every $p$. We show by induction on the cardinality of $X^{tt}$ that every finite $X$ has such a $q$ for the instances $p$ of $X$. If $X$ has no instances, take $\top$. Otherwise let $Xr$, and let $q$ be such a proposition for $X-r$. Then $q\land D(r)$ is one for $X$. It is possible, because $\Diamond q$ and, necessarily, if $q$, then $\Box q$ and $\Diamond D(r)$.

Finitude gives such a $q$. We claim that $q\le\mathrm B$. If not, Self-Atomicity at $t$ gives a self-atom $s$ with $s\le q\land\neg\mathrm B$. Necessarily, suppose $s$. Then $q$ and hence $D(s)$, and so $\Box\Diamond s$. And $s$ is a true atom, so it entails every truth ([[true-atoms]]). So every truth $r$ has $\Box\Diamond r$, which is $\mathrm B$. But $s\le\neg\mathrm B$, and $s$ is possible, a contradiction.

So $q\le\Box q\le\Box\mathrm B$, and hence $\Diamond\Box\Box\mathrm B$ by 4. The dual form of B for pure sentences, applied to $\Box\mathrm B$, gives $\Box\mathrm B$.

## Notes

Under Finitude, BF (type $t$) implies Self-Atomicity (type $t$), by [[barcan-t-and-necessary-actuality-imply-self-atomicity-t]]. So Finitude, BF (type $t$) and B for pure sentences also imply □B; OpenAI Codex (GPT-6), prompted by Daniel Kodsi, first proved that version, on 30 December 2026.

## Sources

- **Astra via Kodsi, 30 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, settling with self-atoms, 30 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/finitude-self-atomicity-and-pure-b-imply-necessary-b.yaml</code></p>
