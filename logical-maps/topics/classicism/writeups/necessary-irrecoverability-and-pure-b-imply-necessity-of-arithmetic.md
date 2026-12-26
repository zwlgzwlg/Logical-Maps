# Necessary Irrecoverability and Pure B imply Necessity of Arithmetic

Write $B=\forall q^t\,(q\to\Box\Diamond q)$. Under the two hypotheses
we show for each closed pure sentence $S$ that
$$
(\Diamond S\land\Diamond\neg S)\to\Box B.
$$

Every possible pure sentence $H$ is necessarily possible. Otherwise a
later point could satisfy $\Box\neg H$, preventing a return even to
$\Diamond H$, contrary to Pure B applied to $\Diamond H$.

Suppose both $S$ and its negation are possible. Go to an $S$ point
and apply [[irrecoverability|Irrecoverability]] to $S$. Its witness still
has $S$ and satisfies $B$. Indeed, if some truth $q$ there could become
permanently impossible, from that further point we could reach $\neg S$
and then $S$ with $q$ still impossible, contradicting the witness clause.
Thus $\Diamond(S\land B)$.

In particular $B$ is possible. If $\neg B$ were possible too, repeat the
argument with the pure sentence $\neg B$ in place of $S$. The result
$\Diamond(\neg B\land B)$ is absurd. This proves the claim.

Failure of a fixed Necessity of Arithmetic instance gives two possible
points with the guard and opposite truth values of the same pure arithmetic
sentence. But $\Box B$ gives
[[necessary-modal-b-implies-necessary-distinctness-necessary-r|necessary Necessary Distinctness]]
and thereby [[c5-implies-necessity-of-arithmetic|Necessity of Arithmetic]].

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 26 December 2026.
