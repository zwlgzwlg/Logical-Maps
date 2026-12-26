# Rigid Comprehension and Self-Atomicity imply necessary Self-Atomicity

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.

Fix a relational type $\rho=\bar\sigma t$, including the empty tuple. Write
$I(Q)=\exists\bar x\,Q[\bar x]$ and
$G(Q)=\Box(I(Q)\to\operatorname{Atom}_\rho(Q))$.
Self-atoms are precisely the nonzero $Q$ satisfying $G(Q)$.

Use Rigid Comprehension at $\rho t$ to take a rigid property $R$ currently coextensive
with the self-atoms at $\rho$. Every current member $Q$ satisfies $G(Q)$, hence
$\Box G(Q)$ by 4. Weak inextensibility gives

$$
\Box\forall Q\,(RQ\to G(Q)).
$$

We also have a cover

$$
\Box\forall\bar x\,\exists Q\,(RQ\land Q[\bar x]).
$$

Indeed let $U$ be the relation defined by the existential. If its complement is nonzero,
local Self-Atomicity at $\rho$ supplies a self-atom $Q\le\neg U$. Since $RQ$ holds now,
persistence gives $\Box RQ$. Thus $Q\le U$ as well, contradicting nonzeroness.
This is where persistence of the representative is needed.

At any accessible point take a nonzero $X^\rho$. If it meets no current member of $R$,
each such member necessarily satisfies the test
$\lambda Q.\forall\bar x\,(Q[\bar x]\to\neg X[\bar x])$.
Weak inextensibility of $R$ there gives this disjointness necessarily for all members.
The cover still holds necessarily by 4, so $X$ would be zero.

Choose a current $Q$ with $RQ$ and $Z=X\land Q\ne\bot_\rho$. We have $G(Q)$.
Wherever $Z$ is instantiated, $Q$ is instantiated and therefore an atom.
Since $Z\le Q$ persists and $Z$ is then nonzero, $Z=Q$ there.
Thus $Z$ is a self-atom below $X$. This argument works for every $X$ at the accessible
point, using only the original local instances of Self-Atomicity and Rigid Comprehension.
