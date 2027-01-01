# Barcan on a line of self-atoms

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

**Theorem.** In C, assume local .3 and necessary Self-Atomicity at type $t$. For any type $\sigma$,
$$
   BF_{\sigma t}\land BF_{\sigma}\quad\Longrightarrow\quad\Box BF_{\sigma}.
$$
Thus Barcan implies necessary Barcan, and Barcan at the relational types alone implies necessary Barcan there.

**Proof.** Suppose $BF_\sigma$ could fail. By $BF_{\sigma t}$ there is a present $X^{\sigma t}$ for which
$$
       D=(\forall x\,\Box Xx)\land\Diamond\exists y\,\neg Xy
$$
is possible. Take a self-atom $u\le D$, using Self-Atomicity here. For every present $y$, $u\le\Box Xy$. Hence $\Diamond(\Box Xy\land u)$, so .3 at $Xy,\neg u$ gives $\Box(\neg Xy\to\Diamond u)$. Apply $BF_\sigma$ to $\lambda y.(\neg Xy\to\Diamond u)$ to obtain
$$
       \Box((\exists y\,\neg Xy)\to\Diamond u).
$$

Now work where $u$ holds. By $D$ and Self-Atomicity there choose a self-atom $v\le\exists y\,\neg Xy$. Since $u$ is a true atom there and $v$ is possible, $u\le\Diamond v$. Go to a point where $v$ holds and take $z$ with $\neg Xz$. Here $v$ is a true atom, so $v\le\neg Xz$. By the displayed result $u$ is possible. Return to $u$. Here $D$ still holds by $u\le D$, hence $\Box Xz$. Yet $v$ is possible by $u\le\Diamond v$, and $v\le\neg Xz$. These three inclusions persist by 4, a contradiction. $\square$

The comparison .3 is used only at the original point. It is essential to take $v$ before choosing $z$, which may be fresh even at the first visit to $u$. The return goes to a point satisfying $u$ and does not require an inverse arrow.
