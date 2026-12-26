# Exact returns with a linearly ordered future

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.

At the same point Barcan at every type, necessary .3, Finite Inextensibility, Countable Boolean Completeness at all relational types, Modal Well-Ordering and Mathematical Possibilism hold. Tame Rigidity, Vicinity, two hats implying ND-necessity and necessary Finite Rigidity fail. Unlike the [exact forests](return-forest.html), here the returns form a linear order and Finite Inextensibility is local.

## Time and data

Use the [exact observations construction](return-forest.html#exact-observations).
Let $L$ be the finite nondecreasing words of countable ordinals, starting with the least word $0$ (empty). Compare lexicographically using reverse ordinal order for the letters, with a proper prefix smaller. Write $\ell(\lambda)$ for the first letter of a positive word. To add a positive word $\mu$ on the right of $\lambda$, delete the final letters of $\lambda$ strictly greater in ordinal order than $\ell(\mu)$ and append $\mu$. Zero is neutral. This is associative: concatenating any sequence of words and deleting each letter followed somewhere by a strictly smaller ordinal gives the result.

For fixed $\lambda$, $\mu\mapsto\lambda+\mu$ is an order isomorphism onto the final segment beginning at $\lambda$. For strict increase, a smaller first ordinal of $\mu$ gives a larger result since more of the old word is erased or the first new letter is larger in the time order. At equal first ordinal compare the remaining words directly. A strictly later word is either a proper prolongation or first differs with a smaller ordinal. Its suffix after the common prefix in either case produces the required summand. In particular $\lambda+\mu>\lambda$ whenever $\mu>0$. But $\mu+\lambda=\lambda$ if $\lambda>0$ and $\ell(\mu)>\ell(\lambda)$. Say a restriction holds for small positive $\mu$ if it holds for all sufficiently large $\ell(\mu)$ in ordinal order. Countably many such restrictions can be imposed simultaneously.

There are three sorts of sites $R,H,K_n$ for $n\in\mathbb N$. Use a single individual, with uniform signature names (top at relation types). At each relational type let $A_R,A_H,A_n$ be the corresponding tuple domains, already determined by the lower types, and use bits as usual at $t$.

An $R$ value $x$ is an exact table
\[
 E_\lambda\subseteq A_R\quad(\lambda\in L),\qquad
 P_\lambda\subseteq A_H,\quad U_{\lambda,n}\subseteq A_n
 \quad(\lambda>0,\ n\in\mathbb N).
\]
Let $g_\lambda$ prefix the time $\lambda$ by addition: at index $\nu$ read index $\lambda+\nu$. In particular $P_\lambda,U_{\lambda,n}$ are **not** retained by $g_\lambda$. Require at every $\lambda$ that
\[
 g_{\lambda+\mu}x=g_\lambda x\qquad\text{for small positive }\mu
\]
as equality of the entire remaining tables. This is precisely the
root condition on single letters. Indeed if every sufficiently high
letter fixes this residual then every nondecreasing word beginning
that high fixes it, by composition. The block at $\lambda+i$ depends
only on this reduced word, even if it also has another presentation.
The current extension is $E_0$.

An $H$ value has a current extension $P$, a sequence $U_n$ of $K_n$ extensions modulo eventual agreement of whole extensions, and a parent $z$ at $R$. A $K_n$ value has exact extensions $U_m$ at $K_m$ for $m\ge n$, an extension $P$ at $H$, and a parent $z$ at $R$. Its current extension is $U_n$.

## Observations and C

The same block calculation applies for $K_i$ indexed by **any limit ordinal** $\kappa$, with agreement from some index onward at $H$. Here $\kappa=\omega$. In the [single block](one-uncountable-block.html), $\kappa=\omega_1$, omit all parent and root coordinates and use fixed natural-number individuals everywhere. Every reference below to sufficiently large indices means agreement on a tail of the corresponding ordinal.

A block consists, in order, of $K_0,K_1,\ldots,H$ and its return to $R$. At $R$ read all exact coordinates, the root values at time $\lambda$ being $g_\lambda x$. At each positive time $\lambda$ use the block with current data $P_\lambda,U_{\lambda,n}$ and common parent $g_\lambda x$. This gives the whole values in the block: at $K_n$ the suffix beginning with $n$ is exact, and at $H$ use its eventual-agreement class.

Within a block, $K_n$ sees every $K_m$ for $m\ge n$ by suffix restriction and $H$ by taking the sequence class. It sees the parent and all that parent's observations. At $H$ use its current extension, the $K_n$ observations modulo eventual agreement, and the parent and all that parent's observations. Explicitly, from $H$ a representative gives an entrance $h_n$ sending it to the corresponding $K_n$ value with exact suffix, same $P$ and same parent. Different representatives give the same whole $K_n$ values for all sufficiently large $n$. The compulsory return $j_n$ from $K_n$ to $H$ recovers the original entity. Restricting a chosen entrance to $K_m$ gives exactly the entrance at $m$ for $m\ge n$ with the same representative.

For terms use these observations on the tuple of parameters to compute each current extension, with ordinary current quantifiers and equality, application by slicing, and abstraction over all local bound arguments. At the root the displayed stabilization condition holds simultaneously for the finitely many free parameters, so also for the entire computed data. At $H$ a change of presentation leaves every sufficiently late shifted tuple literally unchanged, which suffices for the whole output extension, including at abstraction. Within a block the suffix and sequence-class operations preserve the computation. In particular the $H$ forecast obtained from any $K_n$ agrees with the forecast computed directly at that $H$, because for $m\ge n$ one can use the given exact suffix there. Conversely when computing an $H$ term one may choose representatives of its inputs and the resulting sequence of output extensions. Restriction to their suffixes gives the computed $K_n$ results, with equality for all sufficiently late $n$ if representatives change. The same argument applies to each exact root block, where the full sequence is available. Parent projections preserve the computation exactly, and at the root associativity identifies the observations after a restriction. This proves the shift law. It gives substitution under binders by shifting the free term before evaluating the binder, and beta and eta by taking the corresponding slices. Current extensions are unrestricted, using constant $E$ and empty blocks at the root if needed, so singletons give Leibniz separation. Current classical clauses yield H. Equivalence in H on all these assignments gives equality of all extension data of abstracts, hence Logical Equivalence and C.

Thus at $R$ necessity tests every exact coordinate. At $K_n$ it tests every suffix coordinate and $H$, as well as the entire parent. At $H$ it tests the current coordinate and all but finitely many $K_n$ coordinates as well as the entire parent. The comparison of two relations uses inclusion by the same tests.

## Surjectivity and finite bounds

Every root observation is onto. Here are details of a useful extension argument. To prescribe $g_\lambda x=z$ at $\lambda>0$ put the table of $z$ after $\lambda$ using the order isomorphism above, including its current extension at $\lambda$. At that time choose $P_\lambda$ and the entire $U_{\lambda,n}$ arbitrarily. Earlier data may all be empty. At any earlier $\nu$, let $\delta>0$ solve $\nu+\delta=\lambda$. If $\ell(\mu)>\ell(\delta)$, then $\mu+\delta=\delta$. Addition by $\mu$ on the left also preserves the strict cut below $\delta$ and fixes every word at or beyond $\delta$, by associativity. Consequently the stabilization at $\nu$ holds. At and above $\lambda$ it holds by the given table of $z$. Thus any desired $K_n$ suffix or $H$ sequence class with any given parent can be lifted too. This proves local BF at every type by testing each coordinate of a proposed universal and lifting arbitrary local arguments there.

For the single block the analogous lifting at its initial $K_0$ just fills an earlier segment arbitrarily, choosing any representative of an $H$ forecast. The same surjectivity proves local BF. In both cases repeat a well-order per target domain at all of its rows for Modal Well-Ordering. The $H$ rows use the germ of this same choice and, when present, the parent relation can use it at every block. The repeated choices satisfy stabilization.

### The cofinality bound

At $H$ a field $E$ has an inextensible spelling **exactly when**
$$
 |E|<\operatorname{cf}(\kappa).
$$
This concerns all tuple types and permits a parent. Write $j_i$ for the projection from $K_i$ to $H$.

First let $F$ be inextensible there. Choose a representative of its forecast with extensions $U_i$. Its suffixes have weakly inextensible images for all sufficiently large $i$. For each such $i$ we have $E\subseteq j_i[U_i]$. Otherwise a $K_i$ tester omitting an unlifted tuple only in its $H$ row, full elsewhere, necessarily accepts every current instance but misses the tuple upon projection. If $E$ is large enough, choose distinct $\bar a_i\in E$ indexed by a cofinal set of those $i$ of size $\operatorname{cf}(\kappa)$ and lifts $\bar b_i\in U_i$. At $H$ take the tester full except for omitting $\bar b_i$ at the chosen indices. Each fixed tuple passes on a tail since projection would identify it with $\bar a_i$ at any hit. But inclusion fails cofinally, contradicting weak inextensibility at $H$.

Conversely, for each $\bar a\in E$ choose representatives once. At index $i$ take for $U_i$ all their exact lifts to $K_i$. Give $F$ extension $E$ at $H$ and bottom parent if present. A tester necessarily accepting the members of $E$ accepts all their lifts on a common tail, by the strict cofinality bound. This gives weak inextensibility at $H$. At every exact suffix the listed tuples project onto $E$ and restrict onto the listed tuples at every later suffix, by use of the same representatives throughout. Thus a tester for all current tuples there also includes every required row, giving weak inextensibility at the suffix. All parent observations are bottom and the $H$ projection is the original $F$. This proves inextensibility. In a block without a parent the same calculation gives persistence, hence rigidity.

In the iterated model this is a finite bound at each first forecast
$H$. It transfers to $R$ by [the root argument](return-forest.html#exact-observations).
Finiteness is ordinary actual finiteness since all current relations
are present.

At $K_n$, however, there are infinitely many distinct predicates on the scalar sort that are bottom in every coordinate except possibly $U_n$. Their images are bottom at all proper continuations. Their field, including bottom itself, has a rigid spelling: use that field currently and the singleton of the bottom predicate at all proper continuations. Every current instance persists, and the restriction at a proper continuation is the bottom predicate's haecceity. Any tester necessary on the current instances already includes this singleton everywhere else by the presence of bottom in the field. Hence necessary Finite Rigidity fails.

At $R$ the full scalar property is weakly rigid by BF and infinite. Thus Finite Weak Rigidity and Tame Rigidity fail there. Necessary BF at $t$ fails, since it would make that full property rigid.

## Other signs

* At $R$ the future is linear by blocks, including the return to $R$ at the end of each block. A box at a $K_n$ observation reaches all later $K_m$, the $H$ of that block and the entire parent. A box at $H$ reaches the entire parent. Thus the two possibilities $\Box p\land\neg q$ and $\Box q\land\neg p$ cannot coexist: at two different observations the earlier one's box excludes the later one, and at the same observation they are incompatible. This argument works also at $K_n$ and $H$, using an actual witnessing index from an infinite set for a possibility at $H$. This proves necessary .3.
* Every truth $p$ at $R$ is two-hat necessary. Use the guard $q$ holding at $R$ times $0$ and all sufficiently small positive times where $g_\lambda p=p$, and false throughout the intervening blocks. Concretely use a final segment of leading ordinal indices. These tests are allowed since the leading index of a sum is the lesser leading index of its summands. At times beyond the guard it cannot be regained. At a block, take as fresh truth the scalar with only the current bit true. Regaining $q$ requires returning to $R$, where this fresh truth becomes permanently impossible. Thus $\Diamond_{\ne}q$ can hold only where $p$ holds. The scalar true at all $R$ times and false on all blocks is not ND-necessary, since for any true guard a sufficiently small block loses this scalar while its return restores the guard. That scalar also refutes McKinsey, since blocks and returns are both always available. It refutes Irrecoverability because from each true observation a fresh bounded guard can be lost permanently by taking a sufficiently late block and returning. Signature B holds since every site sees every site again with uniform signature.
* Infinite scalar domains occur throughout. At $R$ take separate bits testing only $P_\lambda$ for fixed positive $\lambda$. These are admitted by the extension argument and give scalar atoms. The unrestricted current relations give the standard number and real structures and all their finite-arity relations, with copies of all reals obtainable by arbitrary data in a single fixed block. This proves Necessity of Second-Order Analysis. The root finite bound excludes Analytic Necessitism. The singleton individual domain and the infinitely many scalar atoms give Mathematical Possibilism by the same finite-threshold proof as in [delayed labels](delayed-labels.html).
* Atomicity at $t$ fails at $R$. Take the scalar true exactly at all $E$ coordinates. Every nonzero subelement has a true $E_\lambda$ and also a true $E_{\lambda+\mu}$ for a small positive $\mu$. Split it using the cut at $\lambda+\mu$ (the indicator of $E$ coordinates there and later is admitted by the extension argument). Countable joins of relations exist pointwise at $R$, since countably many stabilization bounds still have a common bound. Boolean Completeness at $t$ fails: take the family of bits true just at $E$ coordinates with a specified even leading ordinal, one per even ordinal. An upper bound must have the current bit true by stabilization and hence include all sufficiently high odd leading indices. Subtract one whole such odd-index bit to reduce it. The leading-index tests stabilize immediately at each positive time and at sufficiently small shifts at zero.
* Use the family $D$ of scalars $x_\alpha$ true just at $E_0$ and $E_\lambda$ with $\ell(\lambda)>\alpha$. Then $g_\lambda x_\alpha$ is either unchanged or bottom, the latter for $\ell(\lambda)\le\alpha$. For any name $F$ of $D$ take a small $\lambda$ with $g_\lambda F=F$ and put $\alpha=\ell(\lambda)$. The tester full except for omitting $x_\alpha$ at all $E_\nu$ with $\ell(\nu)\le\alpha$ is admitted and necessarily holds of every member of $D$, but fails to include $F$ at $\lambda$. Thus Weakly Inextensible Comprehension fails. Functional Choice fails since $g_\lambda$ identifies $x_\alpha$ and bottom while an actual serial relation may prescribe top and bottom respectively.

## Every propositional atom is strong at every site

GPT-6.3 Astra (OpenAI) via the API, prompted by Daniel Kodsi, 24 December 2026.

At $R$ the atoms are exactly single bits $P_\lambda$ or $U_{\lambda,n}$ in positive-time blocks. Each such singleton is admitted by the block extension construction with empty earlier data and bottom parent. A nonzero table with no block bits has a true $E_\lambda$, hence also a true $E_{\lambda+\mu}$ for some small positive $\mu$ by stabilization. Intersect it with the table true just on $E$ at times from $\lambda+\mu$ onward. This is admitted by extending the parent true at all $E$ and empty on blocks, and gives a proper nonzero part.
At $H$ the scalar algebra is $2\times(\mathcal P(\mathbb N)/\mathrm{Fin})\times B_R$, with $B_R$ the root algebra. At $K_n$ it is the product of the exact suffix bits, the $P$ bit and $B_R$. An atom has exactly one nonzero factor, itself an atom. The forecast factor has none, since an infinite set splits into two infinite parts.
A root singleton at time $\rho$ shifts to a singleton at the unique residual time for $\lambda<\rho$, and to bottom for $\lambda\ge\rho$. In blocks before $\rho$ only the parent contributes, and afterwards nothing does. In its own block a $P$ bit stays single at every site. A $U$ bit stays single until its index is passed and vanishes in the forecast. These same restrictions handle atoms starting at any $K_n$. At $H$ every atom has zero forecast class, so for every representative the entire suffix is zero from some index onward. Thus all sufficiently late entrances have just the single $P$ bit or the parent atom, uniformly for every local test. All required observations of every atom therefore give an atom or bottom, each deciding every tested proposition. This proves the inner box at every site and hence the outer necessity.


Common block calculation and sharp cofinality bound by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026.
