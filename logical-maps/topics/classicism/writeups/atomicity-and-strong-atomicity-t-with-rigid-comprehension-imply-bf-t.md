# Atomic answers at a higher type

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

**Theorem.** Let $\tau$ be a relational type. Strong Atomicity at $\tau$, Atomicity at $\tau t$, and Rigid Comprehension at $\tau t$ imply $BF_\tau$. In particular, Atomicity at all relational types, Strong Atomicity at $t$ and Rigid Comprehension imply propositional Barcan.

Write $v\le p$ for necessary pointwise inclusion and $v[\bar x]$ for application, with the empty tuple allowed. A strong atom is nonzero and necessarily decides every relation of its type by inclusion or disjointness.

**Proof.** Let a property on $\tau$ be possibly instantiated and take an atom $W$ below it. Take rigid properties $C_+,C_-$ currently coextensive with the two tests on $v^\tau$
$$
 W\le\lambda p.(v\le p),\qquad W\le\lambda p.(v\le\neg p).
$$
Every current strong atom $v$ passes at least one test. For wherever $W$ holds of an argument, $v$ decides that argument, and meeting $W$ with the first argument condition gives either $W$ or bottom.

Put $P_\pm=\lambda\bar x.\exists v(C_\pm v\land v[\bar x])$. By persistence of the copies every strong atom lies below $P_+$ or $P_-$. Thus $P_+\lor P_-=\top$, since otherwise the complement would contain a strong atom.

The displayed tests persist by 4. Weak inextensibility of the copies therefore gives
$$
 \Box\forall v\,\forall p\bigl(Wp\to
 ((C_+v\to v\le p)\land(C_-v\to v\le\neg p))\bigr).
$$
At any possible instance $Wp$, weak inextensibility of both copies **there** and 4 now give $C_+\le\lambda v.(v\le p)$ and $C_-\le\lambda v.(v\le\neg p)$. Hence $P_+\le p$ and $P_-\le\neg p$. Since the two cover $\top$, we have $p=P_+$. Thus the present $P_+$ is a possible instance of $W$, and so of the original property. This is dual Barcan. $\square$

The extra use of Atomicity at the property type makes all the answers of one atom agree on every old strong atom. There is no use of Rigid Power or of necessary Rigid Comprehension.
