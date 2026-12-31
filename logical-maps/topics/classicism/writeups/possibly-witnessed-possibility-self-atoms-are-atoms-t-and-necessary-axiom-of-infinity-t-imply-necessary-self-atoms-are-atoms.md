# Possibly Witnessed Possibility, Self-atoms are atoms (type t) and □Axiom of Infinity (type t) imply □Self-atoms are atoms

**Theorem.** Suppose that Possibly Witnessed Possibility holds, that every self-atom at type $t$ is an atom, and that necessarily
there are more than four propositions. Then Actuality is impossible. So necessarily there are no self-atoms at any relational
type, and in particular necessarily every self-atom is an atom.

The □Axiom of Infinity at $t$ gives the third hypothesis, and it is used for nothing else. We use the facts about
[true atoms and self-atoms](../index.html#background/atoms/true-atoms).

## The negation of a true atom

**Lemma.** Necessarily, if $r$ is a true atom, then $\neg r$ is not a self-atom.

*Proof.* Let $r$ be a true atom, and suppose that $\neg r$ is a self-atom. Then $\neg r$ is not an atom. For otherwise every
proposition would be the disjunction of one of $\bot,r$ with one of $\bot,\neg r$, and there would be at most four
propositions. Since $\neg r\ne\bot$, it follows that $\neg r$ is the disjunction of two incompatible propositions $v$ and
$w$, both possible.

Necessarily, if $v$ is true, then $\neg r$ is true and so is an atom, since it is a self-atom. As $v\ne\bot$ and
$v\le\neg r$, we have $v=\neg r$, so $w=\bot$. Thus $v\le\neg\Diamond w$. On the other hand, $\Diamond w$ is true, so the true
atom $r$ entails it, by 4. So necessarily, if $v$ is true, then $\neg\Diamond w$, and hence $\neg\Diamond r$. So it is
possible that $\neg r=\top$ and that $\neg r$ is an atom. In that case $\top$ and $\bot$ are the only propositions, which is
impossible. $\square$

## Proof of the theorem

Suppose that Actuality is possible. Let $c$ be a constant of $\Sigma$ of a relational type, and let $p$ be the proposition
$\exists c$ that it is instantiated, or $c$ itself at type $t$. Put
$$
A:=p\land\operatorname{Atom}_t(p),\qquad B:=\neg p\land\operatorname{Atom}_t(\neg p).
$$

*$A$ and $B$ are possible.* Possibly there is a true atom $r$. If so, the relation $\lambda\bar x\, .\,r$ is instantiated just
in case $r$, necessarily so. So it is a witness to the pure formula
$\exists X\land\operatorname{Atom}_t(\exists X)$, which corresponds to $A$. The relation $\lambda\bar x\, .\,\neg r$ is a
witness to the one corresponding to $B$. Apply Possibly Witnessed Possibility to each formula.

*Necessarily, if $A$, then $\neg\Diamond B$; and necessarily, if $B$, then $\neg\Diamond A$.* Suppose $A$. Then $p$ is a true
atom, hence a self-atom, and so $\Box(p\to\operatorname{Atom}_t(p))$. Suppose further that $B$ is possible. Then it is
possible that $B$ and $\Box(p\to\operatorname{Atom}_t(p))$. In that case $\neg p$ is a true atom, so by the lemma its
negation $p$ is not a self-atom, and so $p=\bot$. Then $\neg p$ is $\top$ and is an atom, and again there are only two propositions,
which is impossible. The other half is the same, with $p$ and $\neg p$ exchanged.

*Contradiction.* Necessarily, if $A\lor B$ is true, then it is identical to whichever of $A$ and $B$ is true, since the other
is $\bot$. If this is $A$, then $A$ is non-bottom and entails the atom $p$, so it is identical to $p$ and is an atom.
Similarly for $B$. So $A\lor B$ is a self-atom, and by hypothesis it is an atom. But $A$ and $B$ are possible and entail
it, so both are identical to it, although they are incompatible.

So Actuality is impossible, and by 4 necessarily so. Hence necessarily there are no self-atoms at any relational type.
$\square$

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 31 December 2026. Restated in the object language by Claude Opus 5.6
(Anthropic), prompted by Cian Dorr, 31 December 2026.
