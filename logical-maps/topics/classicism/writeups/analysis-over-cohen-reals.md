# Analysis over a universe with many Cohen reals

By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 31 December 2026.

Several models on this map have a designated world where the universe is the one, $V$, in which the model is built, and other possibilities where it is a forcing extension of $V$. The [[necessity-of-analysis|Necessity of Analysis]] is then true in the model iff $V$ and the extension agree about the first-order analytical sentences. A proper class of Woodin cardinals in $V$ guarantees this for all set
forcing. For the forcing that adds Cohen reals it can be had much more cheaply, by a suitable choice of $V$. For arbitrary forcing it cannot.

## Adding Cohen reals

Write $\operatorname{Add}(\omega,I)$ for the forcing that adds a Cohen real for each member of $I$, by finite conditions, and $\mathbb R^M$ for the set of sets of natural numbers in $M$.

**Lemma.** Let $W$ be a universe of ZFC, let $I$ and $J$ be uncountable sets in $W$, and let $G$ and $H$ be generic over $W$ for $\operatorname{Add}(\omega,I)$ and $\operatorname{Add}(\omega,J)$. For every formula $\varphi(\bar v)$ of second-order arithmetic and all $\bar r$ in $\mathbb R^W$, $\varphi(\bar r)$ is true in $(\omega,\mathbb R^{W[G]})$ iff it is true in $(\omega,\mathbb R^{W[H]})$.

*Proof.* The forcings are homogeneous, so what is true in $W[G]$ of members of $W$ does not depend on the choice of $G$. We use induction on $\varphi$, for all $W$, $I$ and $J$ at once. Only $\exists y\, .\,\psi(y,\bar r)$, with $y$ a real, needs an argument. Let $\psi(y,\bar r)$ be true in $(\omega,\mathbb R^{W[G]})$. By the countable chain condition $y$ is in $W[G\restriction c]$ for some countable
infinite $c\subseteq I$ in $W$. $W[G]$ is an extension of $W[G\restriction c]$ by $\operatorname{Add}(\omega,I\setminus c)$. Let $c'\subseteq J$ be countable and infinite, and use a bijection of $c$ with $c'$ to regard $G\restriction c$ as generic for $\operatorname{Add}(\omega,c')$. Let $H'$ be generic over $W[G\restriction c]$ for $\operatorname{Add}(\omega,J\setminus c')$. By the induction hypothesis, for the universe
$W[G\restriction c]$, $\psi(y,\bar r)$ is true in $(\omega,\mathbb R^{W[G\restriction c][H']})$. This is an extension of $W$ by $\operatorname{Add}(\omega,J)$. So $\exists y\, .\,\psi(y,\bar r)$ is true there, and by homogeneity in $W[H]$. The converse is the same. $\square$

**Corollary.** Let $W$ be a universe of ZFC + CH and let $V:=W[G]$, for $G$ generic for $\operatorname{Add}(\omega,\omega_1)$. Then CH is true in $V$. For every set $K$ in $V$, $V$ and its extensions by $\operatorname{Add}(\omega,K)$ agree about all first-order analytical sentences. In particular this is so of $\operatorname{Add}(\omega,\omega_2)$, after which CH is false.

*Proof.* We may take $K$ to be an ordinal. Forcing with $\operatorname{Add}(\omega,\omega_1)$ and then with $\operatorname{Add}(\omega,K)$ is forcing with $\operatorname{Add}(\omega,J)$ for a set $J$ of size at least $\aleph_1$. $\square$

So ZFC + CH + "every extension that adds Cohen reals agrees with the universe about first-order analytical sentences" is consistent if ZFC is.

## Models that make CH contingent

*Models built on one forcing extension.* In [[full-boolean-valued-atom-and-atomless]], [[mixed-boolean-model-with-infinitely-many-individuals]] and [[stitched-ch-reversing]] the forcing is chosen by cases, so as to reverse CH; when CH is true in $V$ it is $\operatorname{Add}(\omega,\omega_2)$. Let $V$ be as in the corollary. Then the Necessity of Analysis is true, while Non-contingency of CH is false.

*Two extensional components.* In [[coalesced-two-extensional-ch-models-root]] the components come from any two models $N_+$ and $N_-$ of ZFC, in the first of which CH is true and in the second false, and the root agrees with $V$. Let $V$ be as in the corollary and let it have an inaccessible cardinal $\kappa$, as it does if $W$ does. Let $N_+$ be the transitive collapse of a countable elementary submodel of $V_\kappa$ with a predicate for the members of $W$. Then $N_+$ is a
model of ZFC, it agrees with $V$ about the first-order analytical sentences, since $V_\kappa$ has all the reals of $V$, and it satisfies the corollary's description of $V$. Let $N_-$ be an extension of $N_+$ by its $\operatorname{Add}(\omega,\omega_2)$, which exists because $N_+$ is countable. By the corollary, in $N_+$, it agrees with $N_+$. So all the worlds agree, and the Necessity of Analysis is true.

## All small forcings

[[modalized-lottery-cloud]] has a component for every nontrivial complete Boolean algebra of size less than $\mu$, a strong limit cardinal. There no choice of $V$ will do unless there are larger cardinals in $L$ than those the map assumes to be consistent.

**Proposition.** Let $\mu$ be an uncountable strong limit cardinal, and suppose that $V$ agrees with all its extensions by forcings of size less than $\mu$ about the first-order analytical sentences. Then $\omega_1$ is a weakly compact cardinal in $L$.

*Proof.* Consider the sentences

- $A$: for some real $x$ every real is in $L[x]$;
- $D$: for some real $x$, $\omega_1^{L[x]}=\omega_1$.

Both are first-order analytical; $D$ says that for some $x$ every well-order of the natural numbers is isomorphic to one in $L[x]$. $A$ is false in $V$ and in the extensions in question, since it becomes false when $\omega_1$ Cohen reals are added. Suppose that $D$ is true. Collapse the continuum to $\omega_1$ with countable conditions. No reals are added, and $\omega_1$ is preserved, so $D$ remains true, say of $y$, and CH is now true. So
there is a set $E\subseteq\omega_1$ such that $y$ and every real are in $L[E]$. Almost disjoint coding, with a sequence of $\omega_1$ pairwise almost disjoint sets of numbers taken from $L[y]$, adds a real $z$ such that $E$ is in $L[y,z]$. It is a forcing in $L[E]$ of size $\omega_1$ with the countable chain condition, so each real of the extension has a name coded by an earlier real, which is in $L[E]$; the real itself is then in
$L[E][z]$, which is included in $L[y,z]$. So $A$ is true in the extension. As $\mu$ is a strong limit, these forcings are of size less than $\mu$. That is a contradiction. So $D$ is false in $V$ and in all these extensions. One of them, by a forcing with the countable chain condition of size less than $\mu$, satisfies Martin's
Axiom and $2^{\aleph_0}>\aleph_1$, and has the same $\omega_1$. By a theorem of Harrington and Shelah, Martin's Axiom for $\aleph_1$ dense sets and the falsity of $D$ imply that $\omega_1$ is weakly compact in $L$. $\square$

A weakly compact cardinal is a limit of inaccessible cardinals, so ZFC with a weakly compact cardinal proves the consistency of ZFC with infinitely many inaccessible cardinals.

A smaller cloud escapes this. If the components are only the algebras of $\operatorname{Add}(\omega,\lambda)$ for infinite $\lambda<\mu$, and $V$ is as in the corollary, the Necessity of Analysis is true, and CH is still contingent.

## Sources

- The homogeneity argument is standard. For Martin's Axiom and almost disjoint coding: T. Jech, *Set Theory*, 2003.
- L. Harrington and S. Shelah, Some exact equiconsistency results in set theory, *Notre Dame Journal of Formal Logic* 26 (1985).
