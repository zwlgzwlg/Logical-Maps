# Self-atoms on parallel arrows

Suppose $P$ is an admitted set of arrows from a common source to one target, and $h\in P$ and $kh\in P$ together force $k$ to be the target identity. At each arrow where $P$ holds it becomes the identity singleton. Thus a nonempty $P$ is a self-atom, while any admitted nonempty proper subfamily shows it is no atom. This is the parallel-arrow argument for [a base with prescribed entrances and returns](finite-fork-over-unique-return.html). Only the indicated rows and their restrictions need to be available.

In the finite example the split occurs above a base with Strong Actuality throughout. On the Cantor group it occurs already at an atomless base. Use a single individual and top relational constants in both examples.

## A finite category with parallel non-retractions

Take the [base construction](finite-fork-over-unique-return.html) with two ordinary objects $W,V$ and just two arrows $a,b:W\to V$ besides their identities. Give each object a unique entrance from and return to $B$. The composite through $B$ between any ordered pair of objects is the zero arrow, and the zero endomorphism of $B$ is $1_B$. Use full tables and evaluate at $B$.

The full-table and return arguments give C and Modal Well-Ordering. Explicitly, at each type put an independent well-order of the finite target domain at each arrow from $B$. Every arrow out of $B$ has a left inverse, giving necessary distinctness of base entities. For Gallin Extensional Comprehension lift a current field at $B$ to its inverse image under the unique return from each target. The return is unchanged by precomposition with any continuation, so both signs persist.

At any $X$ the true singleton $\{1_X\}$ transports along $h$ to the set of left inverses of $h$. There is at most one. For source $B$ use uniqueness of returns, and from the ordinary objects only identities have left inverses. This proves necessary Strong Actuality.

For two-hat necessity at $X$ take $q=\{1_X\}$. Suppose $\neg\Box_{\ne}\neg q$ at $h:X\to Y$. Applying the defining test to the true singleton $\{1_Y\}$ gives arrows $g,k$ with $gh=1_X$ and $kg=1_Y$. Thus $g$ and $h$ are inverse isomorphisms. The only isomorphisms here are identities, so the same guard works for every truth at every object.

At $B$ a self-atom cannot occupy an exit to $W$ or $V$. Both the identity and the zero endomorphism of the target reproduce that exit, so the transported relation has two occupied rows and is not atomic. Hence every self-atom at $B$ holds only on the identity row, where self-atomhood gives atomhood. At $W$ the pair $\{a,b\}$ satisfies the parallel-arrow criterion and splits into singletons. This refutes the necessary implication at $B$.

## Cantor entrances with common continuations

Let $K$ be the group of binary sequences under coordinatewise addition modulo two. Take objects $A,W,Z$ with loop groups $K$ at $A,Z$ and only the identity at $W$. There are three families of arrows, each indexed by $K$,
$$
 i_u:A\to W,\qquad j_v:W\to Z,\qquad r_v:A\to Z.
$$
Precomposing $i_u$ by an $A$-loop translates $u$. Postcomposing $j_v$ or $r_v$ by a $Z$-loop translates $v$. Precomposing $r_v$ by an $A$-loop fixes it. Put $j_vi_u=r_v$. Forgetting $u$ in both composites gives associativity with the loop actions. Evaluate at $A$.

Write $T_X$ for the local argument-tuple domain at a fixed relational type. At $Z$ take all locally constant maps $K\to\mathcal P(T_Z)$ with discrete codomain. At $W$ take any current extension and a whole $Z$ entity. At $A$ take independent locally constant maps $K\to\mathcal P(T_A)$ and $K\to\mathcal P(T_W)$, and a whole $Z$ entity. Precomposition by an $A$-loop translates both maps and fixes the last entry. The arrow $i_u$ reads the $W$ row at $u$ and the unchanged $Z$ entity. The other arrows give the prescribed translates of that entity.

A locally constant map on compact $K$ depends on a finite initial segment, so its translates vary locally constantly as whole maps. Along each family the transported parameters are therefore locally constant as whole entities. Evaluating an abstract on all target tuples gives a locally constant extension-valued map even with higher quantification over new arguments. The $W$ and $Z$ entries agree under composition. This proves closure and transport by induction. Constant maps and unrestricted current rows supply all current extensions, including singleton tests, and necessary coextension is equality of tables. This verifies C.

The propositional algebra at $A$ consists of three independent copies of the clopen algebra of $K$. Every nonempty clopen splits. In particular the family of all $i_u$ is a self-atom by the parallel-arrow criterion, and its restriction to either first-bit value is a nonempty proper part.

Any two arrows from one source can be continued to the same arrow ending at $Z$, by the composition rules and translations. Hence possibly necessary implies necessarily possible at every object. For Vicinity take all $A$-loops at $A$, the identity singleton at $W$, and all loops at $Z$. These are admitted guards, and each loop can return by its inverse to any current truth.
