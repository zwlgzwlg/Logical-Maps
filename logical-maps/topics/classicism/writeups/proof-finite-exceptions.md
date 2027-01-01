# Repeating the limit construction at every stage

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

**Result.** No Pure Contingency, necessary BF at all types, necessary Strong Atomicity, necessary Inextensible Comprehension and necessary Weak Rigid Comprehension are consistent with the failure of Rigid Comprehension and Tame Rigidity. Within the following family **Rigid Power, Intensional Choice, and Intensional Choice for propositions alone are equivalent**. They hold exactly when infinite exceptional sets are allowed. The negative test for Rigid Power uses only a field of propositions.

## The repeated copies

Use a single object with arrows the finite words on $a,b,d_i$ for $i\in I$, in chronological order. There is one fixed individual. Use either the finite subsets of an infinite $I$ as the small sets, or all subsets of size at most $\kappa$ for any infinite cardinal $\kappa<|I|$. Take $\kappa=\aleph_0$ for the latter. A word is *free* if it has no adjacent $ab$. Write $x_w$ for transport along $w$ and $x(w)$ for the extension there. Subscripts concatenate in chronological order. For a family $E$ of tuples put $E_w=\{x_w:x\in E\}$.

The central requirement on a table is
\[
             x_{p d_i}=x_{pab}\quad\text{for every }p,\ i\notin S               \tag{1}
\]
for some small $S$. This is equality of the whole continuation. For instance one can prescribe a value after $a$ by copying its $b$-continuation to all $d_i$. We use symmetries so that actual sets of tuples have the corresponding uniformity on free words.

A tree relabelling $g$ fixes the root, keeps $a,b$ and permutes the labels of the $d$ children at each node. Its residual $g_p$ satisfies $g(pv)=g(p)g_p(v)$. Use the group $G$ of such maps for which a small $T$ works simultaneously everywhere.

* All local permutations fix every index outside $T$.
* $g_{p d_i}=g_{pab}$ for $i\notin T$ at every $p$.

These conditions pass to products by taking unions of exceptional sets, and to inverses with the same set. Every residual belongs to the group. Write $G[S]$ for the subgroup whose local permutations all fix $S$ pointwise. A set of tuples is supported by $S$ when fixed as a set by $G[S]$.

Construct the domains by types. At $\bar\sigma t$ admit the tables of extensions on $\bar\sigma$-tuples satisfying (1) with every row supported by the same small $S$. Relabelling carries $x(p)$ to $g_p[x(p)]$ at $g(p)$, acting recursively on tuple entries. Thus $(gx)_{g(p)}=g_p x_p$. Transport takes residual tables. Both are well-defined. If $g$ uses $T$ then $S\cup T$ suffices for $gx$. For row supports, conjugating a member of $G[S\cup T]$ by any residual of $g$ gives a member of $G[S]$, since the outer local permutations move indices only within $T$. In detail, for a relabelling $k$ fixing $T$ at every node we have $g_{k(p)}=g_p$. In computing either residual, each letter outside $T$ can be replaced by $ab$. The two outer local permutations in the conjugate are therefore inverse at the corresponding nodes. For (1) use the residual condition on $g$. Further, $G[S]$ fixes the entire table $x$. Its action only changes letters outside $S$ and (1) permits every such letter to be replaced by $ab$ without affecting the extension. Each residual also fixes the row at which it acts.

Use the ordinary action interpretation of C. At a word evaluate an abstract's body on the transported parameters and all local tuples. For any fixed finite list of parameters there is a common $S$ as above. The parameters at any word are fixed by $G[S]$. Evaluation is equivariant by induction using the residual identity, the bijections on quantified domains and the permutation of future paths. Thus each row is supported by $S$. The parameter lists reached along $p d_i$ and $pab$ are identical off $S$, giving (1) for the result. Sections work the same way. The clauses commute with shifting, equality is literal and distinguished by current singleton predicates, and agreement throughout on all tuples is equality of tables. This gives the H clauses and Logical Equivalence. Give relational constants top and individual constants the sole individual. The single object gives No Pure Contingency, hence Converse Witnessed Possibility.

## Immediate consequences

* Transport along every letter is onto. For $a$ install the requested table and make every $d_i$ carry its $b$-residual. For $b$ or a particular $d_i$ install the requested table there, otherwise using empty rows and adding that index to the exceptions if needed. In each case (1) holds throughout. This gives necessary BF.
* Each nonempty table has an occupied free row by replacing occurrences of $ab$ with fresh $d_i$ using (1). The table holding of a single tuple there and nowhere else is admitted. Include the finitely many indices on the path and the supports of the entries. It is a strong atom since taking a residual gives a singleton table or the empty table. This proves necessary Strong Atomicity.
* Every supported current extension can occur alone. This gives Inextensible Comprehension, as at every strict continuation the field is empty. There are infinitely many scalar singletons, and the standard finite counts at $t$ form a supported inductive class, giving its Axiom of Infinity.
* Relational Choice fails. Ask a nonempty set of propositions for a member, with default bottom. Given a proposed graph choose two different indices outside its support. A swap at the root exchanges their scalar singleton words, fixing the property with just this pair in its current row and empty elsewhere. It therefore precludes a choice.

## Weak and full comprehension

Let $E$ be any supported current field, with support $S$. For every free prefix $p$ and $i,j\notin S$ one has
\[
                         E_{p d_i}=E_{p d_j}.                                  \tag{2}
\]
Indeed exchange the two children just at $p$, leaving their subtrees unchanged. This is an allowed relabelling. Only the finitely many indices on the path to $p$ and the two interchanged labels need be exceptional, since $p$ is free.

More generally each $E_w$ is supported by $S$. Any member of $G[S]$ can be installed as the residual at $w$ while fixing $w$. Work back one letter at a time. For a child $d_i$ use the exception $i$, for $b$ change just that subtree, and for $a$ copy the required $b$-residual on every $d_i$. At each step leave the local permutation at the parent trivial. The same construction allows an arbitrary member of $G[S]$ as the residual when sending $w$ to any specified member of its orbit, by composition.

Choose $j\notin S$ and let $r(w)$ replace every occurrence of $ab$ by $d_j$. These occurrences never overlap. Put
\[
                            J(E)(w)=E_{r(w)}.
\]
This table is admitted. For $i\notin S$, the two reduced words for $p d_i v$ and $pabv$ differ only by $d_i$ versus $d_j$ after $r(p)$. Use (2) and take the common further image. Each current member belongs throughout, since in computing its image one may replace each $ab$ by a $d_i$ fresh also for that member, and (2) permits changing the resulting index back to $j$ in the image set. Every tester necessarily accepting the members of $E$ covers the rows at free words. This suffices for inclusion everywhere, by applying (1) with indices fresh for the two tables. Hence $J(E)$ is weakly rigid.

Full rigidity is equivalent to exact images at **all** words. At an immediate child, weak persistence gives the forward inclusion and weak inextensibility gives the reverse by omitting one tuple at just that child. Such a test is admitted because that word is free. Applying this at every stage proves exactness. The converse follows from composition of direct images.

Take for $E$ all the propositions true just at one word $d_i$, with $i$ ranging over $I$. This is an invariant current field. The exact images at $d_i$ include the truth at the empty word alone, but the exact image at $ab$ consists of bottom alone. Thus (1) precludes an exact profile. Rigid Comprehension and Tame Rigidity fail.

## The finite bound

Write a proposition as the set of words where true. Take the following field of propositions:
\[
 z=\{ab\}\cup\{d_i:i\in I\},\qquad
 x_{n,D}=\{a^{n+1}\}\cup\{d_i:i\in D\}\quad(1\le n<\omega,\ |D|=n).
\]
The field containing $z$ and all the $x_{n,D}$ is invariant. Its exact profile is admitted. At each $d_i$ and at $ab$ the images are precisely bottom and the singleton of the empty word. At any nonempty prefix all further tests of (1) are trivial, since no displayed word contains a later $d_i$ or a later $ab$.

At $a$ take the rigid part on the images $\{a^n\}$ of the $x$'s, leaving out the image $\{b\}$ of $z$. Its exact profile is admitted since only powers of $a$ occur. A rigid lift must omit $z$ and contain at least one $x_{n,D}$ for every $n$. Its images at $ab$ are bottom alone, but at infinitely many $d_i$ some image is true. This contradicts (1) for finite exceptions. Thus the rigid power lacks exact images.

The very same $x_{n,D}$ refute Intensional Choice for propositions. At word $a^n$ for $n\ge1$ ask for any $x_{n,D}$ of that index, and everywhere else ask for bottom. Each row is invariant and every continuation after $p d_i$ or $pab$ asks only for bottom. Thus the request is admitted. A choice with finite support $S$ must use $D\subseteq S$ at each $a^n$, since otherwise a root swap of one index in $D\setminus S$ with one outside $D\cup S$ moves its chosen proposition. This fails for $n>|S|$.

## Any infinite bound

Let $E$ be the current field of a rigid relation. For a letter $h$ take a rigid part at $h$ with current field $Y\subseteq E_h$. We will lift $Y$ to a subset of $E$ with an admitted exact profile. This is exactly the [one-letter lifting test](proof-cantor-words.html).

Fix a small support $S$ for $E,Y$, including the index of $h$ if $h=d_j$. Enlarge it to $C$ with $|C\setminus S|=\kappa$. For each $y\in Y$ choose $x\in E$ with $x_h=y$. We can arrange the following by modifying $x$ within its $G[S]$-orbit, leaving its $h$-value unchanged.

1. At the root, $x_{d_i}=x_{ab}$ whenever $i\notin C$.
2. Within each immediate subtree other than $h$, (1) for the tuple holds with exceptions in $C$. If $h=a$, exempt the subtrees $d_i$ for $i\notin C$ from this second requirement.

First permute just the root $d$ labels, moving the small set of exceptions outside $S$ into $C\setminus S$. To do so, first swap the exceptional set outside $S$ with an equinumerous fresh set disjoint from $C$ and all exceptions. Swap this fresh set into $C\setminus S$. This composition fixes $S$ and moves at most $\kappa$ labels. This gives 1. Next choose a single permutation $\pi$ of small support fixing $S$ which moves the remaining exceptional labels of this tuple into $C$, using the same argument. Relabelling every level by $\pi$ moves the exceptions of (1) into $C$.

* If $h=b$ or $d_j$, do this uniform relabelling in every immediate subtree except $h$, leaving the root labels fixed. The actions at $d_i$ for $i\notin C$ and at $ab$ are identical.
* If $h=a$, do it just inside $b$ and the $d_j$ for $j\in C$. The actions at $d_i$ for $i\notin C$ and at $ab$ are then all trivial.

These relabellings belong to $G[S]$ and preserve 1. The exceptional sets may depend on the chosen tuple before the two moves, but $C$ is common to all the results.

Let $D$ collect the modified tuples and put $L=G[C]D$. Then $L\subseteq E$, and $L_h=Y$ since $h$ is fixed by this subgroup and all its residuals preserve $Y$. We check the exact table $w\mapsto L_w$. Write $K=G[C]$. By the residual observation following (2),
\[
                 L_w=\bigcup_{v\in Kw} K(D_v).                              \tag{3}
\]
In particular all rows are supported by $C$. For $i\notin C$ the orbit of $p d_i$ consists of all $q d_j$ with $q\in Kp$ and $j\notin C$, while the orbit of $pab$ consists of the $qab$. This follows by choosing the residual at $p$ freely.

At $p$ empty, 1 and (3) now give $L_{d_i}=L_{ab}$ off $C$. In the immediate subtrees covered by 2, that condition holds throughout each orbit of prefixes, so (3) gives $L_{p d_i}=L_{pab}$ there too. In the $h$-subtree the image sets are those of $Y$, whose exact table is admitted. The only remaining subtrees, for $h=a$, start at $d_i$ outside $C$. But $L_{d_i}=L_{ab}=Y_b$, so their exact tables are the $b$-residual of that same rigid table. Adding its small exceptional set to $C$ therefore suffices uniformly. This checks (1) for the exact table of $L$.

That table is a rigid part of the original relation, with the prescribed transport. Thus the property of being a rigid part has exact images, proving Rigid Power. The model is homogeneous, so it does so necessarily.

## Choice under the same bound

Let $P$ be necessarily inhabited, with common small support and exception set $S$. In a word $w$ replace each $d_i$ outside $S$ by $ab$, obtaining $w^*$. Equation (1) gives the identical extension at $w$ and $w^*$. There are at most $\kappa$ such words, since the reduced alphabet has at most $\kappa$ letters. Pick a member of $P(v)$ for each such $v$. At $w$ use the singleton of the member selected at $w^*$. The supports of the selected members together with $S$ have size at most $\kappa$, since $\kappa\cdot\kappa=\kappa$. No regularity assumption enters. The table satisfies (1) including every continuation because $(p d_i v)^*=(pabv)^*$ off $S$. It gives Intensional Choice necessarily, despite failure of Relational Choice.

## The one-individual benchmark

For the infinite bound, Mathematical Possibilism follows by the one-individual argument in the map. The three inexact thresholds are well-ordered, well-ordered of length at least one, and impossible. They form an admitted inductive family. Rigid families on them have exactly their direct images, so intersections on well-orders are still thresholds. The benchmark is finite. Any infinite carrier has a countably infinite subfield on which all current graphs are admitted, by taking the union of the supports of its members. It exceeds the benchmark and is power-closed because a strictly smaller part is finite and its power can be coded on a finite part by the membership relation. Consequently small complete algebras are finite. A finite algebra with $k$ atoms is represented by the interval below the disjunction of $k$ distinct singleton free words. The finite isomorphism graph is admitted.
