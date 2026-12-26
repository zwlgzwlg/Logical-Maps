# Ordered erasures on the rationals

Both constructions use ZFC. The argument for the live part of a coextension and the obstruction using two different pins adapt [partial class isomorphisms with sink exits](partial-class-isomorphisms-with-terminals.html).

The plain order gives the necessary forms of .3, Boolean Completeness at all relational types, Barcan, Inextensible Comprehension, Atomlessness and ND-necessity of truths. Actuality, Vicinity and Weak Rigid Comprehension fail. A second order with additional equivalence relations retains all these claims except that Boolean Completeness is asserted only at $t$. It also refutes Transversal.

## The two orders

The plain version uses $\mathbb Q$ with its order. In the second version take a countable dense unbounded order $A$ with an equivalence relation $E_a$ on the strict predecessors of each $a$. Impose this extension property. Any one-point extension of an induced finite substructure by a linear position and consistent equivalence data is realized. Only the equivalences on the indicated lower intervals are required.

Here are construction details. When inserting one point into a larger finite structure, at each old pivot above it put it into the prescribed existing class or into a new class if none is prescribed. At the new pivot extend the proposed partition by singleton classes on unmentioned predecessors. This preserves every old relation. Successively realize all one-point requests over the current finite structure at each of countably many stages, using that extension rule when a request has acquired extra parameters. The union has the stated property and thus the order type of $\mathbb Q$. In either version finite partial isomorphisms extend to automorphisms by back-and-forth.

Use one object. Its arrows are isomorphisms from final segments onto the whole structure. Allow the entire domain and segments given by irrational cuts (both sides nonempty with no greatest dead or least live point). Each such segment has the same extension property. To realize a request in the segment add a temporary lower bound there below all the prescribed points and require the new point to exceed it. The finite enlargement just described still works. Thus the required isomorphisms exist by back-and-forth, also subject to any finite partial isomorphism on the segment. The arrows are closed under ordinary partial composition. Write $D_h$ for the dead initial segment of an arrow $h$. Whenever $D_h\subseteq D_k$, the partial map $kh^{-1}$ is an allowed arrow and $k=(kh^{-1})h$. In the proper-inclusion case the new cut has no endpoints since the cut of $k$ has none and the two cuts have points between them. In particular any two arrows are comparable by factorization.

## The interpretation

Use one individual. With $G$ the automorphism group, at each relational type use every table $P$ assigning a row $P(h)$ of literal argument tuples to each arrow, with two conditions. A finite pin $S\subset A$ determines the rows, so equal partial restrictions on $S$ give equal rows. Also $P(\pi h)=\pi[P(h)]$ for $\pi\in G$. Use the empty tuple for scalars. Set $(hP)(k)=P(kh)$, which has pin $h[S]$ on live inputs and obeys the equivariance law. Agreement on a pin gives equality of whole shifts by composition. In particular a pointwise fixer of a pin fixes the entity.

In the action semantics an abstract at $h$ evaluates its body on the whole argument domain with the transported parameters. A finite union of their pins suffices, and postcomposition by a permutation acts by relabelling the bound tuples, including at quantifiers. Application slices at the transported argument. Composition therefore gives substitution and conversion. Current classical logic uses whole-value equality, and H-provable equivalence gives equal abstractions at every arrow on every tuple, validating C. Constants may take the unique individual or full tables. Necessity tests every arrow. Closed pure verdicts are necessary because there is just one object.

Every finite-pin-invariant current extension $E$ is admitted. Take a pin $S$ whose pointwise stabilizer preserves $E$. Use row $\pi[E]$ at $h$ live on $S$, with $\pi$ agreeing with $h$ on $S$, and empty otherwise. This table is well-defined by invariance, pinned and equivariant. It is weakly inextensible. For $z\in\pi[E]$, choose $v\in G$ agreeing with $h^{-1}$ on a pin of $z$ together with $h[S]$. Then $v\pi$ fixes $S$, so $vz\in E$, and $h(vz)=z$. Thus each row member comes from a current member at the very same move. Every shift is either empty throughout or a permutation translate of this table, so the table is inextensible. Since the actual row of every table is invariant under the fixers of its pin, Inextensible Comprehension follows.

All transports are onto. Given $Y$ with pin $U$ and a move $h$, set $P(f)=Y(k)$ where $k$ agrees with $f h^{-1}$ on $U$. The prescriptions kill an initial part of $U$, then give a partial isomorphism on the rest. Use a permitted cut separating the two finite parts and extend to an isomorphism. The table is well-defined, equivariant and pinned by $h^{-1}[U]$. At $f=gh$ its value is $Y(g)$, proving $hP=Y$. This yields Barcan at every type.

## Modal and rigidity signs

For .3, simultaneous witnesses to $\Box p\land\neg q$ and $\Box q\land\neg p$ would contradict comparability of their arrows by factorization. Every truth is ND-necessary using the guard that its whole finite pin survives. As long as this remains possible, the given move agrees with an automorphism on the pin, hence preserves the original truth.

Write $p_a$ for the scalar saying that site $a$ is live. Given a tuple in any occupied row with pin $S$, choose an extra site in the open gap between the dead and live parts of $S$, using the unbounded interval when one side is empty. A cut on either side of that extra site keeps the same partition of $S$. Both moves can realize exactly the original live images of $S$ by the extension property. Intersecting the table with the extra liveness bit and its complement therefore splits it. Hence there are no atoms even at higher relational types. Actuality fails by splitting a truth. Vicinity fails directly. Given any truth with pin $S$, choose $a$ below $S$ and a move killing $a$ and fixing $S$. The truth survives there while $p_a$, true at the source, has become impossible.

The field $\{p_a:a\in A\}$ is invariant and thus admitted. For any proposed weakly persistent coextension with pin $S$, take the same move killing $a$ and fixing $S$. It sends $p_a$ to bottom, which would have to belong to the unchanged row by weak persistence. This refutes even Weak Rigid Comprehension.

## Joins on the plain order

Use the [join argument by amalgamation on pins](symmetric-integer-paired-stages.html)
with finite pins and equality of partial restrictions. For $h,k$ agreeing on $S$
and $T,U$ containing $S$, we need $\pi\in G$ fixing $S$ and an arrow $a$ with
$a|_T=h|_T$ and $(a\pi)|_U=k|_U$.

Merge the two finite linear orders $T,U$ over $S$. Merge the dead initial parts in any order extending both, identifying the common dead part of $S$. Then merge the live parts by the order of their images under $h,k$, identifying exactly the entries with the same image. These identifications agree on $S$ by the common restriction. This gives a finite linear order into which both orders embed. Realize it in the rationals keeping $T$ fixed. Its embedding of $U$ extends to an order automorphism $\pi$ fixing $S$. On this merged set the prescriptions for $a$ kill just the initial part and give an increasing injection on the rest. Hence they extend to an arrow. This proves Boolean Completeness at every relational type.

For the version with equivalence relations the same reasoning gives Boolean Completeness at $t$. Scalar rows depend only on the dead subset of a pin, since two moves agreeing on which points survive differ on their live pin images by an automorphism. The join proof now uses equality of dead subsets in place of equality of partial restrictions throughout. Postcomposition by a symmetry preserves this equivalence. It therefore suffices that $a$ kill exactly the required points of $T$ and $\pi[U]$, with no constraint on the images. Merge the dead and live parts separately over $S$, identifying only common sites of $S$. At each common pivot the two partitions on its predecessors agree on the overlap and amalgamate by identifying precisely the classes linked by a common predecessor. At other pivots just add singleton classes for the extra predecessors. Realize the resulting finite extension fixing $T$ and extend its embedding of $U$ to $\pi$. An irrational cut between the merged dead and live parts now suffices.

## Ordered erasures with equivalence relations at pivots

In this version Transversal fails.

Suppose a selector of unique coextension representatives for properties of propositions has finite pin $P$. Choose a pivot $a$ below every site in $P$ and a class $C$ of $E_a$. The field $\{p_z:z\in C\}$ has a spelling since fixers of $a$ and of one point in $C$ preserve it. Its chosen spelling $Y$ is fixed by all automorphisms fixing $P,a$ and preserving $C$ setwise, by equivariance and uniqueness. Take a finite pin $S$ of $Y$ including $P,a$ and a point $c$ of $C$.

There is such an automorphism $g$ sending every point of $S\cap(-\infty,a)$ below $\min S$ and fixing the remaining points of $S$. Indeed copy this lower part as a second finite ordered structure below the original one over the common upper part. At each common pivot merge the predecessor classes of corresponding lower points, which is consistent since the two copies agree. At other pivots extend by singletons. This is an admissible finite extension and the partial isomorphism from $S$ to its copy extends to $g$. In particular $g(c)$ is in $C$. Consequently $g[S]$ is another pin of $Y$.

Take a cut above the copied lower part and below all of $S$ and an arrow $h$ for that cut fixing $S$. Then $Y(h)=Y(1)$ by the first pin. All surviving points of the second pin are at or above $a$. An automorphism $\pi$ fixing these points can send $c$ to a different $E_a$-class. Insert a fresh predecessor below $a$ in a different class there, keeping the equivalence relations of $c$ to the retained upper points at every higher pivot, then extend the partial isomorphism. Thus $\pi h$ agrees with $h$ on the second pin. This forces $Y(\pi h)=Y(h)$, although equivariance gives the different field $\{p_z:z\in\pi[C]\}$. Distinct sites have distinct liveness bits by choosing a separating cut. The contradiction refutes Transversal.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.
