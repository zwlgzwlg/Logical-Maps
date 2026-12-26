# A return through sites indexed by binary strings

OpenAI Codex, prompted by Daniel Kodsi, 25 December 2026.

In ZFC there is a model of C with Mathematical Possibilism, Gallin
Extensional Comprehension and necessary Atomicity at $t$, in which
Atomicity fails at $tt$ and Intensional Choice fails at input type $t$. Use a singleton individual domain throughout.
The obstruction to relational atoms comes from the finite support
needed to distinguish exits at the middle stage.

## Three kinds of stage

Adapt the [reduced-power retraction](reduced-power-retraction.html).
Use a fixed free ultrafilter $U$ on $\omega$. Let $D=2^{<\omega}$
be the finite binary strings and let $\Gamma=\prod_{k\in\omega}C_2$
flip the indicated bits wherever present. An object with an action
has support $S\subseteq\omega$ if all flips trivial on $S$ fix it.
Supports required below are finite. The action is at the middle
stage only.

At type $e$ use the singleton with all maps trivial. At a relational
type let $A_r,A_s,A_v$ be the argument tuples in the three kinds of
stage. Form the domains in the following order, reading the first
coordinate as current extension.
$$
\begin{array}{ll}
r:& x=(R,([B_{\ell n},C_{\ell n}]_U)_{\ell\in\omega}),\\
v:& z=(C,x),\\
s:& y=(B,(C_d)_{d\in D},x).
\end{array}
$$
Each $R,B,C$, with or without subscripts, is a subset of the
corresponding $A_r,A_s,A_v$ respectively. The brackets denote the
germ of a sequence of pairs, with equality of whole pairs for
$U$-almost all $n$ at each $\ell$ separately.

At $s$, flips carry $B$ to its direct image on the lower argument
domains, reindex $(C_d)$ by their action on $D$, and fix the tag $x$.
Require a common finite support for $B$ and $(C_d)$. At $r$, require
for each $\ell$ one finite support for the whole sequence
$(B_{\ell n})_n$ under direct image on $A_s$. There are no other
restrictions. In particular the root current field $R$ is arbitrary
and no support condition is imposed on $C$ at $v$.

Write $j_s,j_v$ for the projections to the tag $x$. Take paths of
the form $r\to s\to v\to r$, repeated any finite number of times
and allowing prefixes. At the level of base representatives the maps
are
$$
 h_{\ell n}x=(B_{\ell n},(C_{\ell n})_{d\in D},x),
 \qquad k_d y=(C_d,x),\qquad j_v z=x .
$$
In the first formula the middle table is constant in $d$. In
particular $j_v k_d=j_s$ and $j_s h_{\ell n}=1$.

As in the linked construction, at a stage take an ordinary ultrapower
of the indicated base domains. Start at $r$ with the principal
one-point index. From a root choose an entrance label $\ell$ per
index, adjoin a fresh factor $U$, and use $h_{\ell n}$ in the new
coordinates. At $s$ choose $d$ per index and use $k_d$ coordinatewise.
At $v$ return coordinatewise. These are well defined on classes,
since changing representatives affects the first map only on a
small set in each new factor. Use the unique individual and top for
the signature constants.

## Interpretation of C

Use the current clauses for application, abstraction, logical operations
and quantification of the linked proof. To interpret a compound term
of relational type at $r$, use its current extension, and for the pair
at $\ell,n$ compute its current extensions at $s$ and $v$ on the
parameters transported by $h_{\ell n}$ and $k_d h_{\ell n}$. The
latter is independent of $d$. At $v$ use the current extension and
the root interpretation on the returned parameters. At $s$ use the
current extension, the current $v$-extensions on the $k_d$-images of
the parameters, and the root interpretation on the $j_s$-images.
This computes the root case from current evaluations of proper
subterms before using that root value as a tag.

Here are the support checks in this recursion. Site evaluation at $s$
is equivariant because $j_s(gy)=j_s y$ and $k_{gd}(gy)=k_d y$.
The current clause for abstraction uses the bijection of the full
bound domain induced by $g$. Thus a common pin for the finitely many
site parameters suffices. For a fixed $\ell$ the $h_{\ell n}$-images
of the finitely many root parameters have a joint finite pin for
all $n$, by the sequence requirement and the constant middle tables.
This gives precisely the root support condition on the new term.
No restriction on the support of arbitrary root current fields and
no uniform choice of representatives across root objects is used.

The $k_d$ and return clauses commute with term evaluation exactly.
For $h_{\ell n}$ the root term has the prescribed site extension
and constant middle table on a large set of $n$, and its tag agrees
since $j_s h_{\ell n}=1$. Thus evaluation commutes with the actual
arrows by the coordinatewise Łoś induction. Equality of entries in
the germ compares entire extensions, so the large set works for
all bound arguments of the abstract. This gives substitution and
conversion as in the linked model. Current singleton tests are
admitted at each sort. A root germ difference is detected by its
entrance label, at $s$ or one step further at $v$. A difference in
a middle table is seen by choosing its distinguishing string, and
a difference in a return tag by following the return. In ultrapowers
these choices are made per index, including the separating tuples,
with a fixed kind of difference on a large set. This verifies
intensional identity and Logical Equivalence.

## Gallin comprehension and atoms

For any current root field $A$ take a relation with that extension
and constant pairs $(j_s^{-1}A,j_v^{-1}A)$ at every $\ell,n$, using
the projections on tuples. The first entry of each pair is invariant
since $j_s$ ignores the site action. The three projection equations
give preservation and reflection of membership on every step for
all local tuples, including those newly quantified at a site.
Completed excursions reproduce the root relation diagonally.
Thus both the relation and its pointwise negation are persistent,
as required for Gallin Extensional Comprehension.

The root scalar algebra is the full powerset of one current point
and two points per $\ell$, since a pair of bits has one value modulo
$U$. At $v$ add a current bit to the root algebra. At $s$ add a
current bit and the algebra of finitely supported subsets of $D$
to the root algebra. All orders are coordinatewise by the arrow
description. All three are atomic, since every singleton in $D$
is supported. This proves necessary Atomicity at $t$ by Łoś.

For $d\in D$ let $a_d$ be the site proposition with only its
$d$-entry true. At $tt$ take a root property $P$ empty everywhere
except for
$$
 B_{0n}=\{a_d: |d|=n\}.
$$
This sequence is invariant. Any nonzero part of $P$ has, on a large
set of $n$, a nonempty subset of $B_{0n}$ there. Choose $k$ outside
one finite support of its sequence at $\ell=0$. At every such $n>k$
the flip at $k$ preserves the subset and exchanges the two bit
values. Restrict to bit zero, adding $k$ to the pin, and put empty
entries elsewhere. This gives a nonzero proper part. Hence $P$ has
no atom below it.

For Intensional Choice keep the same $B_{0n}$ but put the full
extension at the root and in every other entry, including every
$C_{\ell n}$. The resulting property is necessarily instantiated,
since each level is nonempty and a completed excursion returns the
property diagonally. A necessarily uniquely instantiated subproperty
would have to pick a singleton in $B_{0n}$ for $U$-almost every
$n$, by taking the entrance with label zero and applying Łoś.
For $n$ above a bit position outside its common finite support,
the flip there preserves the chosen set but fixes no string on
level $n$. This is impossible.

## Mathematical Possibilism

Use the [singleton-individual benchmark calculation](an-atomic-entrance-to-a-tower-of-split-retractions.html)
under Cardinal principles. With exactly one individual at every
stage, the closed thresholds on empty and singleton orders bound
the inexact ordinal construction. The test for membership among
these finitely many thresholds is admitted by abstraction. The
limit check needs only that a rigid subcollection of this finite
field has exactly its transported members. Indeed a finite union
of the corresponding singleton tests necessarily accepts each
member, so weak inextensibility gives inclusion and persistence
gives the reverse inclusion.

Thus the benchmark is finite. At $r$ all current subsets and graphs
are available. An infinite carrier contains a countably infinite
subfield strictly above the benchmark. Its strictly smaller subsets
are finite, and for a finite subset of size $m$ we can use $2^m$
points of the subfield to code the extensions of all its subcollections,
regardless of spelling. The subfield is therefore power-closed.
Every small complete Boolean algebra is consequently finite.
An algebra with $m$ atoms is represented by the interval below a
union of $m$ root singleton propositions, with its ordinary
isomorphism graph available at the root. This includes the trivial
algebra at $m=0$.
