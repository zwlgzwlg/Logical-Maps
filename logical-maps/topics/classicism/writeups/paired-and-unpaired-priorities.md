# Priority profiles with paired and unpaired individuals

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.

This is the ordinary broad-tree construction used by the [cuts with a paired and unpaired exit](filtered-cuts-with-a-signature-term-coordinate.html).

**Claim.** In one model of C, every instance of Finite Weak Rigidity holds necessarily, yet an infinite property of individuals is inextensible. Thus even necessary Finite Weak Rigidity does not imply Finite Inextensibility. Work in ZFC. Use [[priority-profiles]] for the priority words.

There are two independent operations. Maps on individuals can send an unpaired point into a pair, but then they must miss the other member of that pair. This forces all the current members of a weakly rigid relation to share one finite pin. Priority entrances can then test those members together. In contrast the unpaired individuals as a whole have no common finite pin. One individual outside the pin of a given tester is enough to make that tester accept all unpaired individuals.

## 1. The two operations

Take as individuals a set $D$ of countably many unpaired points $E$ and countably many disjoint pairs. Both collections are infinite. Write $x\sim y$ when $x,y$ are the distinct members of one pair. Choose $s\in E$. Use the monoid $M$ of all functions $h:D\to D$ satisfying
$$
 h(s)=s,\qquad h(x)\sim h(y)\ \Longrightarrow\ x\sim y .
$$
These conditions are closed under composition. The second condition runs from the outputs to the inputs. In particular if an unpaired point is sent to a paired point $b$, then the mate of $b$ is absent from the image. Changing just the image of a point other than $s$ to an unpaired point always preserves admissibility.

Independently use finite words in $H_{i,n}$ and $R_i$ with $i,n\in\mathbb N$, each letter of priority $i$. The empty word is $\epsilon$. At a relational type $\tau=\sigma_1\cdots\sigma_k t$, take the product $A$ of the already constructed argument domains, a singleton when $k=0$. A raw profile $P$ assigns a subset of $A$ to each $(w,h)$ with $w$ a word and $h\in M$. Put
$$
 P_{u,g}(w,h)=P(uw,h\circ g),\qquad P_u=P_{u,1},\qquad gP=P_{\epsilon,g}.
$$
Here $1$ is the identity on $D$. Individuals shift by $g$ and ignore the word. Admit all raw profiles satisfying the following.

1. There is a single finite pin $S\subset D$ for **all words**. For all $w$, maps agreeing on $S$ give equal outputs at $w$.
2. At each residual $Q=P_w$ some finite cutoff $c$ gives $Q_l=Q$ for every letter $l$ of priority greater than $c$.
3. At every such $Q$, $Q_{H_{i,n}R_i}=Q$, and $Q_{H_{i,n}l}=Q_{H_{i,n}}$ for each letter $l$ of priority above $i$.

The equations are equalities of entire raw functions. Shifts preserve the conditions. Priority shifts keep the same pin and ordinary shifts by $g$ have pin $g[S]$. More strongly, maps agreeing on $S$ yield **identical raw residuals**, since postcomposition preserves agreement. The two operations commute.

Call a tree broad if it contains $\epsilon$, is prefix closed and at each retained node keeps every return and, separately for every $i$, all but finitely many $H_{i,n}$. Identify profiles agreeing on one broad tree for **all** $h\in M$ simultaneously. Use the classes as the domain at $\tau$. Read current extension at $(\epsilon,1)$. Finite intersections of broad trees and continuations from retained words are broad. Thus agreement on a tree gives equality of residual classes at each retained word and every ordinary map. Ordinary maps and each $R_i$ act on classes. For a fixed $i$, entrance sequences of classes of two equivalent representatives agree eventually. No single $H_{i,n}$ is assumed to act on classes.

## 2. C and finiteness

For a finite raw assignment $a$, write $[a_{w,h}]$ for its shifted tuple of classes. At type $e$ this simply means the images of the individuals. Any current rule $f$ on the classes with values in subsets of an argument domain gives an admissible profile
$$
 (w,h)\longmapsto f([a_{w,h}]).
$$
Indeed take the union of the finitely many parameter pins, using singletons for individuals. The priority laws hold componentwise at each residual, with a finite maximum of cutoffs. Equivalent representatives give equal shifted classes throughout a common broad tree for every $h$, so the resulting class is well defined.

Variables use their given representatives. Boolean operations, diagonal identity and universal quantification have constant profiles testing the ordinary current clauses on the whole appropriate domains. For example a property passes the universal quantifier test exactly if its current extension is the whole domain. All current extensions are available as constant profiles, so Leibniz identity also separates distinct classes. Interpret any nonlogical individual names by $s$ and relational names by top.

Write $\operatorname{ext}$ for current extension. At $(w,h)$ put $v=[a_{w,h}]$ and give application and abstraction the rows
$$
\begin{aligned}
 P_{LN}(a)(w,h)&=\{\bar z:(\llbracket N\rrbracket_v,\bar z)\in
      \operatorname{ext}(\llbracket L\rrbracket_v)\},\\
 P_{\lambda x.L}(a)(w,h)&=\{(b,\bar z):\bar z\in
      \operatorname{ext}(\llbracket L\rrbracket_{v[x:=b]})\}.
\end{aligned}
$$
The current-rule observation applies at each step. For abstraction the same equality of the outer parameter classes works for all bound arguments simultaneously. No intersection indexed by bound arguments is needed.

Concatenation and composition give $P_L(a)_{w,h}=P_L(a_{w,h})$ on coherent raw representatives. Substitution follows by induction using this identity for a substituted term under a binder. The displayed rules give β and η at every row, since the current extension of a shifted variable is just its original row there. This gives H. An H-theorem of equivalence holds at each shifted assignment with every tuple of bound arguments. The two abstracts therefore have identical raw tables, proving Logical Equivalence and C. This is a direct term interpretation, without an action on classes for individual entrances.

Box is equality to top. In particular for fixed raw representatives
$$
\begin{aligned}
 \Box X[a]&\iff [a_{w,h}]\in X(w,h)
       \text{ on one broad tree for all }h,\\
 P\le X&\iff P(w,h)\subseteq X(w,h)
       \text{ on one broad tree for all }h.
\end{aligned}
$$
Every closed sentence has a constant table. Thus true closed instances hold necessarily.

Frege finiteness agrees with external finiteness of current extensions. Zero tests emptiness and successor deletes one current tuple, so the standard numerals count exactly by induction. Their denotations form an available inductive property by current fullness, and belong to every inductive property. This also treats the empty argument tuple.

## 3. An infinite inextensible property

Let $F$ have extension $E$ at **every** row. Suppose $\Box X[x]$ holds for each $x\in E$. Choose one $x\in E$ outside a finite pin of $X$ and different from $s$. On one broad tree, $h(x)\in X(w,h)$ for every $h$. Fix a retained $w$, any $g\in M$ and any $y\in E$. Modify $g$ just at $x$ to send it to $y$. This is allowed and does not change the tester row. Hence $y\in X(w,g)$, proving $F\le X$.

This is weak inextensibility of $F$. The entire raw $F$ is unchanged by every shift. Therefore the formula asserting its weak inextensibility has constant true profile, so $F$ is inextensible. It is infinite. It is not weakly persistent, since an unpaired point other than $s$ can be sent into a pair by a map whose image omits the mate.

## The edge test

Here is the common step for matchings, [three-point stars](three-point-stars-ordinal-priority.html) and [directed graphs with sinks](directed-sinks-and-priorities.html). It uses only weak inextensibility at the point of the test.

Let $P$ have current field $U$ and pin $S$. Write $d_b$ for deletion of a vertex $b$ to the distinguished isolated point. Use a test on ordinary maps $h$, independent of priority. Suppose that

* every map triggering the test misses $b$, so $d_b h=h$,
* some triggering map at the empty word fixes $S$, hence has row $U$ for $P$, and
* for each tuple $y$ moved by $d_b$ the following tester is admitted. When triggered, it rejects $y$ and accepts every tuple fixed by $d_b$. Elsewhere it is full.

Every transported tuple passes. Indeed $d_b h=h$ makes its image fixed by $d_b$ even after any priority move. Thus every current member passes necessarily. Weak inextensibility gives inclusion in the tester, so $y$ cannot belong to $U$ at the triggering map fixing $S$. Here comparison must detect a discrepancy at that map and the empty word. Give the tester top on additional exits. For an equivariant tester let the deleted vertex depend on $h$ and accept precisely the tuples fixed by the corresponding deletion. Only the map witnessing the second condition has to select $b$ and reject $y$. In the Boolean-valued star model, all transported tuples pass with value one, so a nonzero entry for $y$ at that map already contradicts inclusion.

The graph supplies the first condition. Send an isolated point (or a sink for outgoing edges) to a vertex with an edge to $b$. Hitting $b$ as well would reflect this edge back to the isolated point or sink. The remaining checks concern the permitted maps and testers.

## 4. One finite pin for all members of a weakly rigid relation

Fix a weakly rigid $P$ at any tuple type, with current extension $U$. Enlarge a finite pin $S$ of $P$ to contain $s$ and both points of each pair it meets. If $g$ fixes $S$ pointwise then $g[U]\subseteq U$. Indeed each $a\in U$ satisfies $\Box P[a]$ by weak persistence. Read this at $(\epsilon,g)$, whose $P$-row is $U$.

For each $b\notin S$ write $d_b$ for the map changing just $b$ to $s$. We prove
$$
 d_b y=y\qquad(y\in U,\ b\notin S),                              \tag{1}
$$
where action on tuples is componentwise.

First take $b$ paired with mate $b'$. Trigger the edge test when $h(z)=b'$ for an unpaired $z$ outside $S$. The tester omitting just $y$ there has pin $\{z\}$ and is word-independent. Fix $S$, send $z$ to $b'$ and send all other points outside $S$ to $s$. This is allowed since $S$ is closed under mates. The test proves (1) for paired $b$.

Now take $x\in E\setminus S$ and any $y\in U$. Let $T$ be a finite pin of raw representatives for $y$, including its individual entries, enlarged to include $S$ and $x$. Choose a pair $b,b'$ outside $T$. Let $f$ fix $T\setminus\{x\}$, send $x$ to $b$, and send all remaining points to $s$. It is admissible since the new paired output has no mate in the image. Then $fy\in U$, and the paired case gives $d_b fy=fy$. The map $d_b\circ f$ agrees with $d_x$ on $T$, so $d_x y=fy$. Finally the map changing just $b$ to $x$ is admissible, fixes the image of $T$ under $d_x$ pointwise, and composed with $f$ restores the identity on $T$. Applying it gives $d_x y=y$. This proves (1).

Let $r$ fix $S$ and send everything else to $s$. For each $y\in U$, compose the finitely many $d_b$ for points of a raw tuple pin outside $S$. This composition fixes $y$ by (1) and agrees with $r$ on that pin. Thus $ry=y$. In particular **every** $y\in U$ has raw representatives pinned by $S$, by applying $r$ to any representatives. This includes individuals, which must then belong to $S$. No assertion about choosing all these representatives internally is needed.

## 5. The priority diagonal

Suppose $U$ infinite. Take $j$ above a cutoff of $P$ at the empty word, so $P_{H_{j,n}}=P$. Choose $b_n\in U$ satisfying
$$
 \forall\text{ fixed raw tuples }a\quad [a_{H_{j,n},1}]\ne b_n
       \quad\text{for all but finitely many }n.                  \tag{2}
$$
Let $R_j$ act on tuple classes by the mandatory return. If its image on $U$ is infinite, choose the $b_n$ with pairwise distinct returns. A hit forces the return to equal $[a]$. Otherwise take an infinite fibre, represent its common return by $u$, and choose $b_n$ in that fibre different from $[u_{H_{j,n},1}]$. A hit requires $[a]=[u]$, so eventual agreement of the entrance classes gives (2).

Use a stack starting at a base of cutoff $j$. Higher letters stutter, effective entrances push their own cutoff and save the preceding state, and matching effective returns pop. An effective return with no matching top frame goes to a permanently full state. Give the tester full output except on an exposed frame pushed directly on the base by $H_{j,n}$, and there omit just $b_n$ **only if $h$ fixes $S$ pointwise**. This has pin $S$. The stack satisfies the raw laws since an entrance and its return undo one another, even if both stutter, and larger letters stutter immediately after a push.

Fix $a$ representing a member of $U$ with pin $S$ as provided in Section 4. Whenever the stack is at its base at a retained word $w$, delete the children $wH_{j,n}$ with $[a_{wH_{j,n},1}]=b_n$. Only finitely many are deleted by (2) applied to the actual raw residual $a_w$. Keep all other children. This is one broad tree. On an omission frame, larger priority letters fix the raw tuple exactly. Nested pushes and matching returns restore it exactly. An effective mismatch ends all omissions. Hence at each re-exposure the tuple is just as it was at the original permitted push. At the base the tuple may change even when the tester stutters, which is why pruning uses $a_w$ anew.

For every $h$ fixing $S$, the **entire raw tuple** stays the same under the ordinary shift, also after every priority word. For other $h$ the tester is full. Thus this one tree works simultaneously for all ordinary maps. It proves $\Box X[a]$ for every current member of $P$. Yet every initial $H_{j,n}$ at the identity map omits $b_n$ from $P(H_{j,n},1)=U$. No broad tree gives $P\le X$, contradicting weak inextensibility.

Every weakly rigid relation is therefore finite. The proof applies at each tuple of argument types. Each closed instance is necessary, while Section 3 refutes even the local Finite Inextensibility instance at $e$.

## 6. Grz on the ordinary words

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.

Let $p$ hold exactly when the number of priority-zero letters is even, counting entrances and returns. This has empty pin, cutoff zero, and is independent of the ordinary map. It holds initially. At every row where it holds, one mandatory zero return makes it false and another makes it true. Thus $\neg p\to\Box\neg p$ fails after the first return. The profile of $p\wedge\Box(\neg p\to\Box\neg p)$ is therefore zero on every word and every ordinary map. Its possibility fails for the initial truth $p$, refuting Grz and hence its necessity.

## 7. One individual and finite terminals

GPT-6.3 Astra (OpenAI) in New R-to-T, prompted by Daniel Kodsi, 25 December 2026.

Keep $D$ and its maps only for labels. Use one fixed individual. As in
[the finite terminal construction](filtered-cuts-with-a-signature-term-coordinate.html#finite-terminals),
add to every relation a countable sequence of whole values of the same
type in the full one-world interpretation on that individual. Use top
for relation names. Shifts leave the extra values fixed. Equality now
requires agreement on these coordinates and on one broad tree for all
ordinary maps. The ordinary rows range over the enlarged argument domains.
In §2 the finite parameter pins, priority identities and comparison on a
common tree are unchanged. Evaluate terms separately in each terminal
using all its own arguments. Substitution, conversion and Logical Equivalence
then hold there as well. A box requires truth on the ordinary broad tree
and in every terminal.

In §§4–5 give each tester full terminal values. Composition with a deletion
or restoration does nothing to these values, so the common pin proof still
works, now with no individual pins needed. The return in (2) remembers the
extra values. Thus the same omissions force finite weak rigidity. Every
type is finite at each terminal, and the pure closed instances have constant
ordinary rows, so the bound holds necessarily.

For $x\in D$ let $u_x$ have empty terminal support and test $h(x)=s$
independently of the word. These are distinct propositions since admissible
maps can send one point off $s$ while fixing $s$ and sending all others
to $s$. The shift by $g$ takes $u_x$ to $u_{g(x)}$. Use the property
with extension $\{u_x:x\in E\}$ at every ordinary row and empty terminal
extensions. The argument of §3 applies to this property. For a tester,
choose $x\in E$ off its pin and different from $s$. On the tree for
$u_x$, changing the image of $x$ to any $y\in E$ forces acceptance of
$u_y$ without changing the tester row. Terminal inclusion is automatic.
The property is fixed by ordinary shifts and becomes empty at the
terminals, so it is inextensible. It is infinite already here, refuting
both local finite bounds at argument type $t$.

Finally apply the [singleton benchmark](paired-stages-with-zero-arrows.html)
and the [finite subset coding and terminal intervals](filtered-cuts-with-a-signature-term-coordinate.html#finite-terminals).
Uniform tests of the order and field bits have empty pin and constant
ordinary rows. Every current subset and graph is still available, and
every finite set of terminal bits can be isolated with empty ordinary
rows. These are exactly the requirements for Mathematical Possibilism
in that proof. The finite terminals also defeat every boxed Peano
antecedent, giving Arithmetic Necessitism.
