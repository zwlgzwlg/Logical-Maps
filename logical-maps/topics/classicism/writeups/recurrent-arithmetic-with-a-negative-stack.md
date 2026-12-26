# Rigidity in the recurrent arithmetic model

The [program construction](recurrent-worlds-with-disagreeing-arithmetic.html) and the [homogeneous construction](homogeneous-arithmetic-returns.html) use the same arithmetic bound. With a single reading at negative we obtain the following results.

* Finite Weak Rigidity and Finite Inextensibility hold at positive.
* Tame Rigidity, Rigid Power and Weakly Rigid Power hold necessarily.

## A bound at positive

At positive the current extensions on each type quotient are all the internal subsets. Frege finiteness therefore agrees with internal finiteness, including on tuples. Indeed zero and successor iterate internally over the positive natural numbers using the set-coded term operations. Their orbit is an admitted inductive field, and each of its entries belongs to every admitted inductive field by internal induction. Its entries count exactly the indicated sizes by the deletion definition of successor. The tuple-haecceity convention gives the same count.

Write the arithmetic sentence in the source as θ = ∀u ∃v D(u,v), using bounded verification with any required certificates in v. At the negative visit B let b* be the least u failing this assertion. Every number i(n) from A lies below b*. The witness for n transfers by the initial numeral map and the entire segment below i(n) comes from A. This works also after enlargement, with the internal, possibly nonstandard N of A.

Suppose F is weakly rigid or inextensible at positive with infinite current extension. By internal choice take a function d on the current quotient of F-tuples onto the positive numbers. Use its graph pulled back to admissible representatives, allowing no pairs outside the field. At the negative visit let S consist of b in the negative numbers for which some tuple currently satisfying the entered F has positive return tuple with e(d)-value j(b). These return calculations include j on individual arguments. The set S exists internally in B using the presented return and its comparison graphs. For every n at positive we have i(n) in S. For weak rigidity a tuple of value n enters a tuple in F by weak persistence, and returns as its elementary image. The composite equation on numbers is ji = e there.

For inextensibility the entered field is weakly inextensible. Its projection covers every current tuple of e(F) at the positive return. Otherwise take a positive tester there omitting just a missed tuple at its current row, full at entrance. Lift it as the positive tag of an otherwise full negative tester. Every entered member necessarily passes, since on return it differs from the omitted tuple and subsequent returns preserve the distinction by elementarity. The missed tuple contradicts necessary inclusion. In particular the elementary image of a tuple with d-value n is covered, giving i(n) in S. In fact S now contains b* as well, by surjectivity of e(d).

If S is bounded, select its maximum. If it is unbounded, select its first member at least b*. In both cases the selected member lies strictly above all i(n). Use the uniform formula for this choice with an empty default outside these cases.

There is a **positive** tester U with full current extension, rejecting at its immediate negative visit precisely tuples with return value j(b) under e(d) for this selected b. The point is to admit this test **before** the negative visit.

* In the homogeneous construction substitute the incoming template of $F$. Use $e(d)$ and the transferred comparison graphs as variable parameters, just as in the [incoming label calculation](homogeneous-arithmetic-returns.html#bounding-the-possible-incoming-rows). Quantification over valid negative tuples is equivariant. The automorphisms fix every $j(b)$, and the definition selecting $b$ uses only the resulting set of numbers and arithmetic in $B$. Thus the rejection test is equivariant and has a label. No choice of a negative numerical parameter at positive is needed.
* In the program construction the comparison of the projected tuple with the graph of e(d) is a return-side set test on the second-language components of the tuple and j(b). It comes from a single positive set with parameters fixed. The negative extension of the entered F is given by its original program and return-side table. To form S, quantify over all negative admissible tuples in the mixed language of the source proof. The block and saturation elimination there applies to these tests unchanged, with the graph of d simply one more fixed positive parameter. The remaining return-side tests, including the comparison on the free tuple, pack by separation into one positive table. The local computation of S, the arithmetic cutoff and the final test are first-language formulas with the program of F substituted and its bank tagged as in that proof. Thus the tester has a positive program before entrance. It passes congruence since projection respects equality and d is on the quotient. The selected number itself need not be supplied by positive.

Every original member of F passes U here and at entrance, since the latter member returns with a value ji(n). The positive box test therefore gives necessary membership, either by marked recurrence or directly by the two equations for the homogeneous return. But S contains the selected value, so an entered F-tuple fails U. This contradicts weak inextensibility. The positive finiteness conclusion follows.

The [[internally-finite-rigid-power|internally finite bound lemma]] now gives full rigidity and both rigid powers at positive.

## Passing back through the negative visit

Here we use the single negative reading. Write z for projection to the next positive visit. In the homogeneous construction, a statement at the return means the image under $e$ of the positive truth set on representatives, evaluated at the tags. In particular, all universally quantified results just proved at positive transfer on **all** valid tags. Application, inclusion and necessity there use the transferred operations. A negative test can use any prescribed valid return tag with any congruent current row in $B$. If F is weakly rigid at negative, it is persistent by the general lemma in C. Then G = zF is weakly rigid at positive. Indeed any positive tester necessarily accepting every member of G lifts to a negative tester with full current row and that exact positive tail. It therefore necessarily accepts every current member of F by persistence. Weak inextensibility gives the desired containment on return. Thus G is rigid by the positive result. Since all proper continuations go through that return, F is rigid. This proves Tame Rigidity everywhere.

To verify the power property, take any rigid J ≤ G at return. Positive Gallin supplies E coextending J with both signs persistent. Then G ∧ E = J literally. For one inclusion use weak inextensibility of J and persistence of E. For the other, E → J necessarily holds on each current G-tuple by persistence of the negative sign of E and of J, so apply weak inextensibility of G.

Lift E to a negative relation L with positive tag E and current row testing E on the returned tuple. In the program version this is the bit-zero table calculation of the Gallin proof with arbitrary positive parameter E at the return. In the homogeneous version it is a local subset in B. Its current row respects equivalence, and both signs persist. Put H = F ∧ L. This relation is rigid below F, with zH = J. Indeed for a tester U necessarily accepting each current H-tuple, the tester L → U necessarily accepts each current F-tuple, yielding H ≤ U. Persistence is immediate, and rigidity at proper visits follows from J.

Consequently every rigid subrelation of G is the projection of a rigid subrelation of F. A tester necessarily accepting all current rigid subrelations of F therefore necessarily accepts each such subrelation of G after projection. The power of G is rigid, giving containment at all proper visits. Current containment is automatic, and the rigid power predicate is persistent in C. This proves Rigid Power at negative. With Tame Rigidity throughout, the two power predicates agree throughout, yielding Weakly Rigid Power as well.

## A stack at the negative point

Use the [homogeneous construction](homogeneous-arithmetic-returns.html) with its $A,B,T,e,i,j$ and the same bounds for incoming rows. We now obtain both **necessary Finite Weak Rigidity** and **necessary Finite Inextensibility**. We retain necessary Well-Ordering, both B schemas, Gallin Extensional Comprehension and ND at positive, and the disagreement about arithmetic.

### Rows and equality

Use the [reduced-power stack](reduced-power-stack.html) within $B$. Throughout, indices, finite words, trees and arrays at negative are internal to $B$. Replace the row of a negative relation $(Y,z)$ by an arbitrary array of rows
$$
 (Y_{m,s}:m\in\omega^B,\ s\in(\omega^{<\omega})^B).
$$
Each row is any $B$-subset of the product of the raw negative argument domains. Evaluate at $(0,\epsilon)$. A tree is *broad* if it contains the empty word, is closed under prefixes and has cofinitely many immediate successors at each node. Intersections of finitely many broad trees are broad.

The stack moves $K_{m,s}=H_s P^m$ remove $m$ layers, then push along $s$. They leave individuals and tags fixed. Explicitly the row $(l,w)$ of $K_{m,s}Y$ reads the following old row, with words concatenated by juxtaposition.
$$
 (m,(s\upharpoonright (|s|-l))w)\quad(l\le |s|),\qquad
 (m+l-|s|,w)\quad(l>|s|).
$$
The pair on the right in the applicable case also indexes the composite move $K_{l,w}K_{m,s}$, by the same prefix calculation at each further row. Thus $P^{|s|}H_s$ is the identity, even at nonstandard lengths. The entrance $J$ uses the same incoming row at every index, so every stack move fixes entered arguments.

Require every row of a valid negative representative to respect lower equivalence on valid tuples, and its tag to be valid at the positive return. Keep positive comparison as before. Two valid negative representatives are equivalent if their tags agree under $e(E_+)$ and, for each $m$, the whole rows agree on valid tuples for all $s$ on some broad tree. In particular this tests the current row. This is again a type recursion, since the positive comparison uses just the entered rows on lower tuples. Constant entered arrays and $zJ=e$ give congruence of $J$.

Every move preserves validity. Removals preserve equivalence. If two negative representatives agree, then for each $m$ their $K_{m,s}$ images agree on a broad tree of $s$. Indeed take the comparison tree at $m$. At any retained $s$, the first $|s|+1$ layers compare on the subtrees at its successive prefixes, and the rest use the old comparison trees for layers above $m$. For a tuple use a common tree for its finitely many coordinates.

### Terms and necessity

The automorphism argument for incoming labels is unchanged. The indices are fixed, the action on arrays is row by row, and fixing each lower argument fixes every subset of their product, hence each array of such subsets. Both the comparison by broad trees and the stack moves are equivariant.

For term operations keep the two equations for $J$ and $z$ and require the negative raw operation $g$ to commute exactly with each $K_{m,s}$ on valid inputs. Projections and compositions do so. In forming a relation with prescribed current readings, choose the positive $f$ just as before, using the negative prescription at $Jp$ as its incoming row. On a valid negative assignment $y$ take tag $e(f)(zy)$, and at $(m,s)$ use the negative current prescription on $K_{m,s}y$, evaluated on **all** fresh arguments. This is an equivariant definition of one array in $B$. Each row respects lower equivalence. For equivalent assignments the rows agree on all arguments simultaneously on the common tree at each $m$. Tag validity and agreement transfer from $f$. The entrance equation holds since the entered assignment is fixed by the stack. Exact commutation follows from the composite formula and invariance of tags.

These operations are determined up to whole identity by the two current readings. Agreement at positive and at negative on $Jp$ gives positive equality by the entrance equation. Transfer gives agreement of the tags at negative. Agreement at each $K_{m,s}y$ gives agreement at every row by commutation. This proves the same uniqueness used for sections, abstraction and Logical Equivalence. Current singletons still separate, using an empty incoming row at positive and a current singleton with other rows and tag empty at negative. Thus the term argument gives C.

The box test at positive is unchanged since $Jp$ is fixed by every move. At negative it is
$$
 (\Box U)_-(y)\quad\Longleftrightarrow\quad
 e((\Box U)_+)(zy)\ \land \forall m\,\exists\text{ broad }D\,\forall s\in D\ U_-(K_{m,s}y).
$$
Indeed compare the proposition with top, using the two equations and exact commutation. In particular for a closed formula the tree test reduces to negative truth and the tag tests positive necessity. Closed sentences true at both signs therefore hold necessarily at both, and a closed sentence true at either sign stays possible at both. This gives both B schemas. Every internal subset of each current quotient still occurs by the singleton construction with that subset in place of the singleton. Hence both local well-orders are available, giving necessary Well-Ordering. The two Peano presentations and their Frege comparisons are unchanged. Positive ND follows from $zJ=e$. The positive Gallin construction uses the same test $e(X)(z\bar y)$ at every entered row. Since removals and pushes preserve the projection, the argument for persistence of both signs still applies.

### Both finite bounds

The earlier positive bound applies unchanged. In the inextensibility test for a missing projected tuple use the omitting tag with every stack row full. For the final positive tester the entered row is constant across the stack and its definition is still equivariant. The positive box test thus gives the same contradiction.

At negative, finiteness of an internal tuple field in $B$ implies Frege finiteness by the earlier counting argument. Indeed successor, cardinal evaluation and all current predicates are internal there, so the induction on sizes and deletion of one tuple work with $B$'s own numbers. Suppose $F$ has infinite current field $E$ in $B$. Work in $B$ and choose representatives $a_k$ of distinct tuples in $E$. Write $H_n$ for a one-letter push and $G_n$ for the current field of $H_n F$.

* If $F$ is weakly rigid, weak persistence gives $H_n a_k\in G_n$ for cofinitely many $n$ for each $k$. For cofinitely many $n$ choose the greatest $k(n)\le n$ such that these memberships hold through $k(n)$. Each fixed bound is eventually exceeded, by internal finite intersection. Take $b_n=H_n a_{k(n)}$.
* If $F$ is inextensible, $H_n F$ is weakly inextensible for cofinitely many $n$. Then $P[G_n]$ contains $E$. Otherwise, for a missed tuple take a tester with top tag, full except for omitting its class at $(1,\epsilon)$. Every member of $G_n$ necessarily passes by the box test, but inclusion fails at layer one since $PH_n F=F$. Choose $b_n\in G_n$ with $P b_n$ equivalent to $a_n$.

In either case, on a cofinite set of good $n$ we have $b_n\in G_n$, and each fixed tuple equals $P b_n$ modulo equivalence for only finitely many good $n$. Use a tester with top tag and all rows full except at $(0,nw)$ for good $n$, where it omits the tuples $x$ for which $P^{|w|}x$ is equivalent to $b_n$. This array belongs to $B$ and respects equivalence by the removal rule. A current tuple $a$ can fail after pushing along $nw$ only if $H_n a$ is equivalent to $b_n$, hence only if $a$ is equivalent to $P b_n$. Delete the finitely many such first branches. The remaining tree is broad, so each current member of $F$ passes necessarily. But inclusion fails at cofinitely many first letters by the $b_n$. This contradicts weak inextensibility in both cases.

Thus both finite bounds hold at both signs and hence necessarily. The [[internally-finite-rigid-power|internally finite bound lemma]] gives the rigidity and power consequences.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 26 December 2026.
