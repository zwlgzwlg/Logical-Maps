# Stack with erasures of sites in equivalence classes

We combine the return rule of [Ultrafilter stack](ultrafilter-stack.html) with [partial class isomorphisms](partial-class-isomorphisms-with-terminals.html). We work in ZFC. All the following assertions hold at the single object. Weakly Inextensible Comprehension, Finite Weak Rigidity, Finite Inextensibility and Atomlessness hold necessarily. Actuality, Vicinity and Transversal fail.

The stack makes it possible to delete one new tuple at each of many entrances without deleting a fixed original tuple on a large set. The erasures preclude a strongest truth. Since an erasure can identify distinct tuples, we will use common further erasures to verify the deletion test.

## Ordinary moves and stack words

Let $A$ have $\aleph_1$ equivalence classes, each of cardinality $\aleph_1$. Let $M$ consist of all isomorphisms $k:A\setminus D_k\to A$ for countable $D_k$. Write $lk$ for $l$ after $k$, deleting a site if either step deletes it. This is again an isomorphism from the complement of a countable set onto $A$. Let $G$ be the automorphism group. In the proof, permutations of sites always preserve the equivalence relation.

A countable partial isomorphism extends to a permutation. Indeed, match the remaining classes bijectively and then the remaining points in corresponding classes. One can instead prescribe countably many deaths outside the domain of the partial isomorphism and carry out the same construction on the survivors. A move is live on $T$ if $T$ misses $D_k$. Fixing $T$ means being defined there and equal there to the identity.

The following facts apply to every countable $T$.

* If $k$ is live on $T$, some permutation $\pi$ makes $\pi k$ fix $T$.
* Two moves $u,v$ fixing $T$ have a common continuation with both further moves fixing $T$. Choose $z$ fixing $T$ and killing exactly $D_u\cup D_v$ by bijecting the surviving sites within each class, keeping $T$ fixed. Then $z=(zu^{-1})u=(zv^{-1})v$. Both $zu^{-1}$ and $zv^{-1}$ are legal moves fixing $T$, since the inverses are total and $z$ has already killed all points missing from their respective ranges.

Independently take words in $H_i$ for $i\in\omega$ and $R$, read left to right. Erase each $H_iR$ when reducing. The unique reduced form is $R^mH_{i_1}\cdots H_{i_d}$. Indeed, scan from the left, popping an entrance when possible at each return. Inserting or deleting an adjacent $H_iR$ does not affect the scan result, so reduction respects concatenation. Use $\epsilon$ for the empty word.

Fix a free ultrafilter $U$ on $\omega$. A broad tree of **unreduced** words contains $\epsilon$, is closed under prefixes and includes at each retained node the $R$-child and a $U$-large set of $H_i$-children. Finite intersections are broad. The tree of continuations at a retained word is broad too.

## Domains and C

Use one point. Individuals are the natural numbers, fixed throughout. By induction on types, a raw relation table $P$ has a row $P(k,w)$ of local argument tuples at every ordinary move and word. Use just the empty tuple for propositions. The row depends only on the reduced word and satisfies two further conditions.

1. One countable pin $S\subset A$ suffices for the whole table. Moves agreeing on $S$, including deaths, give identical rows at every word.
2. $P(\pi k,w)=\pi[P(k,w)]$ for $\pi\in G$, using ordinary transport on the tuple domains.

Take all such tables modulo agreement of **whole ordinary profiles** on some broad tree. The current row is $P(1,\epsilon)$. Use raw shifts
$$
 P_{k,w}(l,v)=P(lk,wv).
$$
These have pin $k[S]$ on the live inputs and retain equivariance. Ordinary shifts alone are well defined on the quotient. Agreement of moves on a pin gives equality of whole shifted tables at any fixed word, by postcomposition. In particular every tuple is fixed by all permutations fixing its pins. Return $j$ induced by $R$ is well defined since that child is mandatory. A specific entrance uses a representative, and for that representative $j[P_{1,H_i}]=[P]$. More generally two representatives give identical shifted classes at **all** ordinary moves for every retained word of a witnessing broad tree, by taking its continuations.

Any set $E$ of tuples invariant under permutations fixing a countable $S$ occurs as a current extension. Use the table $L_E$ with row $\pi[E]$ at words reducing to $\epsilon$ and moves $k$ live on $S$, where $\pi$ agrees with $k$ on $S$. Elsewhere put the empty row. Invariance gives independence of the permutation, and the table is equivariant and pinned by $S$. This applies in particular to singletons and to the actual row of any given table using its pin.

Choose representatives of the finitely many parameters, and at $(k,w)$ use their shifted classes. Constants may use zero and full tables. Logical constants have their usual current interpretations at each pair, including identity of whole values and quantification over the local domains. Application takes the section of the function table at the shifted argument. An abstraction at $(k,w)$ has as row the extension of its body on this shifted assignment with the new bound arguments ranging over the whole domains.

The clauses respect reduction. The parameter pins together pin the resulting table. Postcomposition by a permutation permutes the shifted assignment, giving equivariance by bijective relabelling at quantifiers and abstractions. Changing representatives has no effect on the rows for all $k$ and all words in a common broad tree, uniformly in newly bound arguments. For term commutation use the computed representatives. A term table shifted at $(k,w)$ represents the value on the shifted assignment. For application take the section at $(lk,wv)$, and for abstraction the two assignments of the body there coincide since $(P_{k,w})_{l,v}=P_{lk,wv}$. This proves the inductive assertion and gives substitution by using the computed representative of the substituted term. Beta follows by sectioning the abstract and eta by reconstructing each row from all its sections. Classical current truth and the conversion laws give H, with singletons separating distinct values. H-equivalent formulas agree on every shifted assignment with arbitrary further arguments, giving identical abstract tables as required by C.

Consequently $\Box\phi$ holds just when the computed truth table is true for all ordinary moves at every word of some broad tree. Necessary inclusion of relations likewise tests inclusion of entire rows. These follow from equality to top and the quotient definition. A true closed pure sentence holds necessarily since there is just one object. In particular the local finiteness and comprehension laws below hold necessarily.

## Weakly Inextensible Comprehension

Given a current extension $E$, take $L_E$ as above. Suppose $Y$ necessarily accepts each original member separately. For a row of $L_E$ at $k$ live on $S$ and a word reducing to $\epsilon$, let $b\in\pi[E]$. Choose $v\in G$ agreeing with $k^{-1}$ on a pin of $b$ and on $k[S]$. Then $v\pi$ fixes $S$, so $vb\in E$, and $k(vb)=b$. The mandatory empty word in the test on $vb$ places $b$ in $Y(k,\epsilon)$, hence at every occurrence of that reduced word. All other rows of $L_E$ are empty. Thus $L_E\le Y$, proving the required weak inextensibility without intersecting a family of broad trees.

## A single omission test

Suppose $F$ has infinite current extension $E$. Choose distinct $x_0,x_1,\ldots$ in $E$ with representatives and a common countable pin $T$, possible by countable union. Fix a representative of $F$ and put $V_i=F(1,H_i)$. Suppose that on a large set $I\in U$ we have
$$
 y_i\in V_i,\qquad u_i\,j y_i=x_{d(i)},\qquad u_i\in M\text{ fixes }T,
 \qquad d(i)\longrightarrow\infty\pmod U .
$$
The last condition means that each fixed bound is exceeded on a $U$-large subset of $I$.

Enlarge $T$ to a countable $T'$ including pins for all $y_i$. Define $Y$ to have full rows except at words reducing to a single $H_i$ for $i\in I$, with ordinary move $k$ live on $T'$. There delete just $k y_i$. This gives a table pinned by $T'$ and equivariant. It cannot be above $F$, since already at $k=1$ it omits $y_i$ on a large set of first entrances.

Nevertheless **each fixed tuple** $a$ necessarily passes. Use a representative for $a$. A failure at such a row gives
$$
 k[a_{1,H_i}]=k y_i,\qquad k a=k\,j y_i
$$
by returning, since ordinary shifts commute with $j$ and $H_iR$ cancels. Normalize $k$ by a permutation to obtain a move $v$ fixing $T'$ with $v a=v\,j y_i$. Amalgamate $v$ and $u_i$ over $T$, writing $z=bv=cu_i$ with $b,c$ fixing $T$. Then $za=c x_{d(i)}=x_{d(i)}$. Two different values of $d(i)$ cannot arise for this fixed $a$. Indeed one more common continuation over $T$ of the corresponding two $z$'s would identify the two distinct $x$'s, since the further factors fix both. Thus the bad indices, even allowing any $k$, form a $U$-small set. Keep every word all of whose entrance letters avoid those indices. This tree is broad and reduction never inserts a new letter. It witnesses $\Box Y[a]$, including at words with cancellations. This contradiction to weak inextensibility will be used twice.

### Weak persistence

If $F$ is weakly persistent then for each fixed $n$ the set
$$
 I_n=\{i:[(x_n)_{1,H_i}]\in V_i\}
$$
belongs to $U$ by the test $\Box F[x_n]$. On $I=I_0$ take $d(i)$ greatest among $n\le i$ with $i\in I_n$. It tends to infinity modulo $U$ by intersecting $I_0$, $I_n$ and the cofinite set $i\ge n$ for each fixed $n$. Take $y_i=[(x_{d(i)})_{1,H_i}]$ and $u_i=1$. The omission test rules out weak inextensibility. Thus every weakly rigid relation has finite current extension.

### Inextensibility

If $F$ is inextensible, it is weakly inextensible here and its entrance value $F_i=[F_{1,H_i}]$ is weakly inextensible for $i$ in some $I\in U$. For such an $i$ take a new tester $Z$ full except at words reducing to $R$ and moves $k$ live on $T$, where it omits $kx_i$. This is a legal $T$-pinned table. At $(1,R)$ the return of $F_i$ is $F$, whose current row contains $x_i$. Hence $F_i\not\le Z$. By weak inextensibility some $y_i\in V_i$ does not necessarily pass. At a failing row we must have $k\,j y_i=kx_i$ with $k$ live on $T$. Normalize by a permutation to obtain $u_i$ fixing $T$ with $u_i\,j y_i=x_i$. Apply the omission test with $d(i)=i$. This rules out infinite current extensions also for inextensible relations.

External finiteness implies Frege finiteness because the corresponding finite iterate of successor on zero counts the current tuple set, by induction deleting one tuple. Conversely the set of these iterates is an admitted inductive field of cardinalities, being invariant under all permutations. Thus only such iterates can be finite cardinalities. This proves both finiteness schemes, and also the Axioms of Infinity at $e$ and $t$ since the individual domain is infinite and distinct site liveness bits give infinitely many propositions. In particular Inextensible Comprehension and Finite Weak Inextensibility both fail.

## Atomlessness and failure of Actuality and Vicinity
 Let $p_a$ test that site $a$ is live, independently of the stack word. For any nonzero table and site $a$ outside its pin, intersect it with $p_a$ and with its complement. Both parts are nonzero. Indeed at every word, any occupied row can be retained both by a move live at $a$ and by a move killing $a$, while agreeing on the pin. A broad tree witnessing zero for either part would thus witness zero for the original table. This works at every relational type. In particular no truth can be strongest. Given any proposed vicinity with pin $S$, kill a fresh $a$ while fixing $S$. The vicinity still holds at the mandatory empty word with this move, whereas the originally true $p_a$ is now impossible.

## Failure of Transversal

The $p_a$ are distinct, by erasing just one point. Suppose a Transversal for properties of propositions has pin $P$. Choose an equivalence class $C$ disjoint from the union $B$ of all classes meeting $P$. The extension $E=\{p_a:a\in C\}$ is admitted using one site in $C$ as pin. Its unique selected representative $Y$ is fixed by all permutations acting within classes and fixing $B$ pointwise, by equivariance and uniqueness.

Take a countable pin $S$ of $Y$ containing $P$. Move its part outside $B$ to a disjoint copy within the same classes by such a permutation. The resulting set is another pin of $Y$ at the empty word, since equality in the quotient implies actual equality of all ordinary rows there. Erase the copied part by a move $k$ fixing $S$. By the first pin the row at $k$ is $E$. By the second pin, postcomposing $k$ with a permutation exchanging $C$ with a further class outside $B$ and fixing all remaining classes pointwise cannot change this row, since all surviving pin entries are in $B$. But equivariance sends $E$ to the distinct field indexed by the other class. This contradiction refutes Transversal.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.
