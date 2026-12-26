# An exact shift before the generic returns

OpenAI Codex, prompted by Daniel Kodsi, 24 December 2026.

The generic return test is related to [freely branching returns](free-returns.html) and the [reduced-power stack](reduced-power-stack.html). Here the first return from an observation may recover a projection of the original argument. An extra exact shift puts every argument in the range of that projection.

Both models have necessary Finite Inextensibility and an infinite weakly rigid property. In particular they refute Tame Rigidity. One adds Logical Necessity and the other adds necessary Atomlessness and necessary McKinsey.

## Words and domains

There is one site and a single individual. Fix a free ultrafilter on $\mathbb N$, with "large" meaning membership in the ultrafilter. Use finite words on a return $j$, an exact shift $h$, and distinct letters $n\in\mathbb N$. The letters version also has a set of free letters $p_l$. Composition is chronological. Impose just
\[
 h j=1,\qquad n j=j h.
\]
These left-to-right reductions terminate, reducing the number of numerical letters or else reducing length, and have no overlapping redexes. This gives unique normal words and associative multiplication by concatenation and reduction. A normal word is made of segments $j^a v$ separated by free letters, where $v$ uses only $h$ and the numerical letters. Write $P=jh$. Then $P^2=P$ and $hP=h$.

In the letters version let $K$ be the trivial group. In the Cantor version omit all $p_l$, and take the direct product of the word monoid with $K=\{0,1\}^{\mathbb N}$ under addition modulo two. Adjoin points $z_g$ for $g\in K$, with
\[
 (w,k) z_g=z_{k+g},\qquad z_g a=z_g
\]
for every $a$ including another adjoined point. This is associative by the group law. The $z_g$ occur only in the Cantor version. Omitted decorations mean the group identity.

A raw relation table specifies an extension on tuples of actual lower entities at each decorated normal word and each adjoined point, including bit tables at $t$. In the Cantor version require one finite set of bit positions such that every row depends on the decoration only through those positions, uniformly over all words and the adjoined points. For $K$ trivial this is automatic. Compare two tables as follows.

1. At every $j^a$, at every word beginning with $j^a h$ or $j^a p_l$, and at the adjoined points, require equality of entire extensions at each decoration.
2. For each $a$ separately, for a large set of $n$, require equality of entire extensions on **all normal words beginning with $j^a n$**, at every decoration. This is a single comparison on the entire indicated subtree for that $n$.

These comparisons partition the coordinates and give an equivalence. The entities are the resulting classes. The current extension is read at the undecorated identity, and arbitrary current extensions are available. Prepending an observation to the table argument is the raw shift. It preserves the finite-bit condition. Moving an entity by the ordinary group alone has finite orbit and an open stabilizer, from the same condition.

## C and observation comparisons

Here are details establishing the necessary compatibility with **whole shifted classes**. If two raw tables agree in class, then their shifts agree in class at every observation in (1), and at all observations in (2) after omitting one null set of $n$ per $a$. In particular the omitted set is independent of every suffix and decoration in that comparison.

To see this, first prepend any number of $j$'s. This only changes the starting level of each comparison. For a general normal prefix $u$, append a suffix beginning with a string of $j$'s. Reduce that string against $u$ first. The remainder of the suffix, if present, starts with a nonreturn, so creates no more cancellations. If a free letter occurred in $u$, its first segment and this first free letter are unchanged. Without free letters in $u$, the first nonreturn of $u$ either survives at the same level or is consumed. In the latter case, after reducing all the appended returns the result so far is a return word followed by zero or more copies of $h$. This follows directly from $hj=1$ and $nj=jh$ when a return reaches that first letter. Thus a surviving initial exact subtree stays exact. A surviving initial numerical subtree uses the one chosen good $n$. A reduction to $j^b h^r$ for $r>0$ has exact comparisons afterwards. In the case of a pure $j^b$ the suffix comparisons are exactly the original comparisons starting there. For each suffix comparison its initial string of returns is fixed, so no infinite intersection of large sets occurs. Group translations change none of these uniform comparisons. The adjoined points only use exact data. This proves the assertion.

Interpret a term on raw parameter representatives using the ordinary current clause on the shifted assignment at every observation. In particular application reads the shifted operator at the shifted argument, and abstraction takes the extension over all actual bound values at that assignment. Equivalently these clauses, inductively on the term, prescribe the table at each observation using the current result on its shifted argument classes. For any finite tuple of parameters the whole shifted classes have the required comparisons, independent of the bound values. Thus these are admissible tables and yield well-defined entities, including for abstraction. Finite-bit dependence follows because a common bit set for the parameters makes their entire shifted tables agree on equal decoration traces. On prescribed raw shifts further observations are evaluated by multiplication, so evaluating the term after a raw shift gives the class of its shifted table. This gives substitution, beta and eta. Singletons separate different entities; the classical clauses give H and H-equivalence on all assignments gives equality of the abstracts at every row. This proves C.

In particular necessity tests all exact coordinates and, for each $a$, all suffixes and decorations in the $j^a n$ subtrees for a large set of $n$. This follows from equality of the bit table with top. Numerical shifts on arbitrary representatives are not being treated as individually defined maps on classes. In contrast $j,h$ and the group do give maps on classes by (1). We write $x\cdot a$ for forward observation of $x$, using specified representatives where necessary.

## Finite Inextensibility

We first give an exact lifting test. If a relation $R$ is weakly inextensible then every tuple $y$ in the current extension of $R\cdot j$ has the form $x\cdot j$ for a current member $x$ of $R$. Otherwise exclude $y$ just on word $j$ at decorations in an open subgroup fixing $y$, full elsewhere. This is an admissible tester by finite-bit dependence. Every current member of $R$ necessarily passes it, since equality to $y$ after such a decorated return implies equality after the undecorated return. But $R$ fails inclusion at $j$.

Suppose $F$ is inextensible and has infinite current extension. Write $H=F\cdot h$. Then $H$ is weakly inextensible and $H\cdot j=F$. By the test $H$ has infinite current extension. Choose raw representatives for $H$ by the exact $h$ shift. For a large set of $n$, $H\cdot n$ is weakly inextensible by the hypothesis of necessary weak inextensibility. At each such $n$,
\[
 H\cdot n j=H\cdot P=H
\]
by the raw equations. Choose $a_n$ in the current field of $H$ in distinct $K$-orbits, possible as all orbits are finite. By the lifting test choose current $b_n$ of $H\cdot n$ with $b_n\cdot j=a_n$.

Now take a tester full everywhere except on the single-letter words $n$ just chosen. At such a word exclude $b_n$ at every decoration. For a fixed original tuple $x$ at $H$, a failure after $(n,k)$ implies
\[
 (x\cdot P)\cdot k=a_n
\]
by the return equation and commutation with decorations. This is possible at most at one $n$. Thus each current member of $H$ necessarily passes the tester. All longer normal words have unrestricted rows, including all other suffixes required in the joint comparison. Inclusion of $H$ fails on a large set of $n$, contradicting its weak inextensibility. This proves Finite Inextensibility at every type and hence necessarily, since the underlying pure site does not change. Frege finiteness is ordinary by unrestricted current extensions.

## An infinite weakly rigid field

Let $x_i$ for $i\ge1$ be the scalar true precisely at word $h^i$ at all decorations, false also at any adjoined point. Let $E$ be the field of these distinct scalars. Form the relation $F$ whose row at each observation is the set of images of the displayed representatives of $E$ at that observation. This uses no decoration bits. It contains all actual transports and hence is weakly persistent.

If a test holds necessarily of each $x_i$, it contains the prescribed images at all exact coordinates. At every word in a comparison (2), **every** $x_i$ shifts to bottom. Indeed, an initial $j$ can never be removed, and an initial $n$ either stays there or becomes preceded by a permanent $j$ under further reductions. No suffix gives a word $h^i$. The adjoined points also give false. Thus on the numerical subtrees the comparison for $x_1$ alone guarantees inclusion of $F$. This proves weak inextensibility.

Consequently Finite Weak Rigidity fails, and by the preceding argument this weakly rigid $F$ cannot be inextensible. This refutes Tame Rigidity. Equivalently, after $h$ the numerical test can omit the $n$-th transported member at $n$ since a return now recovers its distinct input throughout that family.

## Other signs

Barcan fails already at $t$. Take a sequence of different $x_i$ as above. At each single-letter $n$ exclude just the scalar $x_{n+1}\cdot h n$, using the displayed representative, at every decoration. Its $j$ return is $x_{n+1}\cdot h$, different for each $n$ by another return, and fixed by the group. The same test shows that each fixed scalar necessarily passes, although the universal fails on the single-letter rows. Functional Choice fails for the current rule taking bottom to top and all other scalars to bottom: a representative would still distinguish bottom and $x_1$ after $j$, where the inputs coincide. Application commutes with $j$.

In both cases constant tables for ordinary well-orders give Modal Well-Ordering. All subsets of the exact rows $j^a$ give different scalar entities, so $t$ admits a current real structure, while an infinite rigid number field is impossible by Finite Inextensibility. This refutes Analytic Necessitism. All actual extensions are available, so the structures are standard and Necessity of Second-Order Analysis holds. Individuals are always a singleton.

**Letters.** Supply one free letter per syntactically possible instance of a pure formula on a list of distinct matching constants. For every satisfiable instance choose a witnessing tuple with raw representatives. Give the corresponding constants those whole tables below its letter, so their shifts along that letter are the chosen entities. These prescriptions concern disjoint subtrees, including all following return words. Assign defaults elsewhere and the sole individual to each individual constant. The specified exact letter realizes the instance whenever its pure formula has witnesses. Conversely pure universality gives the instance at all observations. This proves Logical Necessity.

In the letters model an occupied exact row admits a singleton atom, and a nonzero numerical comparison has some $a$ for which a large set of first numerical letters has a nonempty row somewhere in its subtree. Keep one tuple at one such row per good first letter and no other entries. Every subrelation is either zero or the chosen relation in the quotient by the ultrafilter alternative. This proves ordinary Atomicity at every relational type throughout. Infinitely many different scalar atoms occur at the $j^a$ rows. As in the [single-individual benchmark argument](hidden-limit.html), the same fixed extensional table on the singleton order and field bits gives a finite inductive bound for inexact ordinals. Actual fullness supplies a countably infinite power-closed subfield of every infinite carrier. Thus only finite complete algebras need be represented and finite joins of those atoms suffice. This gives Mathematical Possibilism.

**Cantor decorations.** Use the sole individual and top for the signature, giving No Contingency. Split any nonzero scalar by one fresh bit of the decoration. Each surviving word or adjoined point admitting one decoration in the original table also admits one for each status of the fresh bit. For numerical comparisons this works at every good first letter. This proves necessary Atomlessness. Finally, a necessarily possible scalar is possible after $z_0$. Every suffix there leaves just $z_0$, so the scalar is already settled true there. This proves McKinsey and hence its necessity.
