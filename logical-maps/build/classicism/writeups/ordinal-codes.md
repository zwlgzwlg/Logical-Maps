# Numerical codes at a self-atom

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 1 January 2027.

**Claim.** Over C assume ND, Mathematical Possibilism and that scalar atoms are self-atoms, all locally. If the numbers counted at $t$ inject into the inexact ordinal benchmark $H$ over individuals, then propositional Infinity is necessary. In particular **Potential Infinity at $e$ suffices**. Without the injection, any counterexample to the implication without Potential Infinity must still have a field of unique codes for the subsets of the numbers by value. This conclusion about codes includes every admitted subset, without a rigidity requirement on its given presentation.

Suppose propositional finiteness is possible. Use the finite-range lemma, writing $N$ for the numbers counted at $t$, of type $\nu=(tt)t$. Mathematical Possibilism supplies current Infinity at $t$ and a scalar atom $a$. The Peano guard for $N$ holds throughout. Put
$$
 c=\forall p(\Diamond p\to\Box\Diamond p).
$$
It holds here by ND. We have $\Box\Diamond a$ and $a\le c$. At any $c$-point, truths that are boxes and failures of boxes persist therefrom, by 4 and the definition of $c$. At these points the finite-range argument’s restricted Barcan step gives $\forall x\Box(c\to F(x))\to\Box(c\to\forall x F(x))$ at all types. The same note proves that at any point where $a$ holds, every numerical sequence of propositions below $c$ has finite range. At the original point there is no injection of $N$ into the scalar atoms.

## Codes

Use the literal predicates $P:\nu t$ of the form $\lambda n.\,a\land Nn\land Y(n)$, and read a code at $n$ by $\Diamond P(n)$. Take their field by existentially quantifying $Y$ in the equation for $P$. At any $c$-point numberhood is equivalent to $\Box Nn$ by Frege persistence. Thus both signs of numberhood there persist to later $c$-points. In particular a current nonnumber cannot be read positively, since $a\le c$.

If two codes agree in reading on current numbers, their readings agree for every current argument. For each such argument the agreement persists, since each possibility is settled at a $c$-point. Wherever $a$ holds, a code agrees with its reading. Indeed, if false there, its negation is entailed by $a$ since $a$ is a true atom, and the code itself entails $a$. Hence the two codes agree under $c$ necessarily on each current argument. The restricted Barcan step gives agreement for all arguments wherever $c$ holds. Both vanish off $c$, so they are identical.

For existence, fix a current predicate $Q$ of numbers. At a visit where $a$ holds, the sequence $n\mapsto c\land Q(n)$ on the numbers has finite range, by the finite-range lemma. Use the canonical finite predicate $B$ on that range, obtained by finite unions of haecceities. Such predicates exist by internal finite induction, as in the [finite truth table argument](possibilism-plenitude-infinity.html). Write $E_b(n)$ for the identity $b=(c\land Q(n))$.

At this visit every number satisfies some $E_b$ with $b\in B$. For each present number the witness continues to work, by persistence of identity and the haecceity in $B$. Nonnumberhood persists under $c$. The restricted Barcan step therefore gives
$$
 \Box\big(c\to\forall n(Nn\to\exists b(Bb\land E_b(n)))\big).
$$

For every canonical finite $B$, internal induction at the same visit gives
$$
 \Box\big(c\to\exists Y\,\forall n\big((Nn\land\exists b(Bb\land E_b(n)))
       \to (Q(n)\leftrightarrow\Diamond(a\land Y(n)))\big)\big).
$$
The empty field is immediate. Adjoin the haecceity of $b$. At a later $c$-point take the $Y$ already supplied for the old part. Replace it by $Y\lor E_b$ if $b$ holds there, and by $Y\land\neg E_b$ otherwise. Both signs of $E_b(n)$ are settled there, and $a$ is possible. Thus the reading is unchanged outside this class, and on this class is the present truth value of $b$, precisely $Q(n)$. This works on every local argument of the later point. The induction places the existential *inside* the box.

Combining the displays, $Q$ is representable at every later $c$-point by clipping the indicated $Y$ to $a\land N$, since numbers persist. A failure for $Q$ at the original point, conjoined with $c$, would have remained possible at the visit with $a$ by original ND. This proves existence.

## Size and contradiction

Order the codes by inclusion of the subsets they represent. This is a complete Boolean algebra by comprehension and uniqueness, taking unions by existential quantification over any given family. If $N\hookrightarrow H$ it is small. Indeed, given $H<X$ for a subfield of codes $X$, take the image $A\subseteq X$ of $N$ by composing the injections. Then $A<X$, since $A$ embeds into $H$. If $X$ were power closed, a subfield strictly smaller than $X$ would supply unique codes for all subsets of $A$. Transport each subset represented in $X$ along the bijection $N\to A$ and relate its code to the unique new code. This injects $X$ into that strictly smaller subfield, a contradiction.

Mathematical Possibilism now identifies this algebra with a principal interval of propositions. Its singleton codes, indexed by $N$, go to distinct scalar atoms, contrary to the finite-range lemma.

Under Potential Infinity at $e$ the Peano numbers at $t$ and $e$ are presently isomorphic by the common zero and successor recursion. Sections 1–2 of the map's ordinal threshold argument inject the latter numbers into $H$, by sending $m$ to the test for a well-order containing an $m$-member subfield. This uses no Atomicity hypothesis. With one individual throughout the benchmark can be finite. The code algebra then need not be small, as realized by [the counterexample](proof-cantor-linear-pairing.html).

## Finite ranges at a return

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 1 January 2027.

At R assume local ND, Mathematical Possibilism (MP), scalar atoms are self-atoms, and possible finiteness at t. Let D be the field of scalar atoms here. Then D is infinite, but every numerical sequence of subsets of D has finite range by extension.

All subsets and sequences here and below are admitted. Counts are internal, using the numbers counted at t. In particular no external enumeration or choice of spellings is needed.

### A guard for returning to the original reading

Put
\[
 c=\forall p(\Diamond p\to\Box\Diamond p),\qquad
 D(x)=\Box\Diamond x\land\Box(x\to\operatorname{Atom}(x)).
\]
ND gives c at R. At any c-point D picks out exactly the self-atoms. Indeed any disjoint nonzero parts of such an x would remain possible wherever x holds, contradicting atomhood there. Thus D gives the required field at R. D persists, and at a c-point its failure on a given x persists too, since failure of a boxed clause is a possibility. Whenever x and D(x) hold, c holds. Every truth r then satisfies x ≤ r and so is necessarily possible. Apply this to r = ◇p and use transitivity.

At any c-point we have the restricted Barcan step
\[
 \forall x\Box(c\to P(x))\ \Longrightarrow\
 \Box(c\to\forall x P(x)).
\]
Indeed the whole antecedent remains possible. At a later c-point with even a fresh counterexample y, the violation \(c\land\neg P(y)\) would remain possible on going to that antecedent, a contradiction.

By [the finite partitions argument](proof-stone-partition-returns.html), MP gives local Infinity at t, the Peano guard holds throughout by c, and the finite powerset instances of MP give arbitrarily many disjoint scalar atoms at R. That argument uses only finite disjunctions for the powerset codes. Pick one such atom a. At any visit S where a holds it entails every current truth, a remains possible throughout, and c holds. In particular current distinctions persist, by applying necessary possibility to inequality and using necessity of identity.

### At S the entire interval below c has no injective numerical list

Suppose there is such a list \(p_n\). Take its current successor graph G between entries. Write
\[
 L(z)=\forall r(r\to\Diamond(z\land\Diamond r)),\qquad
 f(p)=c\land\exists y\,[y\land L(a\land G(p,y))].
\]
For every current n at S, \(f(p_n)=p_{n+1}\) literally. Indeed a entails the whole current verdict that the outputs on \(p_n\) are exactly \(p_{n+1}\). At a later c-point the intended output passes L since a is possible and every truth there remains possible. Any different local y fails L, by using its difference from the intended output as r. After identification at a the difference could no longer be possible. Off c both sides are false. This proves necessary equivalence, with no requirement that G itself remain functional everywhere.

No finite field containing the first entry is closed under f, by induction. Existence of such a field [persists in C](functional-choice-r-and-axiom-of-infinity-t-imply-necessary-axiom-of-infinity-t.html). Finiteness at t remains possible from R by c. At such a finite point the full field is a witness. Return to a, where the original negative verdict must hold, a contradiction. Thus every numerical list below c has finite range, by taking successive least indices of new entries.

For any current unary test H on D at S the scalar
\[
 u_H=\exists x\,[x\land D(x)\land\Diamond(a\land H(x))]
\]
lies below c and marks exactly H. At a visit where a given current D-member d holds, d is the only true D-member by uniqueness of a true atom. The test on d reads its original answer since a decides H(d) and remains possible. This also works uniformly in a numerical index. Thus any numerical family of subsets of D at S has only finitely many different extensions.

### Transporting the finite-range conclusion back to R

At S consider any relation Q(n,x) on numbers and scalars. For each current x in D the equivalence
\[
 E_x(n,m)\quad\text{iff}\quad(c\land Q(n,x))=(c\land Q(m,x))
\]
has finite index by the interval result. Only finitely many such equivalences occur by value. Indeed the subsets of D given by the columns \(x\mapsto E_x(n,m)\) form a numerical family by pairing and so have finite range by the preceding paragraph. The membership patterns in these finitely many columns determine the equivalences. This applies the finite-pattern argument to equality of masked propositions.

The intersection therefore has finite index. Take distinct numbers n,m equivalent for every such x. For x outside D nonmembership persists. Thus for every current x,
\[
 \Box(c\to (D(x)\to(Q(n,x)\leftrightarrow Q(m,x)))).
\]
The restricted Barcan step makes this hold for all x at every later c-point. The two numbers persist as distinct numbers. If a numerical enumeration of pairwise different subsets existed at R, use its graph as Q and carry the whole assertion of injectivity conjoined with c from R as a possibility to S. This is impossible by what we just proved. Infinite range would suffice by the least-new-index argument. This proves 1.
