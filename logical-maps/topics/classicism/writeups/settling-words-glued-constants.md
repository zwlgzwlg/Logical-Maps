# Settling words with glued constants

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.

Work in ZFC with any set-sized signature $\Sigma$. There is one object with one individual. Its arrows are finite words with one letter for each sentence of $\mathcal L(\Sigma)$. Write $wu$ for $w$ followed by $u$, and use the empty word for evaluation.

## Settlement and the first letter

Here is the common argument for the word constructions. We use
chronological products. In accounts with arrows written in composition
order the first letter is on the right.

At a single site with one individual let $M$ be the monoid of histories.
A table $F$ assigns to each history an extension on the product of the
already constructed argument domains. At type $t$ these are bits.
Evaluation reads the identity, and $F_w(u)=F(wu)$.

* For ordinary words require that on each infinite sequence of letters
  some prefix has constant extension on all its continuations. The same
  condition works with moves between the letters. In that case increase
  the prefix by arbitrary successive segments containing at least one
  letter apiece. There need be no bound common to the branches.
* For the [two coefficients](settling-doublet.html), require this
  constancy separately at each of the two coefficient values along
  the word branch. After the stopping prefix, histories on that cone
  with the same coefficient have identical residuals. Indeed appending
  any continuation gives the same resulting coefficient on both sides.

Prepending a history preserves the condition. The finitely many
parameters of a term settle together by taking the latest of their
stopping stages on the given branch. Their **whole residuals** agree
at the histories being compared. Thus an abstraction, evaluated at the
transported parameters, has equal extensions there on *all* local
arguments, even fresh ones. The same reasoning applies to any additional
equalities of residuals, such as finite support in the
[partial isomorphism case](settling-words-over-partial-isomorphisms.html)
or convergence at a [composite](settling-words-with-a-composite-limit.html).
Application takes the corresponding slice at a transported argument.
Composition gives transport, substitution and the lambda conversions.
Quantifiers range over the full local domains and necessity tests every
continuation. Constant tables of arbitrary extensions are admitted,
so singleton tests distinguish different tables. Equivalence provable
in H gives identical extensions at every history and argument, hence
identical abstracts. This verifies C.

In particular a constant table of an external well-order witnesses
Modal Well-Ordering at each type. Every proposition has a constant
residual. Follow a branch until settlement, then in the two-coefficient
case take the absorbing coefficient. A necessarily possible proposition
must be true at that residual. This gives necessary McKinsey, since
the pure closed assertion is evaluated at the same site throughout.

### Logical Necessity

After constructing the pure domains, reserve a separate letter $A$
for each realizable sentence of the given signature. Choose one realizing
assignment $J_A$ per such sentence, extended by defaults to all names.
For each relational name $c$ put
$$F_c(Au)=J_A(c)(u)$$
on the first-letter sector of $A$. Use empty rows outside the chosen
sectors. The individual is unique. For words with intervening moves,
use the same prescription on $fAu$ for every initial move $f$. For
a separate coefficient retain the entire coefficient in $u$. Thus
after the letter alone the residual is exactly the chosen table.
Each branch selects a single sector or none, and admission within
a sector follows from admission of the chosen table. In the composite
example reserve letters distinct from those in the convergence equation,
so replacements preserve each sector. The finite-support test for
moves is vacuous before the first letter because the initial move is ignored.

For any pure matrix $P$ with displayed variables and distinct matching constants $\bar c$, if $\exists\bar x\,P$ holds, the sentence $P[\bar c]$ is realizable, so is true after its assigned letter. Conversely any occurrence of this sentence at a word supplies the transported values of the constants as actual witnesses at the sole object. For the empty tuple the same proof uses the unchanged pure sentence. This proves the possibility form of Logical Necessity and hence the stated necessity form by negation.

## Grz

For ordinary words, including words with convergence at a composite, let $p$ be true now. If no descendant where $p$ holds had $\Box(\neg p\to\Box\neg p)$, then from each true node one could pass to a false node and then to a true one. Each passage increases the word length strictly. Repetition in ZFC gives an infinite branch on which $p$ never settles. Thus some true node witnesses Grz. This works for all current propositions, and the closed pure Grz sentence has the same evaluation after every word since there is just one object. It is therefore necessary.

## Actuality

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.

Let $a(w)=1$ exactly when $w$ is the empty word $\varepsilon$. This bit table settles on every branch since it is constantly false on the entire cone after the first letter. Hence $a$ is available to the existential quantifier at type $t$, and $a(\varepsilon)=1$.

Take any current proposition $q$ with $q(\varepsilon)=1$. At every word $w$, if $a(w)=1$ then $w=\varepsilon$ and so $q(w)=1$. This is precisely $\Box(a\to q)$ at the empty word. Thus the same $a$ entails every current truth, proving [[actuality]] for every permitted signature with the given interpretation of the names.

## Further verdicts

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.

Let $W$ be the word monoid and $D$ the proposition domain. Choose two distinct letters $A,B$ in the given alphabet. There are infinitely many syntactically distinct closed sentences. Write $s_w(x)=x_w$ for transport, applied componentwise to tuples, and $\delta_w$ for the bit true only at $w$. Every table empty outside finitely many words settles. Closed pure terms are fixed under transport.

### Single entries and transport

At any relational type, $F\le G$ means $F(w)\subseteq G(w)$ at every word, since the necessary comparison tests every tuple at each word. A table with just one occupied entry $(w,\bar x)$ is admitted. Every nonbottom table contains such an atom, and these are all the atoms. Each residual of a singleton is bottom or another singleton, so every atom is strong. This proves [[strong-atomicity-r]]. At $t$ the unique true atom is $\delta_\varepsilon$. The bit true exactly on $\{A,B\}$ is a self-atom since both its true residuals are $\delta_\varepsilon$, yet it splits into two atoms. This refutes [[self-atoms-are-atoms-t]]. The bit for the cone $AW$ is settled true at $A$ and settled false at $B$, refuting [[modal-dot-two]].

Every $s_w$ is onto at every type. To lift a table $x$, copy it on the cone $wW$ and leave the other rows empty. A branch either enters that cone or diverges permanently from $w$. The individual is fixed. Thus in the Barcan and Tractarianism tests every target argument lifts to a source argument, proving both principles. This also gives [[functionality-r]]. If $Xz=Yz$ for all current inputs, inspect the row at $w$ of these applications with $z$ a lift of any desired input there. This identifies the operator rows at all tuples.

### Orders, counting and joins

For [[modal-well-ordering-r]] use a constant table giving a reflexive well-order of each domain. Keeping the least output in each nonempty fibre at each word preserves settling, since this is a fixed operation on the row. For a necessarily serial relation the resulting subrelation is necessarily functional. This proves [[modalized-relational-choice-r]].

At every type the Frege numbers are precisely the finite iterates of successor on zero. Their collection has a current predicate and is inductive, and the iterates belong to every inductive predicate. Each numeral is a closed pure term, fixed by shifts. The number predicate is constant with exactly these fixed members, hence rigid by the image criterion below. This proves [[arithmetic-necessitism]] without needing its antecedent.

Zero tests emptiness and successor removes one member, so the iterates count finite current extensions by induction. The distinct $\delta_{A^n}$ give the Axiom of Infinity at $t$, where every finite size occurs and the numerals $d_n$ are distinct. At $e$ the singleton refutes [[infinity-e]] and the second successor of zero can never be instantiated, refuting [[potential-infinity-e]].

[[functional-choice-r]] fails at input type $\nu_t=(tt)t$, output $t$. Take the constant graph prescribing $\delta_{A^n}$ at $d_n$ and bottom elsewhere. A selecting operation $X$ settles along $A^\omega$ at some $A^k$. Its rows there and at $A^{k+1}$ coincide. Since $d_k$ is fixed, $Xd_k$ has the same bit at these words, contrary to $Xd_k=\delta_{A^k}$.

The family $\{\delta_{A^{2n}}:n\in\mathbb N\}$ has a current predicate and a constant graph pairing its entries with $d_n$, so is countable relative to $t$. Its least upper bound would be true exactly at the even powers. Indeed each other word is excluded by the complement of its singleton, itself an upper bound. The required bit never settles on $A^\omega$. Thus [[countable-boolean-completeness-t]] fails.

### Analysis

The propositions contain a copy of $\mathcal P(\mathbb N)$. Fix a sequence of syntactically distinct sentence letters, for example by iterating negation. For $C\subseteq\mathbb N$ use the bit supported on the one-letter words indexed by $C$. It is false from length two onwards. Using one coordinate to distinguish number codes from subset codes gives room for both. Full current extensions supply successor and membership, so a real number structure exists at $t$.

No three propositions are pairwise necessarily distinct. On $A^\omega$ take a common settling prefix for the three. Their whole residuals are then among the two constant bits. Two coincide, contradicting necessary distinctness. Every real number structure has at least three numbers, so [[analytic-necessitism]] and [[second-order-analytic-necessitism]] fail at $t$. Truths of analysis are fixed by full current categoricity and constancy of closed pure sentences.

### The image criterion and lifting

For any admitted relation $F$, weak inextensibility is exactly
$$
F(w)\subseteq s_w[F(\varepsilon)]\qquad\text{for every }w.
$$
If this fails at $(w,\bar x)$, use the complement of that one entry as tester. It necessarily accepts each current member but does not include $F$. Conversely every tester necessarily accepting the current members includes their images. Weak persistence is the reverse inclusion. Thus weak rigidity is equality everywhere. The equality passes to every residual by composition, so weak rigidity and rigidity coincide. In particular the universal unary property of propositions is rigid by surjectivity, and infinite. This refutes [[finite-weak-inextensibility-r]] at the tuple consisting of one argument of type $t$.

Let $X$ be rigid and fix $w$. For each tuple in $X(\varepsilon)$ take its lift through $w$ from the cone construction above, using empty rows outside and fixing the individual. Let $C$ be the set of lifts. Put $Y(v)=s_v[C]$. On $wu$ this gives $X(u)$ by rigidity. On a branch diverging from $w$, from the first divergence onwards all lifted tuples have collapsed to the same fixed tuple of empty tables and the individual. If $C$ is empty its image stays empty. Hence $Y$ settles and is rigid, with $Y_w=X$. Every shift therefore maps the collection of rigid relations onto itself. Its constant predicate is rigid by the criterion, proving [[rigid-rigidity-r]] and [[weakly-rigid-weak-rigidity-r]] at every tuple.

### A lift need not stay below a given rigid relation

Write $0$ for the constantly false proposition. Define a map on $D\setminus\{0\}$ by $f(\delta_{A^n})=\delta_{A^{2n}}$ for $n\ge0$ and $f(x)=0$ otherwise. Its image is
$$
E=\{0\}\cup\{\delta_{A^{2n}}:n\ge0\}.
$$
No rigid unary relation on propositions has current extension $E$. Its row at $A^m$ would have to be $s_{A^m}[E]$, containing $\delta_\varepsilon$ exactly for even $m$. Taking the constant table of extension $E$ thus refutes both Weak Rigid Comprehension and Rigid Comprehension.

Define a unary relation $F$ on propositions, full at each nonempty word, with
$$
F(\varepsilon)=\{z\in D:z_A=0\ \text{or}\ (z_A\ne0\ \land\ z_B=f(z_A))\}.
$$
Its extension projects onto all of $D$ under each first letter. Any prescribed $z_A$ can be accompanied by the required $z_B$, and any prescribed $z_B$ is possible with $z_A=0$. Other letters are free. These joint prescriptions are admitted by splicing whole settling tables on disjoint first-letter cones. Further shifts are onto. Thus $F$ is rigid.

At $A$ the residual $F_A$ is top. The relation $X$ with current extension $D\setminus\{0\}$ and full rows thereafter is rigid, since any prescribed first-letter residual can be given a true root. Hence $X$ belongs at $A$ to the property of rigid subrelations of $F$. If that property were weakly inextensible, the criterion would give a rigid $Y\le F$ with $Y_A=X$. Then $s_A[Y(\varepsilon)]=D\setminus\{0\}$. The constraint defining $F$ forces $s_B[Y(\varepsilon)]=E$, so the rigid residual $Y_B$ would realize $E$. This is impossible. Thus both [[rigid-power-r]] and [[weakly-rigid-power-r]] fail already for $F$ of type $tt$.

### Mathematical Possibilism

Adapt the [[forcing-possibilism-countably-many-arrows|singleton ordinal argument]] to these settling domains. At $\rho=(eet)(et)t$ take the finite collection of constant tables applying a fixed Boolean function to the two current bits of the order and its field on the sole individual. Zero tests well-ordering, and taking a predecessor segment uses only these two bits, so zero belongs to the collection and successor preserves it. A rigid family of its members has the same members after every word by the image criterion and constancy. Its limit tests well-ordering and the conjunction of its members' tests, again one fixed Boolean function. The finite collection is an admitted current induction predicate. Thus the inexact ordinal benchmark $H$ is finite.

Every infinite carrier contains a countably infinite subset larger than $H$. Its strictly smaller subsets are finite, and their powers can be coded by finite subsets of the countable field. The coding relation tests the current extension and assigns the same code to every spelling of it. All these current subsets and graphs are admitted. Thus the countable field is power-closed and every small complete Boolean algebra in the sense of [[forcing-possibilism]] is finite. With $k$ atoms it is isomorphic to the interval below the bit supported on $k$ distinct words. Every subset of that finite support is settling, and the isomorphism has an admitted current graph. This includes the singleton algebra if allowed, by $k=0$.
