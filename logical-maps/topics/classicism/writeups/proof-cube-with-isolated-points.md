# A finite-algebra argument for Mathematical Possibilism with Barcan

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 1 January 2027.

**Theorem.** Mathematical Possibilism holds at a point of a constant-domain S5 model of C with infinitely many individuals, necessarily ND, necessarily Barcan at every type and necessarily Intensional Choice. In fact every complete Boolean algebra there is represented, with no size proviso.

Use the [symmetric Cohen hierarchy](symmetric-cohen-hierarchies-with-an-arithmetic-exit.html), just the first level. Adjoin countably many isolated scalar atoms in the very same domain. Thus truth values are
\[
  B=\mathrm{RO}(2^J)\times\mathcal P(\omega)
\]
for uncountable J. Use the flips and conditional flips of the cube calculation, acting trivially on the second factor. Individuals are the ordinary natural numbers with trivial action. Relational domains consist of all countably supported B-valued functions on the entire literal tuple domain, including the empty tuple for propositions. The action is simultaneous on arguments and values. Every degree has countable support, since a maximal antichain of cylinders inside a regular open is countable and has that regular open as join. B is ccc by the same finite-set delta-system argument and countability of the added atoms.

Evaluate on these fixed domains, with Boolean operations, joins for quantifiers, and necessity the crisp test for top. All substitutions and abstracts are equivariant by induction, hence supported over their parameters. Whole identity is crisp. It agrees with necessary pointwise equivalence, and current singleton predicates exist at every type. This is the ordinary C verification of the cited hierarchy. For two-valued semantics take a countable elementary restriction of the evaluation structure and all ultrafilters meeting its existential witness requirements, as in that proof. These points separate the degrees and see one another with unchanged objects. Use a designated point containing the first-factor unit. Finite signatures suffice by compactness, or give all names fixed defaults.

ND and Barcan hold necessarily by these constant domains. Both base types are infinite, with standard finite counts since ordinary numeral iterates form a supported inductive field. For Intensional Choice, under a necessarily occupied field choose a maximal disjoint family of positive pieces each lying under the value at some tuple. This is countable and covers top. Retain at each selected tuple the join of the pieces assigned to it. Supports of the tuples and pieces together are countable. This gives a necessarily singleton subfield.

## Completeness at the designated point

Use the current partial order, joins and meets of the map. In particular the code of a supremum is unique **as an element** by antisymmetry.

Suppose a nonzero first-factor degree u makes some fixed carrier and order a complete Boolean algebra of infinite size. We can equivalently take u disjoint from the join of the degrees on which a finite list enumerates the carrier. The latter formulation avoids any assumption about an internal enumeration. Below u obtain countably many pairwise disjoint nonzero algebra elements, using Boolean distributions over the literal labels. More explicitly, start with the full interval. An infinite interval below b can be split into two nonzero disjoint parts, at least one of which still has an infinite interval. Otherwise the two finite lists would give a finite list below b by the product decomposition. Retain one infinite side and record the other as the next output. Each choice can be made on a countable maximal antichain under the current condition. Repeating this refinement at each finite step gives a distribution Lₙ(x) of degree u in total for the nth output, carried by only countably many labels. For m different from n, on Lₙ(x) ∧ Lₘ(y) the two labels denote disjoint nonzero algebra elements. No infinite intersection of conditions is made.

Take a countable support for the presentation, u, and all labels and pieces used. Choose distinct bits dₙ outside it. The property
\[
   X(x)=\bigvee_n\bigl(L_n(x)\wedge d_n\bigr)
\]
with zero isolated component is admitted. Below u it codes a subfamily of the carrier. Any supremum of X has the nth output below it exactly on bit dₙ. When the bit is off, the complement of that output is an upper bound by pairwise disjointness.

By completeness one literal label y is a supremum on some nonempty cylinder p below u. Pick an output bit dₘ unmentioned by p. Flip it conditional on a new bit d outside p, the chosen support and all output bits. The symmetry g fixes p and the entire presentation. Hence gy is the supremum of gX on p. On the half with d false the two subfamilies agree, so the labels are equal there. Crisp equality gives gy = y outright. On the other half the two suprema must disagree about bounding the mth output, impossible.

Thus the degree of completeness on the first factor is covered by the degrees of finite enumerations. On each such piece refine to decide a finite list of distinct elements and its order. A finite Boolean algebra with k atoms is the interval under the union of k isolated atoms of B. The corresponding finite graph on literal elements is admitted, using the empty union for the trivial algebra. Taking the join over witnesses gives Mathematical Possibilism on the entire first factor, simultaneously at every required carrier type. The argument does not assert that Mathematical Possibilism holds at the isolated points.

## Split entrances on the ordinary Cantor cube

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 1 January 2027.

Use the conditional flip of [Symmetric Cohen hierarchies](symmetric-cohen-hierarchies-with-an-arithmetic-exit.html) with the words of [split entrances](proof-split-entrances-cohen.html). This replaces the entire labelled partition argument, including the [two twin refinements](proof-independent-labelled-arithmetic.html). Everything is built in ordinary sets. Cofinite agreement suffices.

### The common Boolean calculation

Take the regular open algebra of $2^J$, $J$ uncountable, with basic cylinders fixing finitely many bits. Write $d_i$ for bit $i$. Use the group generated by single flips and flips of one bit conditional on another being one. A countable set supports an object if every group element fixing the specified bits as Boolean values fixes the object. Translates of supported objects are supported since each translated bit depends on finitely many coordinates. Every invariant Boolean value is zero or one, as the translates of any cylinder cover the cube. A bit outside a support splits every nonzero Boolean value with that support by the single flip.

At each relational type allow Boolean rows on the already formed argument tuples, with a single countable support for the record. Act by $(gF)(gz)=g(F(z))$ in each row. Individuals, site indices and arrows are fixed. Read quantifiers by joins and meets over the entire local sort. All supported current predicates are available, in particular singleton tests. Hence identity of whole objects is crisp.

**No real structure at any type.** Suppose the five parameters satisfy the laws on some positive degree. Let $T_n(z)$ be the Boolean value that $z$ is reached in $n$ successor steps from the proposed zero. The tables have the same support as the parameters. On this degree they are supported on numbers, cover degree one relatively for each $n$ on taking the join over $z$, and are disjoint at each $z$ for distinct $n$, by finite induction alone.

Choose distinct fresh coordinates $i_n$ off this support. The property
$$
Y(z)=\bigvee_n\big(T_n(z)\wedge d_{i_n}\big)
$$
is admitted. By fullness some one real label $x$ represents it on a nonempty cylinder $q$ below the given degree. Indeed some witness value meets the degree. Choose $i_m$ unmentioned by $q$ and an additional fresh bit $j$ outside the support, the cylinder and the list. Flip $i_m$ only if $j$ is one. This symmetry $g$ fixes $q$ and the presentation, hence $gx$ represents $gY$ on $q$.

On the half with $j=0$ the properties agree, so membership restriction and extensionality give **literal** $gx=x$ by crisp identity. On the half with $j=1$ they disagree at the $m$th successor, as the pieces $T_m(z)$ cover this half and all other iterates are disjoint there. The same label cannot represent both. This proof needs neither an exhaustion argument for the numbers nor a choice of labels for their iterates.

### The rows

Use individuals $\omega$, zero and relational top for names, and no exit at first. In chronological order impose
$$
aj=1,\qquad ah_i=a,\qquad h_i j=j,\qquad h_i h_n=h_n.
$$
The rows are $j^m a^k$ and $j^m h_i a^k$. Indeed, appending $a$ increments $k$, and appending $j$ cancels one $a$ or, if $k=0$, removes any index and increments $m$. Appending $h_i$ does nothing if $k>0$ and otherwise sets the index to $i$. These transitions obey the equations and distinguish all the displayed forms starting at the identity.

Take arbitrary supported tables modulo equality of whole rows on every unindexed word and, for each $m$, at all but finitely many $i$ simultaneously for all $k$. Shift representatives by prefixing a word. Equivalent representatives give equal shifted classes on that same set of good rows. Indeed a suffix either keeps the present index, removes it, or installs its own index at a level determined by the prefix and the number of leading $j$'s in the suffix. In the last case only finitely many suffix indices must be discarded at each suffix level.

Read at the identity. Application takes sections at the shifted arguments. An abstract takes in each row the current Boolean value of its body on shifted parameters and **all** local bound tuples. Use remaining places for relational codomains. The parameter supports suffice by equivariance, also at joins. The preceding comparison for finitely many parameters ensures identical output rows before any bound tuples are chosen. Concatenation commutes with the computation on representatives, giving substitution and both conversions. Boolean soundness gives the H laws. Bodies equivalent in H agree under every assignment, including at the shifted parameters, so their abstracts agree as records. This proves C. Box tests identity to top, requiring Boolean one on the specified rows. Each closed signature sentence has an invariant value, the same in every row, giving No Contingency and hence Converse Witnessed Possibility. The no-real calculation gives both Analytic Necessitisms vacuously.

For clarity, a two-valued reading follows by the ordinary first-order completeness theorem on the many-sorted term presentation. Include the term operations on environments, their universal substitution and conversion identities, the current truth predicate with its logical and quantifier clauses, and the C schema with its H theoremhood side condition. These and the claimed signed sentences all have Boolean value one. Any finite derivation of contradiction in that first-order theory would preserve value one by the Boolean truth clauses, which is impossible. This step is after the calculations on whole records. It makes no assumption that an arbitrary ultrafilter preserves joins.

### Checks on the signs

**Counting.** The crisp field of the ordinary Frege iterates is supported and inductive. Conversely every inductive predicate contains each iterate to its induction degree. The finite deletion recursion counts exactly the indicated finite sizes, on each Boolean part. In particular finitely many potentially occupied tuples give a finite field by deciding the finitely many entries, while an infinite crisp field is infinite. This gives necessary Infinity at $e$.

**Finite Inextensibility.** If $F$ is inextensible even on a nonzero part, this boxed test holds outright. Its shift $G$ at $a$ is weakly inextensible to degree one. Every tuple $x$ with positive current $F$ entry is $jy$ for some $y$ with positive current $G$ entry, writing $jy$ for the shift of $y$ at $j$. Otherwise a tester omitting just $x$ on row $j$, full elsewhere, necessarily accepts each potential member of $G$ but misses its row there since $aj=1$.

If infinitely many such $x$ exist, choose distinct $x_n$. On row $h_n$ omit the whole $j$-fibre of $x_n$, full elsewhere. The tester has countable support. Each tuple $y$ necessarily passes since $h_n j=j$ leaves at most one exceptional index for it. Yet the $G$ row at every $h_n$ is its current row by $ah_n=a$. The omission therefore removes a positive entry in every one of those rows, contradicting weak inextensibility. Thus Finite Inextensibility holds, and holds necessarily by closed sentence settlement.

**Failure of Finite Weak Rigidity.** Take the scalar $p_i$ confined to $a^i$ with value one there. Give a field the crisp images of this list at each word using these representatives. This gives weak persistence. Once an index or leading $j$ occurs in a normal form, no continuation reaches a pure power of $a$, so all images there equal bottom. A tester necessarily accepting each $p_i$ covers every unindexed row, and the cofinite comparisons for $p_0$ alone suffice on all indexed rows. This proves weak inextensibility of the infinite field. The same field also refutes Finite Weak Inextensibility.

**No atoms, at every relational type.** For a representative $F$ each occupation value $o_w=\bigvee_z F(w,z)$ has the same support as $F$, since the action permutes all tuples and fixes each word. A single fresh bit splits every positive $o_w$. Meeting the whole table with either sign of the bit therefore preserves exactly the occupied rows. Neither part of a nonzero object vanishes in the quotient. This gives necessary Atomlessness and all atom-to-self-atom implications vacuously. It works for arbitrarily many rows with this action.

**Necessary .3.** Order the levels as unindexed $m$, indexed $m$, unindexed $m+1$, and so on. A failure of $\Box(\Box p\to q)$ requires a level with $p$ settled and $q$ of value below one at some row, and at an indexed level this must occur for infinitely many indices, each at some $k$. If both directions fail, take the earlier of two such levels. From a witnessing row cancel its trailing $a$'s by $j$'s. Further $j$'s reach any higher $m$. For an unindexed target one can now reach its row by $a$'s. For an indexed target, even at the same indexed level, one can set the desired index by $h_i$ and append any number of $a$'s. Settlement at the first row guarantees value one for the first proposition on the target rows, except at most finitely many indices uniformly in the suffix length. This contradicts a witness in the other direction. The argument gives .3 and hence its necessity.
