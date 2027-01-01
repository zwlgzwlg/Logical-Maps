# A mixed return with countable joins

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

**Counterexample in ZFC.** Local ND, Atomicity and Countable Boolean Completeness at every relational type hold. CH changes on real structures at the same type $et$.

The local universes are those of [finite exits, Model II](finite-exits-with-arithmetic-disagreement.html). Replace the exits by an ultrapower return, using the [mixed quantifier calculation](recurrent-worlds-with-disagreeing-arithmetic.html). Two features here are essential. We allow **all** mixed rows as forecasts, and require closure under ground countable sequences in the direction specified below.

## Background

In a universe with failure of CH take $B=V_{\omega+\omega}$, then pass to an extension by countable partial functions from $\omega_1$ to the old reals, ordered by extension. Write $A$ for the final universe. It satisfies CH, has the same reals as $B$, and every countable sequence in $A$ of elements of a fixed set in $B$ is in $B$. Indeed countable closure lets one decide all entries by a descending sequence and a lower bound. The resulting old sequence still has bounded rank below $\omega+\omega$. To obtain the first universe one can add $\aleph_2$ Cohen reals.

Work in $A$ and let $D=V_{\omega\cdot 3}^A$. Take $e:D\to T$ the ordinary diagonal map to the ultrapower by a nonprincipal ultrafilter on $\omega$. Use $j(n)=e(n)$. Thus $T$ is countably saturated in $A$. For example, for a finitely satisfiable sequence of conditions on one object, at index $i$ realize the longest initial segment of length at most $i$ realizable there, using arbitrary defaults. Every fixed length succeeds almost everywhere. We use this just for variables in fixed internal sets. The positive domains and all required graphs at a fixed type are in $D$. For the rank check, representatives of $T$ elements in $e(X)$ can be taken as sequences in $X$, modulo equality almost everywhere. To keep even the codes of the ultrapower elements bounded, use for each class its set of representatives of least rank. That rank is at most the rank of a sequence in $X$. Each use of such a sort, finite product, relation or graph adds only finitely many ranks over its input sets and the ultrafilter. The $B$ sorts used below have bounded ranks below $\omega+\omega$. In particular no graph on the whole of $D$ is required as an element of $D$.

This forcing presentation suffices for an ordinary ZFC countermodel. One can argue by absoluteness of the absence of finite proofs after forcing, using the recursive first-order Henkin presentation of C and the indicated schemata, with CH at $et$ the fixed disagreement. Alternatively use the finite reflection and collapse argument of the cited local-universes construction, for the single assertion of existence of the two transitive ranks with the sequence property, CH verdicts and Zermelo Separation. With a collapsed final rank take the ultrapower using only its sequences and ultrafilter, and the saturation argument only for types coded there. All sets and choices in the construction are then internal to that final ground, including the sequences in the join argument.

## Mixed predicates

Mixed formulas use set-language tests over $B$ and over $T$, with parameters, quantifying over specified sets of the respective sorts. Only numbers cross, from $B$ via $j$. On local variables $a$ and return variables $t$, every such test has the form
$$
          Y(a,\{n:V(t,j(n))\}),
$$
for $Y$ a set in $B$ and $V$ an internal table in $T$. All free variables here are in fixed sets. In particular the real supplied to $Y$ is in $B$ since the two universes have the same reals.

To recall the elimination, after handling inner quantifiers replace the finitely many return tests involving a quantified return variable by proposed answer tables on all numerical inputs, packed into one real. Quantify that real in $B$. Realizability is precisely realizability of every finite block, by countable saturation. A block can be coded in $B$ by numbers and tested in $T$ on their $j$-images by bounded numerical quantifiers. This eliminates that return variable and leaves only numerical crossings. Local quantifiers can remain in place. At the end pack the finitely many remaining return tests on the free variables and all numerical inputs into $V$ using numerical tags, and use Separation in $B$ for $Y$. This proof uses no assumption that an arbitrary set of reals of $A$ belongs to $B$.

## Domains and terms

Use positive and negative sorts as in the [two-equation calculus](homogeneous-arithmetic-returns.html). Individuals are $\omega$ at both, with entrance $h$ the identity and projection $z=j$. A negative individual contributes its number and the $j$-image to mixed tests. At a relational type, with lower tuple domains already defined, a **mixed row** is any subset of the negative argument tuples whose pullback to their valid representatives is mixed definable. Thus its codes are pairs $(Y,V)$ as above, required to respect equality on the lower arguments.

* A positive object is $(X,L)$ with $X$ any $A$-subset of the positive argument product and $L$ any mixed row on negative arguments.
* A negative object is $(L,r)$ for any mixed row and any element $r$ of the $T$-image of the positive domain at this type. It has representatives $(Y,V,r)$, contributing $Y$ to the local sort and $(V,r)$ to the return sort.
* The first entry is the current extension. Put $h(x)=(L,e(x))$ for $x=(X,L)$ and $z(L,r)=r$. Hence $zh=e$. Include empty argument tuples.

These are set constructions in $A$. Use **actual subsets** for $L$, so positive objects and their images are unambiguous. Mixed code validity and identity of negative representatives are mixed formulas by induction. Compare the two evaluations on all valid lower tuples, imposing congruence by testing on pairs of equal lower tuples, and compare tags in $T$. Quantification can use all raw codes with this guard. In particular every negative singleton is a mixed row by the identity test with its parameters.

For the term verification represent operations by a positive map $f$ with graph in $D$ and a negative map $g$ whose graph on representatives is mixed definable, satisfying
$$
               hf=g h,\qquad zg=e(f)z .
$$
Projections satisfy these equations and composition preserves them. For a relation-valued operation prescribe its two current readings $P(p,x)$ and $Q(y,u)$ on parameters and remaining arguments, respectively set-definable in $A$ and mixed definable, both respecting equality. Set
$$
 f(p)=(P(p,-),Q(hp,-)),\qquad
 g(y)=(Q(y,-),e(f)(zy)).
$$
At each fixed parameter the negative row has a code by elimination. The graph for $g$ is mixed definable by requiring equality of the candidate current row with the prescription on every argument and equality of the tag with the displayed value. Thus **no mixed choice of codes** is being assumed. The positive graph is formed by Separation using the same evaluation on representatives in $A$ and has the bounded rank noted above. The equations follow directly.

Use this prescription for sections, abstracts on arbitrary fresh arguments, and proposition-forming operations, including ordinary quantifier clauses on the whole admitted sorts. Use zero and top for constants. Equality is literal in the displayed domains, detected by current singleton tests. The operations are determined by their two current readings, since these determine $f$ by the entrance equation and hence the negative tags by the projection equation. As in the cited calculus this gives substitution, both conversions and Logical Equivalence, hence C. In particular for a proposition-valued term the positive box tests positive truth and negative truth on entered parameters. The negative box tests negative truth and membership of the projected tuple in the transferred positive boxed truth set. No fold of $T$ is used.

## Three positive principles

At positive, ND follows by injectivity of $h$ and the positive box test. The order is inclusion in both rows, by that test applied to the universal implication. Any occupied tuple in either row yields an atom by retaining just its singleton with the other row empty.

All Frege numbers at positive are standard iterates, allowing repetitions at finite types. Their orbit under the set-coded successor is an available current inductive set. So at every counting type a countable field is at most countable in $A$. Its current union is available. Its forecast union is mixed as well. For a nonempty field list its members with repetitions as needed, choosing codes $(Y_k,V_k)$ in $A$. All $Y_k$ belong to one fixed local set, so their sequence belongs to $B$. There is a single table in $T$ with slices $V_k$ at $j(k)$ by saturation, since each finite prescription can be realized. Now use a local existential over $k$ and the corresponding two tables to evaluate the union. This is mixed and congruent, and together with the current union gives the least upper bound. Bottom handles the empty family.

## The change of analysis

At $et$ use all subsets of the individuals with bottom other component as real codes, and singleton subsets with top other component as number codes. At positive these labels have full $A$ relations. At negative every subset of individuals in $B$ occurs with the indicated fixed tag, and the numerical and real fields are mixed definable. In fact, with a local subset variable one can test equality to the current extension on every individual and test the fixed tag separately. Thus every $B$ relation on tuples of labels occurs by mixed definition and an arbitrary fixed tag for the relation.

Conversely on these negative labels choose canonical representatives by taking the local subset as the row ignoring the real input, an empty $V$ and the indicated fixed tag. Separately for each choice of sorts the return components are constant. So evaluating any mixed row on these representatives yields a $B$ relation, since its one trace real is in $B$. This gives exactly the quantifier ranges of the respective analyses, including all numerical subsets for fullness and induction. With ordinary zero, successor and membership both are real structures. CH holds at positive and fails at negative, which refutes Necessity of Second-Order Analysis by the positive box test.

## Why the necessary countable hypothesis cannot be used

At negative, the numbers counting at $e$ fail weak inextensibility. Write $c$ for the positive map sending an ordinary natural to its Frege numeral. The negative numeral for $n$ has current row testing whether an individual predicate has exactly $n$ members, by induction using deletion, and tag $e(c)(j(n))$ by the projection equation. The property of being one of these numerals is mixed. Quantify a local number $n$, compare the tag as stated, and compare the current row on every argument with size $n$, testing size in $B$ on the local subset of individuals given by that argument. This is an inductive test. Thus the two base number fields comprise exactly the respective ordinary numeral iterates.

Choose a nonstandard $b$ of the ultrapower naturals. Take a negative tester full currently, whose tag has full forecast and current extension omitting just $e(c)(b)$. Such a tag exists by transfer of the positive construction of current complements of singletons with full forecast. Every present negative numeral necessarily passes by the negative box calculation. But necessary inclusion fails, since the transferred positive number field contains $e(c)(b)$. The Peano conditions hold at both base kinds, so this also refutes Arithmetic Necessitism at positive. This is where [the proof using necessary countable joins](second-order-by-comparing-atoms.html) stops applying.
