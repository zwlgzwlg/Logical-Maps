# Barcan and Mathematical Possibilism on the same individuals

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 1 January 2027.

**Theorem.** Over C, Mathematical Possibilism is consistent with all of the following holding necessarily together.

* Barcan at every type.
* The Axiom of Infinity and Potential Infinity at the individual type.
* Rigid Comprehension and Boolean Completeness at all relational types.

Only Mathematical Possibilism is asserted locally. In fact the individual domain and the interpretation of every individual are unchanged on the move. All four questions are consistency questions.

The difficulty is that in the usual lottery an algebra can collapse large ordinals onto the population. The [previous short-order model](proof-short-orders-lottery.html) used individuals at the destination which were unavailable at the source. Instead use the branches of a very tall binary tree at **both** points. Selecting a single new branch by Boolean conditions would already give too many distinct elements of one small algebra, all fixed on the same finite parameters. This gives a direct construction with just one terminal Boolean row.

## The obstruction to a choice of branch

Let μ be the supremum of the finite beth numbers. Let D consist of all binary strings of length μ. Take the group G of automorphisms of the binary tree preserving levels, acting on D. A support is a finite set of branches, fixed individually. In particular, for any finite F and x outside F, the orbit of x over F contains every y agreeing with x up to any sufficiently high level. Indeed, pass all the first differences from branches of F and apply a tree automorphism inside the resulting cone. We can pin one branch throughout for signature constants.

Consider a nontrivial Boolean algebra L with supported carrier and order, all its elements finitely supported. Suppose

1. every supported subset of L has a join, and
2. for every finite F the elements of L fixed individually over F are fewer than μ.

Suppose over some finite F supporting the presentation there is an equivariant assignment of pairwise disjoint elements b(x) of L to the branches x. Then **b(x) is zero outside F**. Otherwise, for one such x take the joins
\[
  u_\alpha=\bigvee\{b(y): y\upharpoonright\alpha=x\upharpoonright\alpha\}
\]
for α from the level just chosen up to μ, excluding μ. All exist, with the same support F together with x. At each α the branch obtained by changing just that bit of x has a nonzero value, by the orbit observation. It lies under the α join and is disjoint from the next one. Thus we have μ strictly decreasing values, contradicting 2. This uses only supported joins and the ordinary upper bound given by a complement.

## One algebra containing all the needed intervals

Here is the size bookkeeping, prior to constructing the type domains. Put τ equal to the cardinality of D. For the host take τ copies of the disjoint union over finite n of the finitely supported subsets of D to the power n (sets of n-tuples). G acts only on the tuples. Any supported field X of finitely supported objects of size at most τ admits an injection into the host equivariant over a finite support F for X. Label the orbits over F by distinct ordinals. In each orbit take a representative and a finite tuple of branches supporting it. Code a member by the orbit label and the set of all images of the tuple under permutations over F sending the representative to this member. These sets are nonempty, disjoint within an orbit and supported by F and a support for the member. All representative choices are external. Only the resulting graph must be supported.

Use as coordinates all supported presentations of algebras on subsets of the host satisfying 1 and 2. G acts on these coordinates by transport of structure. Take B to consist of all finitely supported elements of the product, with the induced action. It is a Boolean algebra with joins of all supported families. At a given coordinate the evaluated family has a support obtained by also pinning the coordinate. Its join exists, and the assignment of joins has the family's support by uniqueness. An element of any coordinate extends by zero with finite support. In particular that algebra is the full interval below the unit of its coordinate. The coordinate set includes the two-element algebra.

One may throughout take joins in the ordinary Boolean completion. It adds no supported elements. Indeed the old elements below a supported element form a supported family, whose old join equals the proposed element by order density. Equivalently every join here is a supported one.

## Interpretation

Take a classical root and an extensional terminal Boolean evaluation over B. Use D for individuals with crisp equality and identity transport. At the terminal, proceeding up simple types, admit every finitely supported B-valued row f on all tuples of the argument domains respecting their equality degrees, namely
\[
 \delta(x,y)\le (f(x)\leftrightarrow f(y)).
\]
Equality of two rows has degree the meet of pointwise equivalences, and tuple equality is the meet of component equalities. Use actual functions, so equality of degree one is literal identity. For the empty tuple this gives B. At the root a relation is an arbitrary pair of a supported set of root tuples and one terminal row. The projections h are second components. Root equality is literal equality. G acts throughout on functions by simultaneous change of inputs and values. Since a pair of finite supports has finite union, **every terminal row lifts**, even with empty current extension.

For clarity, the C verification is the terminal case of the Boolean row method. Compute terms at the root and in the Boolean row on projected parameters, binding over the full local domains. Terminal necessity is identity. Root necessity tests present truth and terminal degree one. All Boolean joins and meets required at the terminal exist, since the family of values is supported over the parameters by equivariance. Application respects degrees by the displayed condition, and a common degree of agreement passes through the binders. Induction therefore gives admissible sections and abstracts and commutation with projection. Root singleton tests and terminal equality tests are admitted. Whole agreement of root rows is exactly necessary pointwise agreement, using all local arguments at the terminal. This verifies substitution, conversions and closure under theorem equivalence. If desired for ordinary two-valued semantics, restrict the many-sorted evaluation diagram elementarily to a countable one and take terminal ultrafilters meeting the existential witness requirements for that diagram. They separate its degrees by the usual enumeration, refining any chosen nonzero condition. Truth at the root is preserved. No claim that the domains are externally full after this restriction is needed.

Surjectivity gives BF at the root, and it is automatic at the terminal. For a supported root set E of tuples take E itself with terminal row
\[
 y\longmapsto\bigvee_{x\in E}\delta(hx,y).
\]
It has the same support, necessarily contains each original member and is below every tester necessarily accepting those members. It is rigid, since at the terminal every field is rigid. Every rigid copy has exactly this terminal row by these same two comparisons. For Boolean Completeness take the union of any current family on current tuples and the join of its projected entries at each terminal tuple. This is supported, respects degrees and is the least upper bound by pointwise comparison. At the terminal use the join of the entries weighted by their Boolean membership in the family. Taking complements gives meets.

## The ordinal bound

At the root every supported well-order of individuals has its field inside the finite support F of the order and field. Otherwise the least element outside F would be fixed over F, contradicting the cone observation. Here removing F is an admitted subset test.

At the terminal take any field and order, and fix one coordinate L. Include in F supports for the field, the order and this coordinate. For each x take the L component of the truth degree
\[
  \text{the order well-orders the field and }x
      \text{ is its least member outside }F.
\]
These components are equivariant over F and pairwise disjoint by crisp individual identity. By the obstruction they vanish, since by definition none can select a member of F either. The least-member test for the field minus F shows that on the degree of well-orderhood, the field is contained in F at this coordinate. This works separately at each coordinate. There need be no uniform finite bound across the product.

The ordinary numeral iterates form a supported inductive field at the root and at the terminal (there take the join of their equality tests). Each k is witnessed by k distinct branches at both readings. The whole population cannot have finite size, since it has k+1 distinct members for each k. This proves both infinity assertions. At the terminal a truth degree need not decide an exact finite size uniformly. The join over k of the equality tests is what is used.

Now consider the actual inexact ordinal constructors. The countable field of tests “well-ordered with at least n elements” for ordinary n, together with bottom, is pointwise G-fixed. These are the tests on both readings of the same root relations. Zero is the n=0 test. Taking a restricted proper prefix gives the next threshold, and preserves bottom. The limit of a rigid family of such tests conjoins precisely the indicated thresholds with well-orderhood. Indeed its terminal interpretation is the exact Boolean direct image, so universal testing there is equivalent to testing each projected original member. The empty family gives zero. Bounded nonempty lists give their maximum threshold, and bottom or unbounded lengths give bottom, by the finite bound separately at every coordinate. Thus this field is closed and the benchmark H is contained in it. In particular H is at most countable and fixed pointwise.

## Representation

Take any small complete Boolean algebra in the revised sense at the root. No finite support F can fix μ members of its carrier individually. Otherwise a field Y of μ of them strictly exceeds H and is power-closed. Indeed all subsets of Y and all graphs between its elements are admitted. Any strictly smaller subfield has external size below μ, so all its subsets have codes among fewer than μ elements of Y by the strong limit property. The coding graph on arbitrary spellings uses only the trace on the subfield, hence is supported over F. The size comparison with H likewise uses fixed elements. This contradicts smallness.

Every element has a finite support, and there are τ finite supports, so the carrier has size at most τ. Transfer to the host by the injection above. Every supported subset there pulls back to an admitted subset, giving condition 1. Condition 2 holds since one can adjoin the support of the injection to any proposed finite pin. Thus the transferred presentation is a coordinate. Its isomorphism onto the principal interval of root propositions with current bit zero and terminal entry confined to that coordinate has a supported graph. Use the bottom interval for the trivial algebra. This proves Mathematical Possibilism at all carrier types.

The terminal has just two propositions locally, so necessary scalar infinity fails. Relational Choice fails at the root on the requests for one of a pair of branches, using the current pair predicate with empty terminal entry. Over any finite pin choose two branches in a cone avoiding the pin. An automorphism supported inside that cone can interchange them.
