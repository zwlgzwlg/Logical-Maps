# Numerical rigidity can fail under invariant signature theory

## Exact images

We use the exact-image observation underlying the public model *Entrance to one nonstandard classical arithmetic*. Write $E(F)$ for the current extension, not for the entity $F$. For an arrow with tuple transport $j$, the relevant condition is

$$E(jF)=j[E(F)].$$

Exact images at every arrow suffice for weak rigidity: persistence gives the forward test on current instances, and every later instance has a current antecedent, giving the weak inextensibility test. Conversely, persistence gives inclusion of the image, and a tester omitting a later tuple outside the image, while accepting all transported current instances, refutes weak inextensibility. We verify the availability of these testers separately below. In particular, to make the property of weak rigidity weakly rigid, it suffices that weak rigidity be preserved and that every later weakly rigid entity have a weakly rigid lift. These observations include the empty argument tuple.

## 1. Fronts and residual trees

Use the [well-founded front construction](iterated-ultrafilter-fronts.html#worlds-and-ultrafilters)
with a singleton individual domain and no deterministic letters.
Thus a front $T$ is a well-founded tree in $\omega^{<\omega}$ with all
children at each nonleaf. Write $W_T$ for its leaf ultrafilter, formed
by iterated sums using one fixed nonprincipal ultrafilter on $\omega$.
At each relational type we take unrestricted extension tables on these
finite paths modulo agreement almost everywhere at **every** front.

### Interpretation of terms

Grafting a different front at every leaf still produces an allowed front.
Thus [separation by refinement](iterated-ultrafilter-fronts.html#the-local-types-and-their-action)
makes the residual map well-defined on the ultrapower, and the
[abstraction and Łoś argument](iterated-ultrafilter-fronts.html#comprehension-and-truth-at-each-object)
gives C and evaluates every formula leafwise. A residual at a single
prescribed branching edge need not be intrinsic. It is the family
of residuals modulo $W_T$ that transports the relation.

The [lift by disjoint subtrees](iterated-ultrafilter-fronts.html#further-consequences-in-this-model)
works at every relational type and along every refinement. Here it also
gives surjectivity at **all** types, since the individual ultrapowers
are singletons. This yields necessary Barcan. We use surjectivity on
argument tuples as well as on the relations to be lifted below.

### Exact images and lifting

Two fronts have a common pruning $H$, stopping at the first leaf of either. On a $W_H$-large set of leaves one specified front stops first, allowing ties. Consequently, up to restriction to large sets the fronts are comparable. More explicitly, if $T$ stops first almost everywhere, the other front can be replaced by a graft of $T$ agreeing with it on the large common cones. The identification of the ultrapowers on these cones respects the projected entities, tuples and application.

The [common-leaf comparison](iterated-ultrafilter-fronts.html#strong-atomicity-at-every-relational-type)
and [omission tester](iterated-ultrafilter-fronts.html#tame-rigidity-and-the-failure-of-rigid-power)
apply here without the deterministic case. They give the exact-image
criterion at the start. Exact images from the start to both ends of a
refinement imply exact images along that refinement by composition.
This proves preservation of weak rigidity.

For lifting, let $A=[A_u]$ be weakly rigid at $T$. By the formula induction we may take every $A_u$ weakly rigid at the start, changing a small set if necessary. Install their tables below the leaves of $T$. At each preceding node $v$ put the inverse image of the extension of $[A_u]$ on the remaining front below $v$, under the projection from the start to that front. Call the resulting entity $B$.

At $T$ the image of its root extension is exactly $E(A)$ by surjectivity. At any intermediate pruning $S$, its extension is the inverse image of $E(A)$ under transport from $S$ to $T$, by the sum definition of the ultrafilters. This is exactly the image of the root extension, again by surjectivity. At further grafts of $T$ use weak rigidity of $A$ and composition. The common-pruning comparison proves the same equality for every other front. Thus $B$ is a weakly rigid lift. The predicate of weak rigidity therefore has exact images, and its weak rigidity is necessary by the formula induction for closed sentences.

### Arithmetic and the signature

Interpret names by the indicated fixed entities. Every closed signature sentence has its starting truth value at every front, by the same induction. This gives signature B and Modal Freedom directly. For Converse Witnessed Possibility a possible named instance is already true, and its names furnish existential witnesses. The guarded arithmetic sentences likewise have constant truth values, giving Necessity of Arithmetic.

The counting type here is $t$. A table true exactly at depth $n$ is
distinguished from each of the others by the constant-depth front at
$n$. Thus the proposition domain is infinite and the unrestricted root
labels supply all its current subsets. Apply the [numerical counterexample](iterated-ultrafilter-fronts.html#the-numerical-counterexample)
with $\nu=(tt)t$ in place of $(et)t$. We get $\Box I^*_t$, yet at the
first branching front the tester rejects the class of the sequence of
successive numerals while necessarily accepting every original number.
This is the finite-size calculation of *Growing stages with ordered loops*
with unrestricted starting labels.

For the companion cluster argument with necessary Intensional Choice, see [symmetric Cohen hierarchies](symmetric-cohen-hierarchies-with-an-arithmetic-exit.html).
