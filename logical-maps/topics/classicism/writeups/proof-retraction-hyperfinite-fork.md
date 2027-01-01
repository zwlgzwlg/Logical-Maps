# A fork after one retraction

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 1 January 2027.

Use the fork in [Two uses of witness trees](proof-hyperfinite-fork-witness-tree.html) §1 and the bare retraction in [Witnessing on ordinary descents](proof-tree-retraction-stack.html). The priority models in [Two uses of witness trees](proof-hyperfinite-fork-witness-tree.html) §2 all have infinitely many propositions at the root.

**Common conclusion.** Arithmetic Necessitism, Necessity of Arithmetic, Finite Rigidity, Potential Infinity at both e and t and Witnessed Possibility hold together with failure of the Axiom of Infinity at t. In one setting that axiom is possible, in the other it fails everywhere. Both have local Finite Weak Rigidity and Finite Inextensibility, necessary Atomicity at all relation types and necessary Boolean Completeness at t.

## Two choices of fork

In [Two uses of witness trees](proof-hyperfinite-fork-witness-tree.html) §1 change the individuals of V and E to a singleton. The terminal E is extensional. Choose one of two index sets for the exits from V to E.

* Use countably many exits and ordinary full tables. At each relation type V has a current powerset and a sequence of whole E values. Its scalar domain is infinite.
* Use k exits computed internally in the ultrapower M of [Two uses of witness trees](proof-hyperfinite-fork-witness-tree.html) §1, with k the class of the identity enumeration of the positive integers. V has the internal full tables. The scalar domain has internal finite size 2^(k+1), exceeding every ordinary finite size. Every type at V is internally finite.

Give W ordinary individuals ω and constant transport to V. The W exit factor at a relation type is as before, an arbitrary current V row and one E value repeated on all exits. Write this factor as L. An abstract computes its V row on all V arguments and its E entry on all E arguments. The E parameters are the same at each exit, so L suffices. At t it has four elements in either setting.

## Retraction and tree

Add S with the same individuals as W, entrances u_i from W to S for natural i, and a return v with u_i v the identity of W in travel order. They preserve individuals. The fork is entered only at W. At any relation type with current powersets P_W and P_S of the respective tuple domains, take
```
W    P_W × (P_S^ω / U) × L
S    P_S × W
```
where the last factor at S means the whole W value of this type. Here U is a free ultrafilter. The return reads that factor. For a representative (A,(B_i),l) of w the entrance at i reads (B_i,w). Thus the return cancels the entrance. The exit to V uses l as described above.

One may stop at this W if the signature demand is omitted. To include it, use the common finite-list construction of [Two uses of witness trees](proof-hyperfinite-fork-witness-tree.html). The children of a positive-height W are the W sites of the preceding height. Replace L at this height by the finite product of their whole values and use the product of their individual domains with child projections. Include a separate S with the same individuals as its W and the same local retraction rules at each height. Projections from W onto the children are jointly surjective. The unmarked-height argument and compactness therefore apply.

For clarity, the ultrafilter quotient compares **whole** S rows. When finitely many W representatives are changed, intersect the large sets of agreement before varying any bound argument. This gives identical entrance values simultaneously on that intersection. A term with W parameters has the current evaluation, the sequence of current evaluations at S on the entered parameters, and the whole exit evaluations. At S use current evaluation and the W evaluation on returned parameters. These prescriptions commute with entrance on a large set, since the returned parameters are the original W parameters, and with return exactly. The same calculation with all bound values gives abstraction, application and substitution. Equivalently this is the broad-tree construction of [Witnessing on ordinary descents](proof-tree-retraction-stack.html) reduced to a single cancellable pair. Repeat the same large sets at every return to that W. A mandatory exit enters a strictly lower height or V, from which there is no return here. Equality is detected on the coordinates, using fresh tuples in the corresponding rows. Thus H and Logical Equivalence hold as in the two sources. The order at W is the product order with the ultrapower order on the sequence, and at S the product with the returning W order. The forward inclusion tests are mandatory at the current row, exits and returns and on a large set of entrances. Conversely these tests can be repeated at all revisits by cancellation.

## Finiteness bounds and signs

Suppose a W field F contains distinct tuples x_n, for n natural. If F is weakly rigid, persistence means that for each n on a large set of entrances its S row contains a tuple returning to x_n. If F is inextensible, the same assertion holds because the entered field is weakly inextensible on a large set. If no member returned to x_n at such an entrance, take an S tester full currently with W factor full except for deleting x_n in its W current extension. Every S member necessarily passes, since repeated returns preserve its W image. But the returned F has x_n. This violates weak inextensibility.

At i select the greatest n≤i hit by such a returning tuple, if any. The index tends to infinity modulo U, since each fixed n is hit on a large set. In the W tester take full current and exit rows and at i omit all tuples returning to x_n for this selected n. Every fixed W tuple necessarily passes since its return is itself and at most one of the distinct x_n. Yet F fails inclusion on a large set of entrances. Thus F is not weakly inextensible. This proves both finite bounds and hence Finite Rigidity at W.

The W scalar width at height zero is 2·2·4=16 and S has twice that width. Each higher tree height is still finite by the product formula. These factors are complete atomic Boolean algebras. So are the scalars at V and E in their own readings. At relation types atomicity follows from the same products, using a sequence of singletons in occupied columns for a nonzero ultrapower factor. Exit factors are atomic by the row products and by internal singletons at V. Current powersets in each respective reading give Relational Choice and Transversal at every point.

At W and S the ordinary numeral orbit is a current predicate, exhausting all Frege numbers. It counts the ordinary finite sizes by deletion. Standard numerals transport to the corresponding terms, and V realizes each standard size of a field of propositions. Hence Potential Infinity at t holds at W. Its individuals are infinite. Necessity of Arithmetic holds since the ordinary sites have standard arithmetic at every true guard and in the internal finite case no guard holds at V or E. Arithmetic Necessitism holds at W since E is accessible and finite at every type, defeating every boxed guard. The two signs of possible Infinity at t follow from the respective sizes at V and the finiteness at all other points. The same conclusions survive the finite-list compactness step.
