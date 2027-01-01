# Forgetting an exit label at every level

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 1 January 2027.

**Result.** One model has No Contingency for the signature, hence Converse Witnessed Possibility, and at every level Strong Atomicity at all types, Boolean Completeness at all relational types, Intensional Choice, Weak Rigid Comprehension, Barcan at every type and Actuality. Rigid Power fails already for a bound of type tt. This adapts [forgotten-labels](proof-forgotten-labels.html) to isomorphic tails. The two letters in the composite are different to avoid overlapping replacements. The labels used to distinguish members after the first letter become invisible at the end of the composite.

### Tables

For every integer k ≥ −1 use a disjoint copy I_k of a fixed uncountable set. At each level k ≥ 0 use these arrows, freely composing them in travel order.

* a,b and c_i for i in I_{k−1} lead to level k+1.
* d_i for i in I_k leads to level k+2.

The empty path is the identity. Individuals are the natural numbers with identity transports. Interpret constants in any signature by zero and top at every level. The product of the permutation groups of the I_k acts by relabelling. A pin is a countable set of labels, fixed pointwise. At level k all local objects will be unaffected by permutations below I_{k−1}.

Induct on types simultaneously at all levels. A relation at k has one extension on the entire local argument domain at the end of each finite path w from k, including the empty path. Use the empty tuple for propositions. Relabel paths and argument tuples simultaneously. Admit tables X with a pin M satisfying both requirements below.

1. Permutations fixing M preserve the table.
2. For every path u ending at j, every i in I_j outside M and every suffix v from j+2,
   X(u d_i v) = X(u a b v) as whole extensions.

All indices on letters are those available at the level where the letter is used. Enlarging a pin preserves the conditions. Relabelling carries admitted tables to admitted tables and only levels from k−1 on can act at k. Transport h_u restricts the table by prefixing u. This is admitted by adjoining the letters' labels in u to a pin. Relabelling and transport satisfy g(h_u X) = h_{gu}(gX).

Call a path free if it contains no consecutive a b. **Any equivariant assignment on free paths with a countable pin M has a unique admitted completion.** Replace each occurrence of a b, starting at j, by a d_i with i in I_j outside M. Occurrences are disjoint and no new a b is formed. The answer is independent of the choices. Indeed the labels of I_j previously occurring in a path using a b at j are absent everywhere else on it, since I_j can label only d at j or c at j+1. They cannot occur in the endpoint domains either, which use levels j+1 and higher. Thus changing a fresh i is an allowed permutation with trivial action on the whole argument domain. The completion is equivariant and obeys condition 2, since one may make the indicated replacement first. Enlarging M leaves it unchanged. Conversely condition 2 recovers all values this way. Comparing on free paths suffices for inclusion by taking a common pin.

### C and the common positive signs

Use ordinary current truth on each level. Application takes sections using the transported argument on every path. Abstraction evaluates the body on the transported parameters and all fresh local arguments at each endpoint. For condition 1 use term equivariance under simultaneous relabelling, which permutes every full local quantifier domain bijectively. For condition 2 take a common pin of the finitely many parameters. Their images under u d_i and u a b are literally identical by condition 2 for all suffixes. Thus even the whole rows of the abstract agree, with no restriction on fresh arguments. The same verifies sections, connectives and quantifiers. Associativity gives commutation with transport, substitution and the conversions. Current singleton tests are available at every type, using the tuple pin and the empty path alone. Identity is literal equality. Equality of all rows on all local arguments gives equality of tables, which verifies the C rule for theorem-equivalent bodies. Boxes test all paths, and entailment is rowwise inclusion. All tails are isomorphic by shifting levels and matching the corresponding label sets, preserving the constants. This proves the signature claim and in particular Converse Witnessed Possibility.

Every nonbottom table has an occupied free row by completion. A singleton tuple confined to that free row is admitted by pinning the tuple and the path labels. It is empty on every other row, since generic replacements for a nonfree path avoid those labels. Its transports are either zero or again confined to a singleton on a free row, giving Strong Atomicity. The singleton scalar at the empty path gives Actuality.

For Boolean Completeness take rowwise unions on free paths over a presently admitted family. The family pin fixes the assignment by equivariance of transport, so completion gives a join by the inclusion test. Likewise take the direct images of any present extension on free paths. Completion agrees currently, includes all transported original members by comparison with each tuple haecceity, and is included in every table necessarily accepting those members by free-path comparison. This is a weakly rigid copy.

For Intensional Choice take a necessarily inhabited table with pin M. There are only countably many orbits of free paths over M. Each word has finite length, with the countably many pinned labels and otherwise only fresh labels to record, up to their equality pattern. On each orbit the extension is literally constant. In fact the permutations matching two paths over M can be confined to the indices used on the path, all strictly below the first level used by the endpoint domains. Choose the same one tuple for that whole orbit. Adjoin the pins of these countably many choices to M. The resulting free-path singleton assignment is equivariant over this larger pin. Completion gives a singleton on every path and is included in the original table.

Each transport is onto. For an arbitrary whole relation X at the next point, lift through b or a specified c_i by placing X below that prefix and zero elsewhere. For d_i do the same, pinning i as an exception. For a place X below a and h_b X below every d_i, leaving other cones and the current row empty. This last prescription satisfies condition 2 already at the empty prefix, and all remaining comparisons are inherited. These lifts and unchanged individuals give Barcan at all types.

### The missed rigid part

A table is rigid exactly when it gives the direct images of its present field along all paths. At each step weak persistence gives one inclusion and weak inextensibility the other, since at a single letter one may exclude one unwanted tuple on that row alone. Iterate for rigid tables. Conversely exact images give rigidity by composition.

Fix level k. For i in I_k take the proposition x_i true just on paths a c_i and d_i. Let y be true just on a b and every d_i. These are admitted, with pin {i} and empty pin respectively. Let F have for its current members the x_i and y and at every path their direct images. Its table is equivariant without pins. At a b the images are bottom and the scalar true just at the empty path. These are exactly the two images at each d_i as well. Every longer path has only bottom. Thus F is admitted and rigid.

After a, the images of the x_i are the distinct scalars true just on c_i, and that of y is true just on b. Take the part Z consisting of all the former with their exact images on every continuation. This is admitted at k+1 with empty pin since all paths of length at least two in level increments have only bottom. It is a rigid part of h_a F.

If a rigid part of F transported to Z, distinctness at a would force its present members to be precisely all the x_i. At a b their only image is bottom, whereas at every d_i they have both images. This violates condition 2 for any countable pin. Thus the property of being a rigid part of F has a member at a outside the image of its present members. The tester excluding Z just on that free row witnesses failure of weak inextensibility. This refutes Rigid Power, and the same field of the x_i lacks any rigid copy.
