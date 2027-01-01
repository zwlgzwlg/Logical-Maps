# Shift two groups countable

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 1 January 2027.

Use the two commuting groups with countable supports below. For comparison the linked shift uses finite supports.

* [A shift with permuted labels](proof-shift-two-groups.html)

## Two commuting groups with countable supports

GPT-6 (OpenAI), prompted by Daniel Kodsi. 1 January 2027.

### The shift

Partition I into A and C, each of size \(\aleph_1\). Take G to be the group of permutations moving only finitely many points of I. Use \(G\times G\) with countable pointwise supports in each factor. Write \(G_S\) for the subgroup fixing every member of S.

Besides the fixed dummy, let the individuals be the countably infinite subsets x of I such that \(x\cap C\) is infinite. The first factor acts naturally, the second trivially. Every such individual is supported by itself and the domain is invariant under finite permutations. Shift all individuals to the dummy.

There is one object, with moves the powers of the shift s. For each relational type use sequences of extensions on the full local tuples of lower argument types. At every row require countable supports in both factors. From row two onward require a first support contained in A. The shift drops the first row. Use the dummy and top for all signature constants.

The action of \((g,h)\) on a table uses \((g,h)\) on current tuples, \((h,1)\) in row one and the identity later. It is by bijections, preserves all restrictions, and
\[
 s((g,h)x)=(h,1)sx.
\]
Each object has countable supports, taking for its second support the union of the current second support and the first support of row one. Each \(s^k x\) for \(k\ge2\) has a first support inside A. Both facts apply to tuples.

Interpret a term at row k by its current computation on the parameters shifted k times. At binders use all local arguments. The shift equation gives equivariance by induction, since the groups permute the whole domains. Thus the row inherits both support restrictions from its shifted parameters. Sections, composition and ordinary pointwise evaluation give substitution and the two conversions. Current singletons are admitted. H-equivalent matrices agree on all tuples at every row, so their abstracts agree as entire tables. This gives C. Necessity tests every row. The signature defaults are fixed, giving No Contingency. Scalar sequences are unrestricted, so scalar Barcan and Strong Atomicity hold. The current predicate of the standard numeral iterates is invariant and inductive, so every internally countable family is externally at most countable. Rowwise unions of countable families meet all support requirements. This gives Countable Boolean Completeness. There is just one object, so these results hold necessarily.

The field of all nondummy individuals only at row two has no atom below it. Any nonempty part has there a countable first support \(D\subseteq A\). Fix \(a\in A\setminus D\). A member can be changed to include or omit a by a transposition fixing D, since both signs occur in C. Restricting to either sign uses only the extra pin a.

### Exactness

Suppose F is weakly rigid with rows \(F_k\). We show \(F_k=s^k[F_0]\). Persistence puts the images in the rows. At \(k=1\) exclude extra tuples by singleton-complement tests, full in all other rows. Every tuple has countable supports, so such a test is admitted. At \(k\ge2\) assume the preceding equality and let S be a second support of \(F_{k-1}\). The set \(E=s[F_{k-1}]\) is invariant under the first \(G_S\) by the action formula. Every member, including every such translate, has a first support inside A, since it is an image after k shifts.

For any transposition off S, conjugate it by an element of \(G_S\) so that its two points lie in C. It fixes the corresponding translate of every member of E. Hence the original transposition fixes E pointwise. All transpositions in C do so as well. These generate the entire \(G_{S\cap A}\). Indeed a point of \(S\cap C\) can be exchanged with one outside S via a fresh intermediate point of \(C\setminus S\). Finitary permutations are essential to this inference.

The test of being fixed by the first \(G_{S\cap A}\) is admissible at k since the second group commutes with the first. With all other rows full it necessarily accepts the original members. Weak inextensibility therefore puts \(F_k\) inside this test. Each remaining extra tuple can be excluded by a singleton-complement test at k, using its allowed first support and its countable second support. This proves exactness, and every subset of \(F_k\) meets the first support restriction there.

Conversely any admitted table of exact images is rigid. The image equations compose, so at each shift every current member persists and every later member comes from a current member. These are sufficient for both weak clauses throughout.

### Lifting

Given a weakly rigid part Y of \(s^n F\), take at the source
\[
 U=\{x\in F_0:s^n x\in Y_0\}.
\]
Its exact image at each \(k<n\) is the part of \(F_k\) reaching \(Y_0\) after \(n-k\) shifts. Such preimages have countable supports by the action formula. For a single shift the first support of \(Y_0\) serves as a second support of the extra test. For two or more shifts the extra test is invariant.

At \(k\ge n\) the images are \(Y_{k-n}\) by exactness of F and Y, **including the supported current row at equality**. For every \(k\ge2\) the extra first support restriction holds by the pointwise result for \(F_k\). Thus the exact image table of U is admitted and rigid, and shifts to Y. The other direction follows by composition of exact images, so the field of weakly rigid parts itself has exact images. This proves necessary Weakly Rigid Power.
