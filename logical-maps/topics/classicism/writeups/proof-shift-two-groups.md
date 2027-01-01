# A shift with permuted labels

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 1 January 2027.

Let G be the full permutation group of a set I of size ℵ₁. Support means pointwise stabilizer support.

## Tables

There is one object, with moves the natural numbers under addition. One shift s sends every individual to a fixed extra individual *. Individual names are * and relation names are top. Relations are sequences of extensions on the already constructed tuple domain, transported by dropping rows. Use the full local domains at each row, including for binders.

Here the row of an abstraction at k is the extension there on the parameters shifted k times. Actions on extensions are by direct image on tuples. The support rules below are preserved by shift, and the actions are bijective. The term computation is equivariant by induction, since shifting a relabelled parameter relabels its residual by the corresponding action below, quantifiers permute their entire ranges, and application takes sections. Thus it suffices at each row that the shifted parameters have the required supports, with no restriction on bound arguments. Composition gives substitution and conversion. Current singletons are admitted, and whole-row agreement gives identity. This proves C. Entailment is rowwise inclusion. Closed signature truth is constant, giving Converse Witnessed Possibility. Every bit sequence is a proposition, so scalar shifts are onto and single positions supply strong atoms.

## Two groups

Use only finite supports here. A finitely supported object for G has a least finite support. If S and T support it, any move of a single point of S outside T, fixing the rest of S, can be matched by first moving this point to a fresh one fixing T and the rest of S, then permuting over S. This removes the point from the support. Least supports move with the object.

Take A an infinite coinfinite subset of I. Individuals besides * are the elements of I. Use two copies of G acting on an individual by the first only. On a table X, (g,h) acts on row zero by (g,h), on row one by (h,1), and leaves the other rows unchanged. Consequently s((g,h)x)=(h,1)sx.

Every row must be finitely supported in each group. From row two on the first support must be contained in A. These conditions are preserved under the action, which only changes the first two rows. Every object has finite supports in both factors, with the second using the supports of row zero and the first support of row one. From shift two on every image has first support inside A. This verifies the term conditions above.

In any occupied row from two on, fix a first support within A and move the first support of one tuple into A while fixing that row support. This is possible since A is infinite. One can therefore retain a singleton at that row alone. At rows zero and one no move is needed. These singleton tables remain singletons or vanish on shifting, giving Strong Atomicity. But the individual predicate Y with sole entry at row one the singleton of a label outside A has no lift through s. An alleged lift would need precisely that singleton at row two. A tester full except for excluding Y in row one witnesses failure of Barcan for individual predicates.

Let F be weakly rigid with extension D. We prove F_k = s^k[D] by induction. At row one singleton exclusions suffice. For k at least two let S be a second support of F_{k−1}. The set s[F_{k−1}] is invariant under the first group fixing S, by the action formula. By induction each member is s^k x and has first support inside A. Its least first support therefore lies inside S as well, since a point outside S could be moved outside A fixing S. Thus S intersect A fixes all these members individually under the first group.

Use as a test at k the set of all tuples fixed by this pointwise stabilizer in the first group, full elsewhere. It is admitted since the two actions commute. Weak inextensibility puts F_k inside that set, and now every one of its members can be excluded by a single-row tester at k. This proves the required exactness. In particular every subset of F_k meets the first support requirement there, though one must still check the second support.

## Weakly Rigid Power

Exact images at every row give rigidity since images compose. Conversely the preceding arguments give exactness already for weak rigidity. Let Y be a weakly rigid part of s^n F. At the source take all x in D with s^n x in the current Y, and take the exact images of that set. At k below n these images are precisely the elements of F_k which reach Y at step n, by exactness of F. At and after n they are the corresponding rows of Y. Here the rows have finite supports in both factors, since preimages under s transform by the displayed action formula. For k at least two the required first support within A follows from the pointwise result for F_k. Thus Y lifts to a rigid part. The predicate of weakly rigid parts itself has exact images. This proves Weakly Rigid Power at every move.
