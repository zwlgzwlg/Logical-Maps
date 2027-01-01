# A second continuation defined by the tails of the first

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 1 January 2027.

For the term calculation use the [three-object diagonal ultrapower](three-object-diagonal-ultrapower.html).

**Result.** Local Boolean Completeness at all relation types, Weak Rigid Comprehension, “self-atoms are atoms” at all types, and even necessary Strong Atomicity do not imply necessary .3. The failure can be a failure of .2.

## Construction

All individuals are the same singleton. Use top for relation constants. T is the full one-site action of the additive monoid of natural numbers. A relation is an arbitrary sequence of current extensions on the entire lower tuple field. At position n shift to its tail by deleting the first n entries. Write this shift as h_n. Application reads the current row, abstraction puts the entire current extension on each row using the shifted parameters, and necessity requires all rows. The equation for shifts follows from addition. Every shift is onto by filling earlier rows arbitrarily.

Let W be the ultrapower of T by a free ultrafilter on the natural numbers. Include all its term operations, current application, formula evaluations and modal tests in the ultrapower, as in the cited construction. Thus the order is the internal rowwise order and observations use all internal positions. For any T object t put
$$
 j(t)=[n\mapsto h_n t].
$$
The essential property is that j commutes with every term operation: at coordinate n use the shift law for that operation and then apply Łoś. There is no claim of preservation of current truth by j.

Prepend S with two independent continuations T and W. Its relation objects are triples of an arbitrary S current extension, a T object t, and a W object w. Prepend R with one continuation S. Its objects are pairs of an arbitrary R current extension and an S object restricted by w=j(t). The lower tuple fields at R and S are always their own, including at a binder. Compute terms successively, taking current extensions and the whole corresponding term on the entered parameters at each subsequent site. At R the restriction holds for the result by the term property just proved. Thus application, substitution and the conversions commute with every indicated projection. Literal equality of records agrees with identity by current singleton tests. H follows from equality on the whole argument field at each observation and the corresponding ultrapower law.

The necessity test at S requires current truth and necessity in both continuations. At R it suffices to test the R and S current rows and every ordinary T position. Indeed truth at every T position implies truth throughout every tail, hence throughout W by Łoś on the shifted parameters. The same reasoning for inclusion of relation objects gives precisely the product order of the R and S current rows and the T sequence. It does not assert that every S argument is a projection from R.

## Verdicts

There is full local Boolean Completeness at R by that product order. Do not infer arbitrary external joins in W. For a current field at R take its direct image on each of these displayed rows, and put the prescribed j-image on W. This gives weak persistence and weak inextensibility since every necessary tester covers each displayed image, and the remaining inclusion follows by the product calculation.

The atoms at R are singletons on individual displayed rows, with bottom elsewhere in the product. For a T singleton its shifts are eventually bottom, so its hidden component is bottom as well. The shifts of such an atom are singletons or bottom. At S the two continuations are independent and each atomic with strong atoms, by the same row calculation at T and by transfer at W. This gives necessary Strong Atomicity throughout. For “self-atoms are atoms” at R take the first occupied displayed row, ordered R, S, then T in numerical order. The shifted relation there is a currently instantiated atom. A current-only tuple singleton lies below it, so it equals that singleton there. Thus no later displayed row is occupied, and there was no earlier one. It is an atom back here. The map's implication to local .3 applies.

At S a proposition can be true throughout one continuation and false throughout the other. Thus .2 fails there. Scalar Barcan at R also fails by testing on the S current row for membership in the projected image, with all remaining rows full.

For clarity, Tame Rigidity and Rigid Comprehension both fail at R. For the full scalar field take the weakly rigid copy above. On every ordinary T row it contains all scalars by the surjectivity of shifts, so its W entry is full too. However at S its current members have W entries in j[T]. This range misses the W scalar given by the constant class of the singleton at position zero. A single ordinary bit sequence can have that exact tail at most once. Use a tester at S with full current and T entries, at W omitting that scalar at the initial row alone, full later. It necessarily covers every S member and violates the required inclusion. Hence the weakly rigid copy is not rigid. It is unique among weakly rigid copies by mutual testing, excluding a rigid one.

## A common endpoint instead of an ultrapower

**Second result.** Even with necessary .2 and necessary “self-atoms are atoms” at every type, local Strong Atomicity at t does not imply necessary .3. This is the paired limit example. It makes no completeness claim.

Use T with ordinary moves in the monoid ℕ × (ℤ/2), acting by addition, plus a single final move to an extensional singleton-population site U, unchanged by any prefix. At T use arbitrary tables on the ordinary moves which are eventually constant as whole current extensions, independently of the bit, plus an arbitrary U value. As above all populations are singletons. At every type, for each t the whole shift by (n,i) eventually takes one value j(t), independently of i. Its ordinary rows are constant, and its U value is unchanged. This rule is compatible with terms: for a finite list of parameters the shifted list stabilizes jointly, so the entire result on every local tuple has constant current table eventually. The U computation is unchanged. This proves closure, the shift rule, and commutation with j by term induction.

Give S two continuations into T, sharing the final U. An S object has an arbitrary current extension, a T value t, and another T value w with the same U projection, required fixed by the bit shift (0,1). This requirement is closed under all terms by shift compatibility. R again has its own current row and exactly the S projections satisfying w=j(t). The term, identity and H checks above apply, now by eventual equality in place of Łoś. The order at R sees just R, the current S row, all ordinary positions of the first T, and U. Any inequality at the second T would recur on the first. Thus scalar atoms at R are singleton rows among these displayed positions. They remain atoms or vanish: an isolated first-T entry has empty second branch, and a singleton at the common endpoint remains a singleton there. This gives strong atomicity at R, and the same singleton test gives strong atoms at R on arbitrary tuples.

Every nonzero entry at S admits a singleton restriction except on the second branch, where the two bit positions at a fixed level must be taken together with the same tuple. Such pairs are atoms there. Every site is therefore atomic. A self-atom at S cannot be occupied in that paired part. If it were, on arriving there its shift would be instantiated both at the identity and at the bit flip, hence divisible in T. All other positions are linearly ordered by reachability, allowing ties. Take a first occupied position. Its shift must be a singleton at the identity, since current-only tuple tests exist, so no different occupied position can follow, even in the same mutually accessible level. The same argument works at T, U and on the displayed positions at R. Thus self-atoms are atoms necessarily.

All observations reach the same final U, giving necessary .2. At S, however, take the two propositions true respectively just on the ordinary part of the first and just on the ordinary part of the second continuation. Both are possible and each excludes the possibility of the other wherever it holds. This violates .3. The paired scalar atom on the second continuation has no self-atom below it. The S image of R misses it, so an S current test for the range with full further rows also witnesses failure of propositional Barcan at R.
