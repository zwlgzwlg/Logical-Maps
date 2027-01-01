# Finite bounds with split entrances and Cohen classes

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

## One exact entrance and a family of approximate entrances

Necessary Finite Inextensibility, necessary .3, Converse Witnessed Possibility, necessary Actuality and both Infinity axioms necessarily are compatible with failure of Finite Weak Rigidity. The key is to have a part of the domain on which approximate entrances lose information, although a prior exact entrance protects everything.

### Construction

Use the one-kind raw tables and broad trees of [the ultrafilter stack](ultrafilter-stack.html). In chronological order take mandatory arrows a and j and an indexed family h_n for n in ω, required on a set in a fixed free ultrafilter. Impose
```
a j = 1,    a h_n = a,    h_n j = j,    h_n h_i = h_i.
```
Reduction terminates and is confluent. The overlaps a h_n j and a h_n h_i reduce to 1 and a respectively, and three-letter overlaps starting with two indexed arrows reduce to the last arrow. Thus the words have unique forms
```
j^m a^k,    j^m h_n a^k.
```
Use ω individuals with identity shifts. A raw table of relational type assigns an arbitrary set of local argument tuples to each normal form, using all already constructed lower domains. Identify two tables agreeing in whole rows on a broad tree of unreduced words, with the empty word retained. Equivalently require agreement on every unindexed row and for each m on a large set of n simultaneously for all k. For necessity take the mandatory prefix j^m and all mandatory a-suffixes. For sufficiency keep the words all of whose prefixes satisfy the stated index restrictions. Appending j drops the last a or drops the indexed arrow and increments m (or just increments m). Appending a preserves all restrictions. Appending h_i either has no effect or requires i to meet the one restriction at m.

Terms are evaluated as in the cited raw-table argument. Shift a representative by prefixing the word of observation. At a retained word two equivalent representatives agreeing on the tree have identical shifted classes by taking the subtree. A common tree for finitely many free parameters therefore suffices, including in an abstraction whose row is taken over every local bound tuple. Application takes sections at shifted arguments and logical constants use their current clauses. All data respect reduction by composition, and shifting a computed table gives a representative of the computation on shifted parameters by induction on terms. This yields substitution and the conversions. Current subsets are arbitrary, giving Leibniz separation. H-equivalence on all assignments gives identical rows, so Logical Equivalence holds. Take uniform signature names, zero and top. This verifies C. Necessity tests truth on a broad tree. Finiteness is ordinary finiteness by the inductive set of standard Frege iterates and the finite deletion calculation with unrestricted current graphs.

### Finiteness and its failure

Suppose F is inextensible with infinite current field D. Its shift G at a is weakly inextensible. Write E for the current extension of G. Then j[E] contains D. Otherwise use the tester full except for omitting one missed tuple on the reduced row j. It necessarily accepts each member of E, since any word reducing to j transports the tuple just by j. But G has row D at j.

Choose distinct x_n in D. Use the tester full except at each reduced h_n, where it omits every tuple returning under j to x_n. Each fixed tuple y necessarily passes. Indeed at these rows its image always has return jy by h_n j = j, so at worst one index has to be excluded. This is permitted by the broad tree criterion. Yet every such row of G is E by a h_n = a, so inclusion fails. This contradicts weak inextensibility. Thus Finite Inextensibility holds.

For failure of Finite Weak Rigidity take the infinite set of propositions p_i supported just on the unindexed row a^i, one for each natural i. On any reduced word w give F the row of their direct images there. These images are well defined even individually at exceptional indexed words using the indicated representatives. They are all bottom as soon as the normal form starts with j or h_n, because no continuation of that form can reduce to a pure power of a. Weak persistence follows by construction. If a test necessarily accepts each p_i, it covers their images on all unindexed words, since these words are mandatory. At indexed words all images are the same bottom, so the broad tree for just p_0 suffices there. This proves weak inextensibility and hence weak rigidity.

### Other signs

A scalar supported only at the identity gives Actuality. Likewise any relation with a prescribed current field and every other row empty is weakly inextensible, since the identity row is mandatory. Current propositions include infinitely many distinct p_i. All pure and named closed truths are necessary, since every observed assignment is in the same model with unchanged constants. This gives the necessary versions and Converse Witnessed Possibility.

For .3 any two words are forward comparable. Cancel any trailing a's with j. At unequal m use further j's to reach the higher layer, where one may append any desired suffix. At equal m one can reach any indexed row from either base by appending its index and then the specified a's. To use this comparison on broad trees, suppose a settled p with false q and a settled q with false p are both possible. Choose a word of the first kind, possible since truth of the opposite everywhere would give necessity. To handle exceptional indices, for each m and each of the two tests discard the indices where the test occurs for some k if that set is small. The broad tree criterion still supplies witnesses for each test among the remaining words. Compare those witnesses as above, reversing roles if required. If the target is indexed, there is a large set of admissible indices, each with some k witnessing the target test. The broad tree for the settled truth at the earlier word accepts one such index at the required prefix and all subsequent a's. This contradicts falsity at the target. This proves .3.

## Adding the arithmetic and analytical hypotheses to the finite-bound tests

Use two versions of the *split entrances* and two versions of the existing [Cohen stars](three-point-stars-cohen.html). The first family has an infinite weakly rigid field but no infinite inextensible field. For the second exchange these two properties.

### Common interpretation

Use [Cohen classes on profiles](cohen-classes-on-priority-profiles.html), with the same transitive ground M, partition forcing, supported Boolean values B and generic H. All constructions of tables, sequences, and trees are in M and every table of Boolean-valued rows has one countable label support. The action fixes all individuals and arrow symbols. In the split construction keep the free ultrafilter in M, with broad equality imposed on whole B-valued rows in M. For the stars keep the published construction.

The exit options are as follows.

* A finite exit T is the one-individual full extensional hierarchy with no other arrows.
* An infinite exit K uses the same ground and Cohen classes. Use ω individuals and all countably supported B-valued functions on local argument tuples as relations, with literal equality. Terms use the current Boolean rule alone. This is the same interpretation with the trivial word monoid. At K the universal individual field is rigid. If all individuals necessarily pass a test, each test value is one, so the universal inclusion is top. This works at all generics, giving necessary weak inextensibility. Persistence is automatic. The extension is infinite.

For either exit attach its whole entity as an independent component to every relational source table, keeping it unchanged by source shifts. Individuals go to a fixed point there. Choose that point as denotation of all individual constants, top for relation names. Agreement requires equality at the exits too. Each source table uses one common support including the additional components. This is precisely the extension rule in [Two exits](cohen-priority-two-ordinary-frames.html).

For clarity, in the split model every source computation at a word uses the Boolean current clause on the shifted parameters and at an exit the whole exit value of the term on the projected parameters. All bound arguments range over the target domains. The usual union of the parameter supports suffices since every clause is equivariant, including joins taken over the full ground domains in the completion. The word calculations respect reduction because the shifted parameters do. Equality on a common broad tree suffices for all bound tuples simultaneously. Thus the substitution and conversion checks in the split entrance construction are unchanged. Genericity implements quantification, while literal equality of classes is crisp by singleton tests. Evaluating over all generics gives equality of every row of H-equivalent formulas, since any nonzero difference is seen somewhere. This verifies C. A box requires Boolean one on a broad tree as well as top at all exits.

All infinite sites admit arbitrary countably supported current Boolean functions as constant tables, with exits set to defaults. Thus the [exclusion of real structures](cohen-classes-on-priority-profiles.html#no-real-number-structure) applies. The parameters of a proposed structure have one countable ground support. The Boolean incidence tables of the ordinary successor iterates have this same support, so their union excludes nonstandard numbers. Any permutation fixing the support and preserving the generic fixes all numbers and then all real codes by extensionality. Moving the private support of a code to fresh twins in the same classes and intersecting supports gives the original common support for that code. Thus all traces lie in the restricted extension on the original support. The Cohen real of a new class is missing, although its incidence table supplies an admitted property of the numbers. T excludes real structures by finiteness. This proves necessary absence of real structures, hence both Analytic Necessitisms.

The ordinary Frege iterates form an admitted inductive field by the supported-current-function rule. Counting is ordinary by the finite deletion test. At T every fixed type is finite, so every instance of the necessary Peano antecedent for Arithmetic Necessitism fails back at the source when T is attached.

### Split entrances, with no exit or just T

Let F be inextensible. If F has infinite current extension, in the ground choose distinct tuples x_n of **nonzero** Boolean value at the identity. The transport G by a is weakly inextensible at every generic by the box on F. For every x_n its j-fibre has some tuple y of nonzero current G-value. Otherwise the tester omitting x_n just at j with full exit components necessarily accepts every current G-member but fails inclusion at j, since G there has F's identity row. The tester at h_n omitting the j-fibre of x_n has a common countable support by ground countable union. Keep it full everywhere else including T. The calculation of the split entrance construction gives necessary acceptance of every tuple, but at each h_n there is a nonzero entry of G removed, contradicting weak inextensibility. Thus Finite Inextensibility holds for every generic. It also holds at T, so holds necessarily.

Use the same crisp scalars p_i and direct-image field as in the split entrance construction. If T is present take all p_i bottom there and the field at T to be the singleton of bottom. The original proof of weak rigidity works verbatim, reading required test values as Boolean one. These are infinite fields. At either source both actual Infinity axioms hold.

Without exits the closed signature sentences are constant across words and their current Boolean values are zero or one by locality with empty support. This gives Converse Witnessed Possibility and the two necessary infinities. The .3 comparison in the split entrance construction works too. A settled p at a word is crisp, and a failure of q means an entry different from one. If the two .3 tests both failed, the two witnesses selected after discarding small sets of indexed rows would have these respective settled and failure properties. Comparability forces the other failed bit to be one. No joint generic for the two failures is required. Thus necessary .3 holds without exits.

### Stars, with T alone or both T and K

The local finite weak rigidity proof of [Cohen stars](three-point-stars-cohen.html) stays valid. Every ordinary erasure tester and every column omission gets top in every exit. Exterior tuples may differ on these components, but all source shifts preserve them. Thus erasures and the lower-priority comparison of whole residuals still work. A ground sequence of tuples of nonzero value has a common countable label support also on the added coordinates. This yields local Finite Weak Rigidity at every generic, hence necessarily with T alone. With K as well necessary Finite Rigidity fails by the infinite rigid field there.

The isolated individuals give the same infinite inextensible field. Give it bottom at every exit, so all inclusion tests there pass automatically. At source rows the proof by changing the image of one sufficiently late isolated point still uses only necessary acceptance on the ordinary rows. This proves weak inextensibility at every generic, and the source value is fixed by every ordinary shift, while at the exits it is bottom. Thus it is inextensible.

### One further use of the exits

For veto-priority use instead the ordinary [Cohen priority source](cohen-classes-on-priority-profiles.html#the-omission-test) with natural-number individuals fixed by the priority letters. There are no stars or ordinary maps on individuals. Attach both T and K. Exactly as in the two-exit version of the cited proof, the stack tester uses top on the exit coordinates. The diagonal picks tuples with nonzero current entry, and the priority return remembers the whole tuple including the extra coordinates. Thus Finite Weak Inextensibility holds at the source. It implies Finite Inextensibility. Finite Rigidity fails at K. The common no-real and arithmetic calculations apply unchanged.

At all the infinite sites, when a numerical Peano guard holds, the numbers are the distinct ordinary successor iterates. The arithmetic recursions are the usual ones. Their graphs on these iterates are admitted current functions, by the countable ground union of their incidences. Thus each arithmetical sentence has its ordinary truth value whenever guarded, also in the computation of the box, at every generic and every row. At T all the guards fail. This gives Necessity of Arithmetic. T also refutes necessary Potential Infinity at t.

For priority-cohen-large omit T. All individuals still have their ordinary domain at each site, giving necessary Infinity of individuals. The K refutation of necessary Finite Rigidity and the common no-real and source omission arguments are unchanged.
