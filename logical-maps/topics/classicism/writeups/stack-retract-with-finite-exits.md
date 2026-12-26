# A stack retract with finite exits

The stack makes every inextensible extension finite. At its retract there is an infinite weakly rigid extension, and the finite exits make the boxed arithmetic guard fail.

Use sites A and B and countably many terminal sites $E_n$. Individuals are a fixed singleton everywhere. Each terminal has the full extensional hierarchy on that singleton, with no further transitions except identity. All its types are finite.

## Stack

At B use the words and broad trees of [the ultrafilter stack](ultrafilter-stack.html), without the ordinary moves. Explicitly, fix a free ultrafilter U on ω. Words in $R,H_i$ reduce by cancelling adjacent $H_iR$. The unique reduced forms are strings of returns followed by strings of entrances. A broad tree of unreduced words contains the empty word ε, is prefix closed, and retains at every node the R-child and a U-large set of entrance children. Finite intersections and continuations at retained nodes are broad.

## Domains

Induct on types, writing rows for subsets of the relevant local tuple domain (bits for propositions). An A-relation a consists of an arbitrary A-row, an arbitrary B-row, and a sequence of terminal values, one at each $E_n$. A raw B-relation P consists, at each word w, of a B-row $D_w$ and an A-value $a_w$ of this same relation type, with all $a_w$ having the same terminal sequence. The data depend only on the reduced word. Identify raw tables agreeing in both components on some broad tree. There is no circularity: construct the A-domain first at each relation type, since its rows use only lower argument types. Use all the indicated data, without definability restrictions.

Write h:A→B for the constant table with B-row the B-row of a and A-component a everywhere. Write r:B→A for extraction of $a_\varepsilon$. Thus rh=1. The terminal projections are the specified tags. On individuals all maps are the unique maps. The current B-row is $D_\varepsilon$. Raw shifting by w uses the data at wv for subsequent v. Return j, shifting by R, is well defined on classes. Entrance shifts use representatives, but returning from any such entrance recovers the original class. Representatives agreeing on a broad tree have equal shifted classes at each retained word, by continuations. On h-images all word shifts are constant.

## Interpretation of C

Use whole-value identity, ordinary local quantification and classical truth. At A an abstract has its current row calculated on the A-assignment, its B-row calculated on the h-assignment, and terminal tags calculated on the projected assignments. At B choose representatives for the parameters. At word w the abstract's B-row is calculated on their shifted classes, and its A-component is the abstract evaluated on their extracted A-components at w. Terminal consistency follows from the fixed parameter tags. At terminals use ordinary extensional abstraction. Application takes sections with arguments transported by these same rules. These are simultaneous structural clauses on terms: in particular for abstraction the body is evaluated with fresh arguments ranging over the entire corresponding local domains.

Here are the compatibility checks. The computed B-table respects reduction, and changing parameter representatives leaves both components unchanged on a common broad tree, uniformly in fresh arguments. Extraction commutes with terms by the A-component clause. The map h commutes because its shift is constant and rh=1. Terminal projection commutes by the tag clause. Raw word shifts of computed representatives commute with term evaluation by associativity of concatenation: for sections the argument at wv is the twice-shifted argument, and for abstractions the body assignments coincide there. This gives substitution using computed representatives, beta by sectioning and eta by reconstruction of all rows and components. Whole values are separated by admitted current singleton predicates. Classical local truth and conversion give H; H-equivalent formulas agree on all the indicated assignments, including all fresh arguments, so their abstracts have identical components, giving C as in the stack construction.

Consequently necessity at A tests current truth, truth on the h-assignment at B and all terminal truths. At B it tests, on some broad tree, truth on the shifted B-assignments and necessity at A on the extracted assignments. These are exactly the equality-to-top tests. Necessary inclusion tests the corresponding whole rows. In particular these descriptions account for the trips back through A, not just the local B-rows.

## Finiteness at B

Use the [first-entrance omission argument](return-series-forecasts.html#the-two-finite-bounds). At B deletion on return means omitting a tuple in the row at reduced R. A failure at any such word reads precisely the return of the tested tuple. For independent first-entrance deletions edit the rows at reduced $H_i$. Any failure on such a word forces the tested tuple to equal the return of the deleted one. To avoid a negligible set of these indices, forbid its letters everywhere in the raw tree. This is a broad tree and works even through cancellations. Neither tester alters its A-components or terminal tags. These checks give Finite Inextensibility at B.

## Finiteness at A

If a is inextensible at A, h(a) is inextensible at B. Indeed its word shifts are constant, its extracted value is a, and the necessary weak-inextensibility assertion at A supplies all the required tests. The B-row D of a is therefore finite. Every tuple in its A-row belongs to r[D]. Otherwise take an omitted tuple x and a B-tester full except that the A-component at words reducing to ε has current A-row missing x, with full B-row and full terminal tags. Each d in D necessarily passes: at the exceptional words its extracted tuple is r(d), not x, and all other tests are full. But h(a) is not below this tester, by extraction at ε. This contradicts its weak inextensibility. Thus the A-row is finite as well. Terminals are finite independently. This proves necessary Finite Inextensibility, hence also necessary Finite Rigidity and Finite Rigidity, at A.

## Infinite weak rigidity

The A-propositions form an infinite set S, already by variation of their terminal bits. Take a property F with A-row S, B-row h[S], and full terminal tags. It is weakly persistent at A. If X necessarily accepts each current member separately, its A-row contains S, its B-row contains h[S], and its terminal rows are full because the individual terminal projections of S are surjective. These are exactly F≤X. Thus F is weakly rigid at A.

External finite extensions have Frege finite counts by successive deletion, also for tuple-haecceity codes. Conversely at every site the set of ordinary successor iterates of zero is an admitted current inductive field, since all local rows are available. Hence every Frege number is such an iterate, which counts only extensions of its ordinary finite size. In particular F is not finite.

Finally, at each terminal and each type σ of size d the numeral d+1 has empty extension, as does its successor, whereas d has an instance. Successor is not injective on the numbers there. Thus every boxed infinity antecedent at A fails, precisely the finite-exit guard of [recurrent priorities with finite exits](priority-exits.html). Arithmetic Necessitism holds schema-wide.
