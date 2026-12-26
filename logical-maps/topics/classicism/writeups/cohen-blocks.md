# Boolean completeness and a change of analysis without atoms

Use the ground of [Cohen returns and countable joins](cohen-returns-and-countable-joins.html), the transitive collapse M of a countable elementary substructure of a sufficiently large regular H of L. Use Cohen forcing adding ℵ₂ reals as computed in M. At a lower site work in M[G]. The finite-pin join calculation is related to [the return example](symmetric-class-return.html). No return is used.

## The two sites

Take an auxiliary set D of natural numbers. At each site the ordinary moves are all maps D→D in its universe, with gh meaning first h then g. Use all permutations as symmetries. There is an exit for each generic G and each map f in M[G]. The exit goes from the ground site to that lower site. Compose with ordinary moves by function composition. Individuals are the natural numbers with identity transports, independent of D. Interpret names by zero or top.

At the lower site take, inductively at each relation type, the tables P of current extensions on all argument tuples at each ordinary move h, subject to a finite pin and

$$
P(\pi h)=\pi[P(h)]\quad\text{for every permutation }\pi.
$$

A pin S means agreement of h on S determines the row. Transport by h gives the residual table g ↦ P(gh), pinned by h[S]. The action on arguments is the already defined transport. Work internally to M[G].

At the ground site take a table of exactly the same kind on ground moves, using the new ground argument domains. Add a name Q for the exit rows. In each extension Q assigns an extension on lower tuples to each f. It has the same finite pin as the ordinary table, enlarging pins as necessary, and the same equivariance for all lower permutations. Require Q fixed up to forced equality by the forcing automorphisms flipping arbitrary finite sets of Cohen bits. Identify names by forced equality. Quantify over these pairs in M. This is set-sized. As usual one may use names for subsets of the product of the lower maps with the lower argument domains. For a fixed name of that product use a name for each possible element in its domain with the Boolean coefficient of membership, which suffices to represent all subsets. At each type the lower sorts and action are defined without references to a generic filter, so their names are invariant up to forced equality. Choose representatives in M throughout.

Ordinary transport precomposes both tables. Transport at an exit f in G gives the lower table g ↦ Q_G(gf). It is pinned by f[S]. All compositions follow from composition of maps. At either site the pin supports the whole entity, since agreeing on it gives identical residuals. Every supported current set E occurs. For a support S give row π[E] when h agrees on S with a permutation π, otherwise the empty row. This is well defined and equivariant. At the upper site give this spelling blank exits.

## C

Each current rule is equivariant under permutations. For abstraction use the entire local argument domains at each row with the parameters transported along that move. The union of the finitely many parameter pins works even with all those arguments, since agreeing on it transports the whole parameters identically. At the exits these formulas define a name in M. Uniqueness of the computed table and invariance of the input names give invariance under the flips. This works also for the table of sections used for application. At each site the quantifiers are current and the permutations act bijectively on their domains. Ground quantifiers use the actual M domains, including all permitted names modulo forced equality. Singletons have supported extensions.

The term formulas commute with transport by composition, giving substitution and the conversions. Identity compares whole entities and the current rules give H. H equivalences therefore agree on every row and on every tuple, giving identical abstracts. For the exit coordinates use the forcing theorem and the availability of every M-generic. This proves C. In particular box tests all moves, including all generic exits upstairs.

## Joins and splitting

For any actual family take a finite support S. At an ordinary row h take the union of member rows over maps agreeing with h on S. At an exit f in G do exactly this with the exit rows of the same ground family and maps in M[G] agreeing with f on S. This defines a ground name since the family and system of names are in M. It is invariant because each member name is invariant. In each case the new table is equivariant on the target and pinned by S.

For leastness let L be any upper bound pinned by T containing S. For a contributor with pin A, move A outside S off T by a ground permutation π fixing S (locally use a permutation of the local universe). The moved contributor still belongs to the family. To verify an inclusion at h for a contribution at g agreeing on S, choose k agreeing with h on T and satisfying kπ=g on A. This finite interpolation works also on exits. The contributor row at g is the moved row at k and hence lies in L at h. This proves the join formula and, by complement, Boolean Completeness at every relation type throughout.

A nonzero relation has an occupied row. Split using the test that two fresh pin positions have equal images. Both possibilities preserve the old row by varying the map on just these positions. The test is admissible on ordinary rows and on exits, so every relation type is atomless throughout.

## Other signs

A scalar at fixed target depends only on the kernel partition on its finite pin, by permutation equivariance. Even on the exits its bit at a fixed partition is independent of G. Test it at one fixed ground map with that partition. A flip-invariant Boolean value of Cohen forcing is zero or one since any two conditions can be made compatible by a finite flip. For a true proposition take a true exit if possible, otherwise stay ordinary. Within the chosen region take a true occurrence with the coarsest possible kernel among reachable true occurrences, by minimizing the number of image points. The kernel can only coarsen, so loss is permanent there. In the ordinary-only case no subsequent exit can make it true. This proves Grz. At the lower site just omit exits. Constant maps settle any scalar on the lower site, with the same verdict at all constant exits and reachable from each move. This gives McKinsey and .2 throughout.

Both e and t are infinite. Use the distinct equality tests on pairs of fresh points for t. Standard numeral iterates count finite extensions by deletion and form an invariant inductive predicate. Real structures exist at et by coding numbers by individual singletons and subsets by constant ordinary tables with those extensions, blank on exits upstairs. Every such label is fixed by the group. All relations on these labels belonging to the local universe occur by the supported current set calculation. Conversely every admitted current relation is in that universe. Thus analysis on these structures is exactly local analysis. As in [Cohen returns and countable joins](cohen-returns-and-countable-joins.html), CH and the first-order analytical assertion that every real is constructible hold in M and fail in every M[G]. This refutes both necessities of analysis and Non-contingency of CH. The closed pure sentence asserting the existence of a real structure satisfying CH is true above and impossible after exit, refuting Pure B.

For the existential sentence this comparison applies to every lower real structure by the map's nonmodal categoricity theorem. Directly, a common pin of its parameters fixes each numeral by recursion. The standard orbit is therefore supported and induction exhausts the numbers. Extensionality fixes each real label under that same stabilizer. All relations from the local universe on these labels are supported as well, giving the local CH verdict.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.
