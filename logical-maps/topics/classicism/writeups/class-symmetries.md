# Maps of a partition

## Ordinary rows

Work in ZFC. Partition a set $D$ into equally large classes. Both their
size and number are infinite, greater than any pin. Write $G$ for the
automorphisms of the partition, allowing exchanges of classes. One may
adjoin a point $0$ outside the classes, fixed by all maps.

Take as ordinary loops permutations, surjections or all maps. Extra
indices such as a word or an integer multiply independently of the
maps. A second level may require a constant map. The group $G$ acts at
the identity index. For a relation use rows $P(f,i)$ on the full tuple
domain, including the empty tuple for scalars. Require
$$
 P(gf,i)=g[P(f,i)]\quad(g\in G)
$$
and that at fixed $i$ only $f$ on a small pin matters. One pin works
for all indices and the exit data. At a loop transport by precomposing
on the right. Thus a pin $N$ goes to $f[N]$. Any two maps agreeing
on the pin at the same index give identical **whole** transports,
by composing further. The individual action is either fixed or the map
itself, so individuals too have pins.

For an abstract evaluate the body at the transported parameters on
arbitrary local arguments. The union of parameter pins suffices by
whole agreement. The elements of $G$ preserve current application,
permute each bound domain, and reindex continuations bijectively by
composition. This proves the equivariance clause by term induction.
Application takes sections, composition gives substitution and conversion,
and a difference of ordinary tables is detected on some local tuple.
Each construction checks the exit clauses separately.

Any tuple set $U$ invariant under the pointwise stabilizer $G_N$ is a
current extension. At the identity index give it row $g[U]$ whenever
$f$ agrees with $g\in G$ on $N$. This is well defined. Give it empty
rows otherwise and bottom exit data. In particular, singleton tests
separate whole entities.

## Failure of Transversal

Fix $b$ in one class. For each $a\ne b$ in the partition use the scalar
$p_a$ testing whether $f(a),f(b)$ belong to a common class, empty
on exits. Permutations alone distinguish the tests. The automorphisms
fixing $b$ carry $p_a$ to $p_{ga}$. For each class $C$ away from $b$,
the set $U_C=\{p_a:a\in C\}$ is a current extension by the preceding
observation, pinning $b$ and one point of $C$.

Suppose a transversal has pin $N$, enlarged by $b$ and by the fixed
point if present. Choose $C$ disjoint from $N$. Its selected spelling
$Y$ is fixed as a whole by automorphisms fixing $N$ pointwise and $C$
setwise. Take a pin $S$ of $Y$ containing $N$. Move the extra points
within their classes off $S$, giving a second pin $S'$ of the same
object with $S\cap S'=N$. Indeed if $g$ fixes $Y$, then $gS$ pins
it since maps agreeing on $gS$ agree on $S$ after right composition
by $g$.

Choose another class $C'$ disjoint from $N$. A permutation $f$ can
fix $S$ pointwise while sending $S'\setminus N$ outside both classes,
since the pins are small. Let $g$ exchange $C,C'$ and fix all other
points. Then $f,gf$ agree on $S'$. Yet at the identity index the
row of $Y$ at $f$ is $U_C$ by the first pin, and the row at $gf$ is
$U_{C'}$ by equivariance. Thus Transversal fails on properties of
propositions. The proof uses neither a least pin nor amalgamation of
arbitrary maps.

## Exits on a countable partition

Use countably many countably infinite classes, finite pins, no extra
indices and fixed individuals. Write $R$ for the ordinary site and $M$ for its loop monoid. The two variants differ in the ordinary
loop monoid and the exit data.

## Permutation loops and a signature exit

Use permutations and the individuals of the [signature Possibility+ root](coalesced-definable-root-signature.html) K. Add an exit to K absorbing every root loop, with all its continuations. An exit datum is one independent K entity, unchanged by loops. Individual transport is identity and names have their required K projection with top root tables for relational names.

The K component of an abstract is the K abstract on projected parameters. Thus these values are admitted and term formation commutes with every transport. Differences in the K component are detected along a K continuation. Together with the current check above this gives the action model of C. Every eligible Possibility+ tuple is eligible at K and has its possibility witness there. The scalar true on the loops and false throughout K gives Vicinity. From every loop its inverse returns to the original truth of any true scalar.

## Surjective loops and returning sites

Use all surjections, one individual and top relation names. Use just the ordinary side of [Principal entrances with an ultrafilter return](principal-entrances-with-an-ultrafilter-return.html).

Take a fixed nonprincipal ultrafilter U on the positive integers. For a relation at R the exit data are arbitrary rows Q(u,w) of tuple sets at level |w|, for u in M and every finite word w of positive integers. As above the whole array has one finite pin in u. There is **no** postcomposition symmetry condition on Q. Only the current P row requires it. Write Q(w)=Q(1,w).

At a site of level l take a tree of tuple sets at words w with arguments of level l+|w|, and an independent tag. Identify trees agreeing on all rows of a prefix-closed tree containing the root and retaining U-many children at each retained node. At level zero a tag is an ultrapower class of whole R entities of that type. At positive level it is a whole entity one level lower. At each type first form R and the tree factors using lower argument domains, then the site domains by level. The entrance $h_w$ reads the tree v ↦ Q(wv). Its tag is the image by the preceding prefix, or the constant class of the root entity at the empty word. After loop u the entrance thus acts on u-transformed parameters. Rising at a site reads a child subtree and keeps the whole parent as tag. The rise uses representatives. Individual children are not arrows on the quotient.

Compute root abstracts at each exit row by their bodies on the corresponding entrance images of the transported parameters. This includes arbitrary fresh bound arguments and the whole-array pin follows from the pin on the outer parameters. At the sites use the same evaluation on shifted parameters in the tree, with the abstract on the returned parameters in the tag. At level zero use the ultrapower class of the R results on representatives of those parameters. This operation at the root has already been defined from the body at the preceding step of term induction. Changes of representatives leave a common broad tree on which whole shifted values agree, by agreement on the descendant subtrees and on the tags from all preceding prefixes. Thus the check is uniform over the bound variables. With the indicated entrance representatives, rising along v from $h_w$ gives $h_{wv}$. The tags agree by prefix induction, starting with the constant class. These checks give substitution, conversion and the identity clauses. H-equivalent bodies agree at arbitrary tuples on all rows and then on tags, giving Logical Equivalence. This verifies C as in the forecast construction. In particular root inclusion tests all P and Q rows, and site inclusion tests the tree on a broad subtree and the tag. For a level-zero tag this uses R inclusion on a U-large set. No intersection of U-large sets indexed by bound variables is used.

**Root Boolean Completeness.** Let L be the actual family of relations of any one type selected by a property with pin N. Thus L is invariant under the symmetries fixing N pointwise. For a join at u take the union of the rows of all X in L at all v agreeing with u on N, separately for P and every Q word. This table has pin N and P respects postcomposition by G. It bounds L. For minimality suppose Z bounds L and has pin B containing N. Given X in L and v as above, choose g in G fixing N and moving the pin of X outside N off B. Choose a surjection r agreeing with u on B and with rg agreeing with v on the pin of X. These prescriptions are compatible on the overlap and all finite prescriptions extend. The row of X at v equals the row of gX at r. As gX belongs to L this is contained in the row of Z at r, equal to its row at u. This proves minimality simultaneously for both kinds of rows, so complements give the required meets.

**Root finite bound.** Suppose F is inextensible, with infinitely many distinct current tuples $x_n$. At the empty-word site the current members of $h_\varepsilon F$ are all of the form $h_\varepsilon y$ for some root tuple y. Indeed take the root tester full except at $Q(u,\varepsilon)$, where for every u it accepts exactly the entire image of root tuples by $h_\varepsilon$. This tester necessarily accepts every root tuple at every loop and entrance, so the asserted inclusion follows by weak inextensibility.

At that site take the tester with full tree and return tag represented by root tests $Z_n$. Each test $Z_n$ has full exit rows. Its current row at u omits just $u x_n$ if u is injective on the union of the first n points of D and a pin of $x_n$, and is full otherwise. This table has a finite pin and the required postcomposition symmetry. For every fixed y, for all sufficiently large n, $Z_n$ necessarily accepts y. Indeed the first n points then include a pin of y and y differs from $x_n$. Under the injectivity guard u acts on both tuples exactly as a single permutation, hence cannot identify them. This guard is needed since arbitrary surjections can identify tuples.

Consequently the site tester necessarily accepts every current member of $h_\varepsilon F$ by the constant return of each $h_\varepsilon y$. But its tag does not contain the returned F since the identity row at every n omits $x_n$. This contradicts weak inextensibility at that site. The extension must be finite. The distinction between the two comparisons matters here. A root row at a specified word is compulsory, even though the children in the corresponding site tree are compared only on a large set.

**Finite bound throughout.** At the sites use the child test of the forecast construction. For an inextensible relation with current extension E, at U-many children n the shifted relation is weakly inextensible. Each such child's current extension projects by parent tags onto at least E. Otherwise use there a tester with full tree and parent tag omitting a missed tuple in the parent's current row, full elsewhere. Each child member necessarily passes, but inclusion fails on return. For infinite E choose a child tuple $y_n$ at each good n with their parent projections distinct. At the parent take the tester full except for omitting $y_n$ at those one-letter words, with full tag. Every fixed tuple passes necessarily since a rise remembers its parent, so it can meet this omission at most once. Yet inclusion fails on every broad tree. This excludes infinite inextensible extensions at every level. Ordinary finite extensions are Frege finite by finite adjunction. The root bound and all level bounds give necessary Finite Inextensibility by the row and tag clauses, hence also necessary Finite Rigidity.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 26 December 2026.
