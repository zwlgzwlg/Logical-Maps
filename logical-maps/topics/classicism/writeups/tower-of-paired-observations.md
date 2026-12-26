# Paired observations and restoration of Barcan

At S, Strong Atomicity and Weakly Rigid Power hold necessarily, but Barcan fails at the type of propositions. At its predecessor R, Strong Atomicity still holds necessarily and Barcan holds at every type.

## Common comparison argument

The same argument applies to the tower at S below, [continuous trees over a Cantor set](paired-cantor.html) and [internal trees with a shared return](paired-ultra.html). It does not apply to the additional predecessor R of the first tower. There the independent copies have no higher comparison tests.

Let $E$ be the current tuples of a weakly rigid $F$. At each isolated comparison exit one can keep all independent rows full except for deleting a single tuple at that exit. Its occurrences in larger trees read exactly the edited row. Thus the current row there is the exact image of $E$. Persistence gives inclusion of that image, and any extra tuple would fail the deletion test despite its necessarily accepting every original member.

Pair an isolated comparison with child projections $(u,v)$ with an isolated test having two identical projections. Suppose their rows in $F$ agree. Every projected tuple in the second row has equal children, so
$$
                  u(e)=v(e)\qquad(e\in E).
$$
This is equality of whole child values. On each fixed level all but finitely many pairs have equal rows. For convergent sequences both rows settle to the same limit. In the compact metric setting the pairs get arbitrarily close and the continuous row map has discrete target. Thus one finite exceptional set works for all $e\in E$ and every subfamily. In the sequences this compares each late projection with the limit. In the compact version these comparisons propagate down a tree of clopen partitions.

Call a relation *exact* if its row along each arrow $h$ is the direct image $h[E]$. Exact images persist by composition and suffice for rigidity, since any tester necessarily accepting the current members contains every such image. For ordinary rows uniformity will make the prescription $h[B]$ admissible for every $B\subseteq E$. Use $B=E$ as a tester. This gives equality at *all* rows, by weak inextensibility and persistence. Apply the same reasoning or unrestricted omission tests at all lower sites. A weakly rigid subrelation at $h$ with current extension $C\subseteq h[E]$ now lifts using
$$
                     B=\{e\in E:h(e)\in C\}.
$$
The lift transports to the required subrelation since both are exact there. Conversely all current subrelations persist. This proves exactness of the weakly rigid power, including for the empty tuple. For internal rows the same comparisons apply, but **only the required inverse images** need be lifted. The joint observations in the internal construction make their projections internal, and a separate finiteness argument handles the common return.

At the designated source in all versions a single entry on an isolated independent row is strong if it can occur at most once in each projected tree. One checks this by following the unique possible child leading to an added point. In a joint diagram one counts independent vertices, even if repeated on unfolding. The details for the extra current rows and the shared return are given in each construction.

## Observations

Let H₀ be terminal. Recursively Hⱼ₊₁ has two arrows to Hⱼ, with all continuations and no identifications. Thus its observations form a finite binary tree.

Put I = ℕ ∪ {∞}, with ℕ starting at zero. A site S has exits sⱼᵢ to Hⱼ for every j and i ∈ I. Identify the two child composites of sⱼ₊₁,ᵢ with the level-j exits whose indices are given by

$\infty\mapsto(\infty,\infty),\quad 2n\mapsto(n,\infty),\quad 2n+1\mapsto(\infty,\infty)$.

These are the only identifications, apart from those required by composition. In particular, the two exits of a pair remain distinct observations even though one has repeated children. The important feature is that every level has its own paired tests at the next level.

Finally R has an arrow b to S with all its composites. For each j,i add arrows aⱼᵢₖ to Hⱼ, k ∈ ℕ, with mutually independent full binary subtrees, disjoint from the composites through b. Include identities throughout.

## Interpretation and closure

Use singleton individuals. Inductively on argument types, a relational object has a row at each observation, a set of tuples of the target site's argument domains. For propositions this is a bit. Transport is restriction along composition.

At H sites all rows are unrestricted. At S allow an arbitrary current row and independent rows at the exits, subject only to this condition: for each j the rows at sⱼₙ equal the row at sⱼ∞ for all sufficiently large n. Child rows are the designated lower-level rows. Consequently, for each object x and fixed j, the entire Hⱼ objects sⱼₙx eventually equal sⱼ∞x. This follows by induction on j from the child equations: a finite exceptional set downstairs gives only finitely many exceptional even indices upstairs.

An R object consists of an arbitrary current row, an arbitrary S object bx, and Hⱼ objects aⱼᵢₖx satisfying, for each fixed j,i,

$a_{jik}x=s_{ji}(bx)$ for all sufficiently large $k$.

This is equality of whole objects. No uniform bound over j,i is required. Interpret relational names by top and individual names by the singleton.

Use classical rowwise operations, quantification over the local domains, and abstraction by tabulating at each observation over all its local tuples with the transported parameters. These operations commute with transport: at a composite the parameters and the target domains are the same whichever presentation is used. For closure at S, finitely many parameter images eventually agree as whole objects at each fixed level, so term evaluation agrees there, including the entire current extension of an abstraction over all local tuples. The same argument at R gives agreement of whole term values at the approximating copies. Thus neither restriction removes any required abstraction. The usual table verification gives substitution, beta, eta and H. Arbitrary current separating predicates are admitted at every site (other rows can be full), so Leibniz identity is literal identity, not current coextension. H-equivalent abstractions have identical rows at every observation, giving C. In particular necessity tests every observation, and necessary inclusion is rowwise inclusion throughout.

## Necessary Strong Atomicity

At H sites single tuple entries at single observations are strong atoms: their residuals are bottom or single entries. At S use single entries at the current observation or at one finite-index exit, leaving all other independent rows empty. These are admitted. In any H subtree projected from S, at each lower level at most one path reaches a finite index: an infinite-index vertex has only infinite-index descendants, and a finite-index vertex has at most one finite-index child. Consequently every residual of such a singleton is bottom or a single entry. This establishes the boxed decision condition against every local relation. Every nonzero S object contains one of these singletons, since a nonempty infinite-index row repeats at finite indices.

At R use single entries at R current, S current, or any observation in an independent added subtree. These are admitted, including the S-current singleton with all exits empty. Again every residual is bottom or a single entry. Every nonzero object contains one: a nonempty exit through S repeats in an added copy by the whole-object convergence requirement. This proves Strong Atomicity at every relational type at every site.

## Weakly Rigid Power at S and its successors

At each H site unrestricted tables give exactness by single omissions and admit every direct-image prescription. At S use the common argument with the paired tests $2n,2n+1$ at level $j+1$. At each $j$ one obtains $s_{jn}(e)=s_{j\infty}(e)$ for all current tuples $e$ simultaneously outside finitely many $n$. Thus for every subset of these tuples the direct-image rows converge, and child compatibility follows by composition. This proves the assertion at S and its successors.

## Other common signs for the ordinary trees

For S, R and all lower sites, the current-only truth vanishes on every proper move. Any current extension confined to the current row is inextensible, since on all proper moves it is empty. For Modal Well-Ordering fix a well-order of each site's local domain and use it as the row at every occurrence of that site. The whole projected orders are constant across all copies of a given tree, so convergence holds. The same proofs apply to the Cantor construction: the order at the shift site repeats unchanged at all times, and current-only copies there vanish on the positive shifts. The internal-return version uses different hypotheses.

## Failure and restoration of Barcan

At the exit s₁,₁ both children are s₀∞. Choose an H₁ scalar y with unequal child bits. No S scalar projects to y there. The S predicate full except for omitting y at that exit's current row is admitted by a single finite-index edit. It necessarily accepts every S scalar but fails universally at that exit. Thus Barcan at t fails at S.

At R, however, b is surjective at every type: extend any S object using its prescribed images on all copies. Every aⱼᵢₖ is likewise surjective, since one whole independent subtree can be edited freely. Its continuations are surjective by fullness of the H tables.

Suppose an R predicate X necessarily accepts every current argument. At every surjective observation its row must be full. For each composite through S ending at sⱼᵢ, the transported predicate sⱼᵢ(bX) equals aⱼᵢₖX for sufficiently large k. Hence its current row too is full, even where argument transport through S is not surjective. These exhaust the observations. Thus Barcan holds at R at every type. Nevertheless necessary Barcan at t fails there because b reaches S. Both counterexamples are therefore realized simultaneously in this one interpretation.

Tower and predecessor by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. Common comparison argument adapted by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, from the three constructions of 24 December 2026.
