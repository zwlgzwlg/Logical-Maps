# A split entrance to a site with symmetric classes

Use the common return of [invariant return](invariant-return.html) with the class symmetries of [symmetric infinite classes](symmetric-infinite-classes.html). The two versions differ only in the ordinary moves allowed at the stage. Both admit whole choices at the root but no transversal at the stage. For unrestricted moves we also prove Inextensible Comprehension and Boolean Completeness throughout. With invertible moves we obtain Vicinity throughout.

## Two sites

Work in ZFC. At R use just one individual 0. At V take 0 and infinitely many countably infinite blocks of additional individuals. Let G be the full group fixing 0 and permuting the blocks, including arbitrary permutations within each block. The ordinary moves at V are either all functions fixing 0 or just the permutations fixing 0. The designated symmetries are the same in both versions. Use composition in travel order, writing gh for h followed by g. Support S means pointwise fixation by the subgroup fixing the finite individual set S. The root R is acted on trivially. On individuals let entrance H send 0 to 0 and return J be constant.

By induction on type a relation at R is a pair (A,B) of arbitrary current extension and G-invariant extension on the entire V tuple domain. A relation at V is a pair (P,a) with a an arbitrary whole R relation of the same type. The table P assigns an extension to each ordinary move h. It has a finite pin S (agreement on S gives identical rows) and P(πh)=π[P(h)] for π in G. The order tests componentwise inclusion, on the return component using the full R order. Ordinary transport by h replaces P(g) by P(gh), leaving a alone. The G action is this transport on invertible block-preserving moves. The pin goes to h[S]. A V entity is supported by any pin since transported whole tables agree whenever the moves agree there. Current extensions use the row at identity. All supported extensions E occur. With support S use the row π[E] if h agrees with some π on S, otherwise the empty row. The choice of π does not matter.

On relations H(A,B) has constant table B and return component (A,B). Put J(P,a)=a. Thus JH is identity, ordinary moves fix H-images and leave J unchanged. This also holds on individuals. Constants can be 0 and top.

Current term rules are equivariant under G by induction. At R compute also the V extension on H of the parameters, invariant because these parameters are fixed. At V take the ordinary rows by evaluating at transported parameters, taking all local arguments at a binder. They have the common parameter pin because agreeing there transports whole parameters identically. Target equivariance follows from equivariance of the current rule, including quantification over the full domains permuted by G. Take the R coordinate by computing on J of the parameters. Composition and the three identities give commutation with transport, hence substitution and the conversions. Current singletons are supported and equality is literal. These clauses give H and by agreement on all assignments the rule of Logical Equivalence, giving C. A box at R tests R and the entrance. At V it tests all ordinary moves and the full R box after return.

## Joins at both sites with all functions

At R take unions in each factor. At V let a current family of relations have support S, adding 0 to S. Take the R join of all its return components. For the ordinary component put

$$
Q(h)=\bigcup\{P(g):(P,a)\text{ belongs to the family and }g\text{ agrees with }h\text{ on }S\}.
$$

This has pin S and is target equivariant by left multiplication by permutations. It is an upper bound. If an upper bound has table L with pin T containing S, fix any contributor P(g) with pin D for P. Choose π fixing S and moving D outside S off T, using infinitely many points in each block. The family still contains the transport of (P,a) by π. Choose a move k agreeing with h on T and satisfying kπ=g on D. These requirements agree on overlaps and can be filled by zero elsewhere. Then

$$
P(g)=P(k\pi)\subseteq L(k)=L(h).
$$

This verifies leastness, also at nullary types. Complement gives meets. Hence Boolean Completeness holds necessarily.

## Inextensible spellings with all functions

The [class-symmetry construction](symmetric-infinite-classes.html) works with a fixed point and an independent return. We give the details, which also apply [without a return](dense-pivot-cuts-with-class-labels.html#an-invariant-entrance-without-return). At R take the current field and its direct image at the entrance. At every subsequent arrow this has the exact image prescribed by composition, so this spelling is rigid.

At V let $B$ be the current tuple set to be spelled and $P$ a finite support including zero. If $f$ agrees on $P$ with a symmetry $g$, take the row $g[B]$. Otherwise take all $ua$ with $a\in B$ and $u|_P=f|_P$. Use empty return data if present. These rows are independent of the choice of $g$, pinned and equivariant. The identity row is $B$.

Fix an ordinary prefix $h$. Every contribution at $kh$ has the form $ua$ with $u|_P=kh|_P$. Let a tester pinned by $Q$ necessarily accept the $h$ row. Include zero in $Q$. Take a pin $L$ of $a$ containing $P$. Choose $i$ agreeing with $h$ on $P$, sending $L\setminus P$ injectively off $Q\cup h[P]$. If $h$ agrees on $P$ with a symmetry use such a symmetry for $i$, moving the extra points in their infinite classes before applying it. Otherwise arbitrary functions suffice. In both cases $ia$ belongs to the $h$ row.

Take $j$ agreeing with $k$ on $Q\cup h[P]$ and satisfying $ji=u$ on $L$. The prescriptions agree on the overlap, fix zero and extend by zero elsewhere. The tester accepts $j(ia)=ua$ at $j$, hence at $k$. This proves inclusion at all ordinary continuations. After return the proposed relation is empty. Thus the spelling is weakly inextensible after every arrow.

## Root choices

A serial relation with relational outputs at R admits a selection X↦Y_X of whole entities externally. Build the operation using their current sections. At entrance input b give it section B of the selected output Y_{Jb}. This is a jointly invariant extension by Jπ=J and invariance of each B. On applying it to X the sections give exactly Y_X since JH is identity. This is Functional Choice. For Gallin Extensional Comprehension use B the inverse image under J of A. Both signs persist on all transported tuples. Distinct root pairs remain distinct by JH, and every root possibility remains possible at entrance by return, proving modal 5. The root scalar with only its current bit true is a strong atom. Its image has empty ordinary part and the same root atom on return.

## Failure at V

Suppose an admitted field selects one actual predicate per unary extension on individuals. Choose a block D disjoint from the finite support S of this field. D is a supported extension, using any one of its elements. Its selected name must be fixed by each within-block permutation of D. Move the part in D of a finite pin to a disjoint subset of D. This gives a second pin of the same name. The intersection of two pins pins the table. For arbitrary functions combine restrictions directly, including 0 in both pins. For permutations agreeing on the intersection, first move the remaining images of one pin to fresh points, holding the other pin fixed. Use the fresh images while changing the second pin and then set the first pin as desired. Each finite partial injection so prescribed extends to a permutation fixing 0. Return coordinates never change on these moves. Hence the name has a pin missing D. Swapping D with a block outside this pin fixes the name and changes its extension, impossible.

Transversal Choice already fails on the partition by blocks together with the singleton. There can be no supported choice from a fresh infinite block. For Relational Choice ask for an individual from each nonempty literal individual predicate, allowing any output on the empty predicates. The literal disjunction of two singleton predicates from fresh individuals in one block is fixed by their swap, whereas either choice moves.

With **permutations**, use the scalar true on ordinary loops and false on returns and resets. At any loop recover any present truth by inversion. This witnesses Vicinity at V, and the current-only bit witnesses it at R, proving necessary Vicinity.

With **all functions**, a true scalar at V has finite pin S. Erasing a fresh point x to 0 preserves its truth. But the scalar testing h(x)≠0, with empty return, was true and becomes permanently false. Thus there is no vicinity. A scalar with full ordinary component and empty return has no atom below it, since any nonempty ordinary table can be split by h(x)≠0 off its pin. These failures refute the necessary versions at R.

### A common return over symmetric classes

Keep HJ distinct from the ordinary constant map. For Rigid Comprehension take B equal to the H-image of A. It is invariant and gives exact direct images throughout by HJH=H and ordinary fixation. For failure of Intensional Choice take the full root individual field and all nonzero individuals at the entrance. No invariant singleton among them exists.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.

The permutation case and the extension of the inextensibility argument to a return were supplied by GPT-6.3 Astra (OpenAI) in New R-to-T, prompted by Daniel Kodsi, 25 December 2026.
