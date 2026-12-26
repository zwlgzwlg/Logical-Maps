# Entrances and returns at paired stages

The three constructions use the same ordinary arrows and the same tests at stage 0. First vary the support of a predecessor. Finally leave out the predecessor and attach a returning tree to each stage. Work in ZFC.

Use the ordinary three-stage model of [paired sites with finitely many defective blocks](paired-terminal.html) before the terminal is added. In the first construction take natural numbers for individuals with identity transport, and in the other two take one individual. Keep the countable pins, finite-defect arrows and full pinned equivariant tables. Write $f_*$ for transport, also acting componentwise on tuples.

## The predecessor with movable support

Add R with its own copy of the auxiliary blocks of stage 0. Its only incoming arrow is its identity. The arrows R→i are indexed by *all* ordinary arrows 0→i, with their ordinary postcomposition. In particular the entrance indexed by the identity of 0 is not the identity of R. Let G be the block symmetry group of the copy of 0.

Individuals at R are again the natural numbers with identity transport. Recursively, a relation at R has an independent current field E on the R tuple domain and rows on the entrances. For some countable block pin N containing the source singletons require:

* E is invariant under G fixing N pointwise;
* the entrance rows depend only on destination and restriction to N, and are equivariant under target symmetries.

Take all such tables. The action of π∈G on a table sends E to π[E] and gives it entrance row F(fπ) at f. Individuals are fixed. This defines the action inductively at every type, and fixing a pin fixes the whole entity. Transport along an entrance uses F(gf) at every continuation g. Thus $f_*(\pi a)=(f\pi)_*a$. Propositions use the empty tuple convention.

These are admitted ordinary transports, pinned by the image of a source pin. Agreement of entrances on a parameter pin gives equality of its entire transports. At R term evaluation is equivariant for G: the action permutes the current domains bijectively and reindexes the entrances, with the displayed transport equation. Consequently an abstract's current field is supported by the union of the parameter pins. Its entrance rows satisfy both conditions by ordinary target equivariance and equality of transported parameters, including for quantification over whole target domains. Application and substitution commute with transport by composition. Current singletons are admitted using empty entrance rows. Thus the term, equality and conversion argument of the ordinary construction applies, with unrestricted identity evaluation replaced by supported current fields. Use zero and top for names. This gives C. None of the ordinary domains or their future evaluations changes.

## Rigid comprehension

For a supported current field E at R define $B_N$(E) to have current field E and entrance row

$B_N(E)(f)=\{t_*a:a\in E,\ t\text{ agrees with } f\text{ on }N\text{ and has the same destination}\}$.

This is admitted and persistent by composition. We verify the weak inextensibility test: any admitted tester Z necessarily accepting each current member must contain the table at every row.

Enlarge the tester pin T to contain N. Given a contributor $t_*a$ at f, take a common countable block pin U for the entire tuple a, containing N. Apply the amalgamation lemma of the ordinary construction, section ‘Amalgamation and Boolean Completeness’, to the underlying ordinary arrows f,t and pins N,T,U. It gives a symmetry π fixing N and an entrance b agreeing with f on T, with bπ agreeing with t on U. Indeed the common good image doublets of the two restrictions are matched by identifying their preimage doublets, keeping N fixed. Unmatched blocks of U go outside T. Only finitely many exceptional image blocks can cause defects. This is a single amalgamation for all tuple components. Since πa∈E,

$t_*a=b_*(\pi a)\in Z(b)=Z(f)$.

The identity test is immediate.

After any entrance h use the factorization lemma in the same source, section ‘Factorization and inextensibility’. For a contributor $t_*a$ at gh, take C containing N and a common pin of a, and P a pin of the intermediate tester. Since t agrees with gh on N, there are u agreeing with h on N and v agreeing with g on P with vu agreeing with t on C. Here u is read as an entrance. All underlying maps are precisely those of the lemma. Now $u_*a$ belongs to $B_N$(E)(h), and v carries it to $t_*a$. This proves the residual test. Hence $B_N$(E) is rigid.

Every weakly rigid F at R with pin N and field E equals $B_N$(E): weak persistence and pinning give $B_N$(E)≤F, and weak inextensibility gives the reverse. Thus R has Rigid Comprehension and every weakly rigid relation there is rigid. The latter coincidence already holds at ordinary stages by the source's rigidity calculation.

## Lifting whole target relations

We prove weak rigidity of the property W of being weakly rigid, at R and at every ordinary stage. Persistence follows from the coincidence just proved and persistence of rigidity. Let Z necessarily accept each current W-member. Given an arrow h to an ordinary stage and any weakly rigid X there, choose a split epimorphism j agreeing with h on a block pin of Z, by ‘Choice, splitting and surjective extensions’ of the ordinary construction. For R this means an entrance whose underlying ordinary map has section s.

Crucially $j_*$ is onto at every type even from R. For any target table y take the R table with empty current field and entrance rows y(ks) at k. It is pinned by the s-image of a pin of y, equivariant, and transports along j to y since js is the identity. Individuals cause no exception. From an ordinary source surjectivity follows directly by the section.

Let E′ be X's current field. Choose a target block pin D for X containing every defective image block of j and all target singletons, and put C=j⁻¹[D]. This is a countable block pin including the source singletons, and j is a block isomorphism on the complements. Put $A=(j_*)^{-1}[E']$ on source tuples.

At R, A is supported by C: for π fixing C, jπ=vj with v the symmetry conjugated on the complements and identity on D. Since v fixes X, it preserves E′. At an ordinary source A is even closed under endomaps fixing C, using the same equation with v defined off D by v(jx)=j(πx), and persistence of X. This is an allowed finite-defect map, as in the complement calculation of the source's ‘Rigidity and powers’ section. Thus $B_C$(A) is rigid by our R construction or the ordinary hull lemma respectively.

Its row at j is exactly E′. Surjectivity gives inclusion of E′. Conversely any k agreeing with j on C factors as vj, with v identity on D and defined by k on the uniquely invertible complement. This is an allowed arrow: collisions into D are already collisions of k with k[C]=D, hence exceptional only finitely often. Pinning gives $v_*X=X$, so persistence gives $v_*[E']\subseteq E'$. This proves the reverse inclusion. The j-transport of $B_C$(A) and X are therefore literally identical by mutual weak-inextensibility testing, not just currently coextensive. Consequently X∈Z(j)=Z(h). The identity at R is immediate. This proves the W test everywhere, at every relational type, including propositions.

The proposition true only at the identity of R witnesses Vanishing Actuality. The predecessor has Inextensible Comprehension by rigidity, as do the ordinary sites by [factorization on the paired sites](paired-terminal.html).

## One support for all incoming objects

Use just one entrance to stage 0, again followed by all ordinary continuations. Introduce free word loops at R. A relation at R gives for each finite word $w$ an arbitrary current row on R arguments and one stage-0 object $a_w$. Require **every** $a_w$, for all relations and words, to be pinned by the same countable set $B$ of whole blocks containing the singleton and infinitely many doublets of each coordinate. A word acts by prefixing. An exit after $w$ takes $a_w$ and then uses ordinary transport.

These profiles are closed under term evaluation. The current word rows are unrestricted and stage-0 evaluation on $B$-pinned parameters gives a $B$-pinned object by the ordinary term calculation, including quantification over all local arguments. The checks of transport, conversion and separation above now use word shifts and disjoint entrance components. In particular the current-only singleton at the empty word is available.

For a current field $E$ take its exact images at each word. At the exit after that word let $A$ be its tuple image. Each tuple in $A$ has the same pin $B$, so the table prescribing $f_*[A]$ at every ordinary $f$ is pinned by $B$ and target-equivariant. This proves Rigid Comprehension by the [exact-image test](nested-terminal-supports-on-a-four-site-chain.html). The same common pin permits **every** subset of $A$ to have its exact spelling, including after ordinary transport where $f[B]$ is a common pin. At a word the analogous assertion uses the root calculation. Thus at any observation every weakly rigid subrelation of the exact copy is itself exact by mutual testing. It lifts by taking the preimage inside $E$ and its exact spelling. Conversely each original weakly rigid part stays rigid. This makes the weakly rigid power itself exact, so it is rigid. The ordinary sites have Weakly Rigid Power and Inextensible Comprehension by the [paired calculations](paired-terminal.html), giving the necessary assertions at R.

For Barcan use the test full at all words and after all but the immediate exit. At that exit take the stage-0 predicate with current field all $B$-pinned scalars. On endomaps agreeing on $B$ with a symmetry $\pi$ use the translate of this field by $\pi$, and elsewhere use full rows. This is a $B$-pinned table since agreement on $B$ suffices for the entire transport of each such scalar. All transported scalars pass, but the current test misses the scalar testing survival of a fresh doublet. Thus Barcan fails at $t$.

### Simultaneous witnesses

Use an alphabet of size $\max(\aleph_0,|\Sigma|)$. First work in the pure model and choose one witness per demand of Possibly Witnessed Possibility having a true antecedent, as in the [free-word construction](nested-terminal-supports-on-a-four-site-chain.html). Assign distinct one-letter prefixes to the demands. A witness at a word can be realized by prescribing the whole tuple there, occupying only that prefix cone.

For a witness at an ordinary site $i$, one exit to 0 suffices. There is a split epimorphism $j:0\to i$ by the ordinary extension argument. Lift the tuple by its section. A stage-0 symmetry $\pi$ moves its joint countable pin into $B$, by extending injections of countably many doublets to permutations. Prescribe this moved tuple at the exit after the private letter, then use the continuation $j\pi^{-1}$ to recover the witness exactly. All these assignments are disjoint, with arbitrary remaining rows filled by bottom and the unique individual throughout. Purity preserves each witness. Thus one assignment works for the whole signature.

## Returning trees

Instead of adding R, attach to each ordinary stage $D$ levels $(D,l)$ for positive integers $l$, with $D$ at level zero. These are the [broad trees of the return forest](return-forest.html) starting already at each ordinary arrow. The changes needed in that construction are as follows.

* At a positive height use a parent at the preceding level, a current extension, and a forecast on nonempty finite words of naturals. Each entry is an extension on the local tuple domain at the indicated height, supported under the group of $D$ by countably many blocks. The group acts also on the parent, stopping at ordinary transport at height zero. A whole positive value has countable support, by taking the union over countably many nodes and its parent.
* At height zero attach to the ordinary row at **each** $f:C\to D$ a forecast of this same kind at $D$. Pin the row and forecast class together by one countable source pin. Postcomposition by a symmetry relabels both, including all tuple arguments. Ordinary transport precomposes them together.
* Compare forecasts separately at each ordinary arrow by equality of whole labels on a prefix-closed tree with cofinitely many children at every retained node. At height zero rise using the forecast at the identity. At positive height use the current forecast. One step along $n$ adds the current label there and the residual forecast, keeping the entire previous value as parent. Return deletes the last layer. This convention also works with any fixed free ultrafilter in place of the cofinite filter.

In particular an entrance index need not act on classes. Agreement on a broad tree gives equal **whole** lifted parameters at every retained node, since their residual trees agree on the corresponding broad subtrees and the same holds at earlier prefixes. Compute an abstract at ordinary arrows and upward nodes by evaluating the body on those transported parameters and all local tuples. For its parent at positive height use the calculation on returned parameters, inductively in height. Changes of representatives are harmless by the common-tree calculation just given, even for an entire extension at a binder. Symmetries preserve computation since they permute the bound domains. Each upward label therefore has countable support, and agreement on the ordinary parameter pins identifies whole transported parameters, so the resulting ordinary row and forecast have the required pin and equivariance. This verifies closure. Restricting the computed labels to a child gives the child computation with the chosen representatives, including the prescribed parent. Hence calculation commutes with rises modulo broad agreement, as well as with returns and ordinary transport. This gives substitution and both conversions exactly as in the forest. Ordinary singleton tests take empty forecasts and the ordinary supported spelling. Higher singleton tests occupy only the current label. They give separation. Equality of abstract bodies on all assignments gives identical labels, verifying Logical Equivalence. Necessity tests all ordinary observations and broad agreement above each, with the same test after return.

### Weak inextensibility and finite weak rigidity

For Weakly Inextensible Comprehension use just the current row at positive height. At height zero use the ordinary inextensible spelling with empty forecasts. Explicitly, at $f$ take all $t_*a$ with $a\in E$, $t$ agreeing with $f$ on a support $N$ of $E$, and $t$ embedding some countable block pin of $a$ containing $N$. At identity the embedding extends on that pin to a symmetry fixing $N$, giving exactly $E$. The [amalgamation above](#rigid-comprehension) applies to these ordinary rows verbatim, since pins still control the whole transports. There is no further inclusion to check on empty forecasts.

For Finite Weak Rigidity apply the [varying omission test](descending-star-returns.html). At positive height use full lower data and delete from each selected first child the entire fibre returning to its assigned omitted tuple, leaving deeper rows full. This uses only countably many supports. At an ordinary site carry out the same construction first at the identity. Take a countable pin $S$ for all the omitted tuples. Use full ordinary rows, with the indicated forecast translated by $\pi$ at every endomap agreeing with a symmetry $\pi$ on $S$, and full forecasts elsewhere. This is well defined, pinned and equivariant. For a fixed original tuple and each such endomap its ordinary image is fixed, so the immediate return prevents a hit except on a small set of indices at that map. The inclusion failure at the identity remains. No one exceptional set for all maps is required. Finite extensions are Frege finite by finite adjunction. These tests work at every stage and height, giving both necessary assertions.

## The common modal comparison

Apply the [stage-0 comparison](paired-terminal.html) before any terminal is added. In the tree case use **full forecasts** for the universal test $Y$ accepting at stage 1 just scalars with a pin omitting its new singleton, and **empty forecasts** for the ordinary injectivity guard on the pin of each scalar $z$ at 0. Thus $Yz$ holds at every upward observation. At an ordinary arrow still able to recover the guard there must be an ordinary continuation witnessing it. Injectivity on the pin therefore puts its coordinate-1 doublets into doublets, missing the new singleton. The pin controls the full forecast too. Hence $Yz$ is ND-necessary for each $z$, and Barcan for 5 gives 5-necessity of the universal closure. At the inclusion to 1 this closure fails, as the ordinary test on the new singleton with empty forecast still has no such pin. For any true guard at 0 and any true test at 1 the return sending the new singleton into a doublet outside the test pin restores the guard. Collapsing that doublet back restores the test. These ordinary moves suffice even for guards with forecasts. Thus each guard is ND-possible at the inclusion and two-hat necessity fails.

At 0 collapse a doublet outside any proposed vicinity witness's pin. This preserves the witness but permanently loses the initially true scalar testing injectivity on that doublet, with empty forecasts if present. So Vicinity fails as well. These failures are local at 0 and refute the corresponding necessities at either added predecessor.

Supported predecessor by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026. Fixed pins, branching excursions and common comparisons by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026.
