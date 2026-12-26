# Paired sites with classical Stone components

There is a model of Mathematical Possibilism and necessary Infinity at type $e$ in which a 5-necessary proposition is not two-hat necessary. In fact, the construction realizes all complete Boolean algebras of external cardinality below $\beth_\omega$ as principal propositional ideals.

Two features of the construction are important. The terminal components have classical higher-order domains, not domains of arbitrary names for varying sets. And the ordinary sites impose map pins but **no** target equivariance. The latter permits arbitrary current extensions, even though the propositional algebra is far from a powerset algebra.

## Sites and domains

Put $L=\beth_\omega$. Take a set of representatives of all nontrivial complete Boolean algebras of cardinality below $L$. For a representative $B$ write $K_B$ for its Stone space, using the Stone space of its underlying Boolean algebra.

There are two ordinary sites, $0$ and $1$. Each has the same countably infinite collection of disjoint doublets of individuals, and $1$ additionally has a singleton block $\{a\}$. The ordinary arrows are all maps carrying each block into a block, with ordinary composition. In particular, a doublet can collapse.

For each $x\in K_B$ add a terminal site $(B,x)$. All terminal sites have the same countably infinite individual domain $D$, with a distinguished element $d$. There is exactly one arrow from each ordinary site to each terminal site; its individual map is constant with value $d$. The only arrows out of terminal sites are their identities. These prescriptions respect composition, including precomposition of a terminal arrow by any ordinary arrow.

At terminal sites use the same full classical simple type structure over $D$, with the two truth values. At an ordinary site $i$, a relation of type $\alpha_1\cdots\alpha_k t$ specifies an extension at every outgoing arrow, on the product of the argument domains at its target. For $k=0$ an extension is a truth value. Impose exactly these conditions:

1. Some finite set $N$ of individuals at $i$ pins the ordinary extensions: maps to the same ordinary target agreeing on $N$ give equal extensions.
2. On each $K_B$ the function taking $x$ to the terminal extension is locally constant, with the set of possible extensions given the discrete topology.

Use precomposition for transport of relations, and the specified individual maps for individuals. In particular, transport to a terminal site is evaluation of the terminal extension. The image of a finite pin pins an ordinary transport, and precomposition by an ordinary arrow does not change the terminal functions. Thus these are well-defined typed transports satisfying identity and composition.

## Interpretation of C

Application uses the current extension. Equality is literal entity identity. At ordinary sites equality of relational entities is precisely agreement of extensions on every continuation and every target tuple. At terminal sites it is classical extensional equality. In particular, equality of propositions with truth gives the universal continuation modality, including the current site.

For lambda abstraction take the extension of the body at each arrow, transporting the parameters and allowing the bound arguments to range over the full admitted target domains. For ordinary arrows to the same target, agreement on the union of the parameter pins, including individual parameters themselves, gives equality of the transported parameters **as entities**: every further ordinary composite agrees on the original pins, and the terminal composites coincide. The resulting extensions of the body therefore agree. On a given Stone space the finitely many transported parameters are simultaneously locally constant as classical entities. The entire classical extension of the body is consequently locally constant there. This argument applies to bodies containing higher quantifiers, equality and necessity. It proves closure under abstraction at every relational type and gives the usual continuation interpretation of C. Constants of a fixed signature can be assigned any entities of their types at $0$ and transported with the other parameters.

At either ordinary site every external subset of a product of current argument domains occurs as a current extension: use that subset at all ordinary arrows to the source site, and empty extensions elsewhere. This has empty pin. In particular, actual relational comparisons of cardinality are exactly external comparisons, and every family of current entities is available as the current extension of a higher predicate. This observation is about coextension, not identity of profiles.

At terminal sites the same fullness is classical. The inductive finite-cardinality test therefore excludes the universal individual property everywhere: the family of cardinality predicates accepting only actually finite extensions is available as an induction test, contains zero and is closed under the finite-cardinality successor. All individual domains are infinite. This proves necessary Infinity at type $e$.

## Bounding the inexact ordinal benchmark

Here and for [a recurrent site with Stone letters](free-substitutions-with-a-fixed-entrance-and-a-stone-alphabet.html) the number of observations could be too large to bound the ordinal benchmark. The following argument counts tests instead.

Group the observations by target, identifying copies of the same classical terminal. Write $I_j$ for the individual domain of target kind $j$. Assume all current subsets and graphs are available at each target. At $\rho=(e e t)(e t)t$ use the current test whose members are tables specified by one truth function per kind, applied only to the local extensions of the order and field. Require one further property. For **every** collection $E$ of such tables at the source, admit the relation with extension
$$
\{T_h Z:Z\in E\}
$$
at each observation $h$. This condition concerns a single simultaneous table.

Zero passes the test. Successor preserves it since well-orderhood and restriction to the segment below a point use only the local extensions and the predecessor test. For a rigid family with current members $E$ passing the test, persistence includes the displayed set in its extension at $h$. The simultaneous table necessarily accepts each current member, so weak inextensibility gives the reverse inclusion. Thus at a limit the tests for coverage and realization on initial segments use just the truth functions for that kind, even if some transported tables coincide. Induction puts the inexact ordinals $H$ inside the test, giving
$$
 |H|\le \prod_j 2^{|\mathcal P(I_j^2)\times\mathcal P(I_j)|}.
$$

For the two ordinary sites and their common terminal kind the simultaneous table has empty pin. Indeed the whole transport of each of its members depends only on the target, and is identical at all the terminals. The three countable individual domains give $|H|\le 2^{2^{\aleph_0}}<L$.

## Realizing the small algebras

By [smallness with full current graphs](stone-terminal-maximalist.html#smallness-and-representing-algebras), every small algebra has size below the strong limit $L$ and is externally complete. The required power coding is by current subextensions and includes every spelling of each one.

For each nontrivial representative $B$, let $p_B$ be false at every ordinary arrow and true precisely on its own terminal component $K_B$. This is an admitted proposition. A proposition entailing $p_B$ must be false everywhere else; on $K_B$ it is exactly the characteristic function of a clopen set. Conversely every such characteristic function, extended by false, is admitted. Agreement on these clopens is literal proposition identity, and necessary implication is exactly inclusion of clopens. Stone representation thus identifies $D_{p_B}$ with $B$ in its given order. The one-element algebra is realized by the ideal below falsity. For a small algebra on any admitted carrier, the graph of the resulting current order isomorphism is an admitted relation by current fullness. This proves Mathematical Possibilism at $0$, simultaneously for all the specified carrier types.

## The modal separation

Use the return-map argument of *Symmetric integer stages of paired individuals*, now with just the two ordinary sites. Let $P$ be true at ordinary arrows into $0$ and at every terminal arrow, and false at ordinary arrows into $1$. Write $u:0\to1$ for the inclusion.

For any currently true $q$ at $0$, we have $\Diamond_{\ne}q$ at $u$. Indeed, given a true $r$ at $1$, choose a doublet outside a finite pin for $r$. Return by a map $v:1\to0$ fixing the ordinary individuals and sending $a$ to a member of that doublet. Then $vu=1_0$. Go forward by a map $x:0\to1$ collapsing the chosen doublet onto $a$ and fixing the other doublets. The loop $xv$ fixes the pin of $r$. Hence $q$ holds at $vu$ and $r$ at $xv$, exactly the witnesses required by the dual of distinctness-preserving necessity. Since $P$ fails at $u$, no true $q$ witnesses two-hat necessity of $P$.

Finally define a property $Y$ of propositions whose extension is universal at $0$ and at the classical targets, and at $1$ consists of the propositions having an ordinary pin omitting $a$. This is an empty-pinned profile with constant classical extension. At $1$ the proposition testing whether an ordinary endomap fixes $a$, false elsewhere, has no pin omitting $a$: change only that input at the identity. Thus $\forall z\,Yz$ is literally $P$.

For each current proposition $z$ at $0$, enlarge a finite pin $N$ to contain whole doublets. Let $q$ test ordinary endomaps of $0$ injective on $N$, and be false elsewhere. It is currently true. If $\Diamond_{\ne}q$ holds after an arrow $k$, then $\Diamond q$ holds there, so $k$ is ordinary and injective on $N$. No member of those doublets can then have been mapped into the singleton block. Consequently $k[N]$ pins the transported $z$ and omits $a$ whenever the target is $1$. This proves two-hat necessity of $Yz$ for each current $z$.

By the inclusion of two-hat necessity in 5-necessity and the Barcan theorem for 5-necessity, as used in *Symmetric integer stages of paired individuals*, it follows that $\Box_5\forall z\,Yz$. Hence $\Box_5P$ holds while two-hat necessity of $P$ fails. The classical components introduce no additional return arrows and do not affect either witness argument.
