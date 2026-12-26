# A sharp cardinal bound for rigid extensions at a complete point

For each of three cardinals $\lambda$, there is a point satisfying Functional Choice, Boolean Completeness at all relation types, and necessary Countable Boolean Completeness. A current tuple set has an inextensible coextension exactly when its internal size is at most $\lambda$. Every current set has a weakly rigid coextension. At the cutoff itself a rigid bound fails Rigid Power. Changing $\lambda$ separates three levels of rigidity for arithmetic, analysis and second-order analysis.

A fifth setting splits every possible proposition at every stage by a Cantor rotation. The same cardinal bound applies to fields of individuals, so necessary Atomlessness coexists with both power failures.

A [finite-mixture return](countable-exceptions-on-return.html) gives necessary
propositional completeness together with Functional Choice. The same test at
the countable cutoff still refutes Rigid Power. In that setting take $K=\omega_1$,
one entrance and individuals $\omega$. The next two sections describe the generic
returns. Both interpretations use the common argument below.

## The stages and the cardinal bound

Use the [principal entrances](principal-entrances-with-generic-returns.html) with countably many ordinary entrances and singleton individuals. In the ordinary site's return germ replace the finite ideal by the ideal $\mathcal I=[K]^{\le\lambda}$ for $K=\lambda^+$. In the ground set model take $\lambda=\aleph_0$, $2^{\aleph_0}$ or $2^{2^{\aleph_0}}$. Compute all parameters in each successor by elementary image. For an optional fourth setting take $\lambda=2^{\aleph_0}$ in a ground satisfying $\neg\mathrm{CH}$ and include the [countably closed collapse entrance](cardinal-ideal-retraction-with-continuum-collapse.html) making that ground cardinal have size $\aleph_1$. All four constructions start with a countable elementary substructure of a sufficiently large regular $H_\theta$. The optional forcing uses the relative consistency assumption of the linked collapse construction.

For a relation type, let $A_R,A_S$ be the corresponding products of lower carriers, including the singleton product for propositions. The two ordinary domains are
$$
 R=\mathcal P(A_R)\times\mathcal P(A_S)^\omega,\qquad
 S=\mathcal P(A_S)\times R^K/{=_{\mathcal I}}.
$$
At the $i$th entrance $h_i$, an entity $x$ goes to its $i$th extension with constant return tag $x$. At a return by a generic ultrafilter the second coordinate gives the entire new root entity in the ultrapower. Hence every pair of steps starting at a root acts on its parameters by the elementary map $j$. With forcing, include the ground Boolean name for the forcing extension and give its evaluation the literal ground return tag as in the linked construction. Iterate both kinds of excursion on finite histories. The verification of term transport and intensional extensionality for the principal entrances uses only finite unions of null sets, Łoś's theorem and a generic through each positive condition. These apply to $\mathcal I$ at every stage. All cardinality assertions below are internal to the set model at the indicated stage.

## Cantor rotations

Take $\lambda=\aleph_0$, $K=\omega_1$, one principal entrance and no forcing entrance. Use $K$ for the individuals at both stages. Interpret individual constants by zero and relational constants by top. For the Cantor group $G=2^\omega$ with addition modulo two, write $C(A)$ for functions from $G$ into $\mathcal P(A)$ depending on finitely many bits. Replace the two domains above by
$$
 R=C(A_R)\times C(A_S),\qquad
 S=C(A_S)\times\{[v]:v:K\to R,\ \text{one finite set of bits supports both tables of every }v_\xi\}.
$$
The same ideal identifies sequences agreeing off a countable set. Read the first table at zero. Any current extension is available by repeating it. A rotation translates both root tables, or at a site the first table and both tables of every entry of the return sequence. It fixes individuals. The entrance $h(P,Q)=(Q,[\operatorname{const}(P,Q)])$ commutes with rotations and acts identically on individuals. Return as before by all generic ultrapowers of the ground structure at that stage. A rotation by $g$ before a return becomes rotation by $j(g)$ afterwards.

To check the term clauses, at the root form the rows of an abstract at $g$ by evaluating the body on the rotated parameters and on their entrance images respectively, over **all** current arguments at each stage. At a site use the same rule for the first table. For the tag use the sequence of root abstracts on the returning parameters, represented by sequences, constant for individuals. As in the original construction, the root rule uses only proper subterms, so it is already available for the tag calculation. Shifts agreeing on the union of the parameter bit sets give identical assignments, even for evaluations with quantifiers. This one finite union works for every entry of the tag. Changing representatives affects at most a finite union of countable sets.

Translation commutes with these clauses by addition in $G$, the entrance by the constant tag, and each return by Łoś's theorem for the internal first-order evaluation of the fixed term. Application takes the corresponding sections. This gives substitution and conversion as for the ordinary entrances. A table difference is observed by a rotation and, if needed, the entrance. A tag difference is observed by a generic through the positive set of differing entries and then a root observation. Together with full current singleton tests this gives intensional extensionality.

A nonempty scalar table splits on a fresh bit. If only a site tag is nonzero, split both tables of every return entry on **one** bit outside the uniform finite set. Each nonzero entry still has both pieces nonzero and the new bit set is still finite. This proves necessary Atomlessness.

## Common arguments

In the generic interpretation every path from a root acts on old objects by elementary images and any rotations, with at most a final entrance. Entrances are injective by the constant or ground tag. This gives necessary distinctness of currently distinct objects. For Modal Well-Ordering choose independent well-orders at the root and the sites, constant over rotations, with a name for a well-order of the full forcing domain if applicable. The prescriptions persist by elementarity. For Barcan at $t$, use a root tester accepting everything except at one ordinary entrance, where it omits a scalar with nonconstant return germ. For example, take a sequence of top and bottom on two pieces each of size $K$. Use constant tables over rotations for the tester. The germ of each transported root scalar there is constant, a fact preserved after completed excursions. Thus every original scalar necessarily passes, although at the entrance one scalar fails.

For finite mixtures, the two independent rows already suffice to give a
necessary well-order and necessary distinctness of distinct root objects.
The same missing scalar refutes Barcan. In both interpretations without
rotations or a forcing entrance, independent rows give all root joins.
For Functional Choice choose whole outputs for the inputs at the root.
Write each output's current row at its input and its site row at the
entered input, separately at each entrance. Injectivity makes this
consistent, and one can leave the remaining sections empty. The
[forcing calculation](principal-entrances-with-generic-returns.html)
handles the additional coordinate when present.

The following argument applies at every tuple type without rotations.
With rotations use only fields of individuals, taking the displayed
extensions constant over rotations. Write $h_i$ for an ordinary entrance,
possibly the only one.

**The direct image.** Let $K_E$ be the root predicate with current extension
$E$ and entrance extensions $h_i[E]$, using the name for the direct image
of the checked ground set at a forcing entrance. Every current member persists
and every tester necessarily accepting each member contains all these
extensions. This proves weak rigidity at the root.

For $|E|\le\lambda$, $K_E$ is rigid. In the generic case $jE=j[E]$.
A function from $K$ into $E$ partitions each positive condition into at most
$\lambda$ fibres. They cannot all have size at most $\lambda$, so conditions
deciding a fibre are dense. This argument on each completed ordinary excursion,
and the literal tag on forcing returns, give exactly the direct image at every
continuation. For finite mixtures use the [countable meet on each cell](countable-exceptions-on-return.html#the-countable-cutoff)
to show weak inextensibility at the site.

**One exclusion test.** Suppose a root predicate $P$ has distinct members
$a_\xi$ for $\xi\in K$, and every current member at the entrance is an
entered tuple. Use a tester with full site row and return sequence
$\xi\mapsto(\lambda z.\,z\ne a_\xi)$. For mixtures use the single cell one.
Each entered tuple has a constant return and disagrees with $a_\xi$
except at most once. Distinct root tuples are necessarily distinct, so
each of these site members necessarily passes the test. Yet the constant
return of $P$ fails inclusion in the tester. At **each** index $\xi$ the
first root row already fails at $a_\xi$. This comparison survives both
passage to a generic ultrapower and comparison in the completed quotient.
Thus $h_iP$ is not weakly inextensible. With rotations we use only
$a_\xi$ fixed by all rotations, so the test needs no bits.

For an inextensible root predicate with extension $E$, weak inextensibility
gives $P\le K_E$. In particular all site members are entered tuples. If
$|E|>\lambda$, the test above gives a contradiction. For rotations take
$E=K$. For mixtures one can take the whole field of predicates on the
natural numbers. For the other settings the root propositions already
encode sets of entrance addresses and iterated powers of their current
extensions exceed the largest cutoff. Thus Inextensible Comprehension
fails, and $K_E$ itself refutes Tame Rigidity.

## Failure of both powers at the cutoff

Take $|E|=\lambda$ and fix an injection $D:K\to\mathcal P(E)$.
For rotations and for mixtures take $E=\omega$. The bound $K_E$ is rigid.
Every weakly rigid subrelation of $h_iK_E$ at the site has extension
$h_i[B]$ for some $B\subseteq E$ in the same set model. It must equal
$h_iK_B$, since this is rigid and
[[coextensive-weakly-rigid-identical|coextensive weakly rigid relations are identical]].

Apply the exclusion test to the property of being a rigid subrelation of
$K_E$, with $a_\xi=K_{D(\xi)}$. These predicates are distinct root members
and, in the rotation setting, fixed by all rotations. Every site member
is an entered predicate by the preceding paragraph. Hence the power
fails weak inextensibility at the site, refuting Rigid Power at the root.
The same site test works for weakly rigid subrelations. For failure of
**Weakly Rigid Power at the root**, use its
[[weakly-rigid-power-implies-tame-rigidity|implication to Tame Rigidity]].

## Local algebras, countable joins and the signature

The remaining calculations concern the four **unrotated generic** settings. At a site an actual extension with bottom return is weakly inextensible. Together with the root representatives $K_E$ this proves necessary Weakly Inextensible Comprehension. The one propositional name denotes an ordinary entrance address, moved by a permutation of the addresses but always nonbottom. This yields Independence and failure of Possibly Witnessed Possibility. With singleton individuals, the finite ordinal benchmark and arbitrarily many principal address atoms give revised Mathematical Possibilism by the finite-algebra argument for [principal entrances](principal-entrances-with-generic-returns.html).

At ordinary sites, countably many germ coordinates have a join taken pointwise on representatives. Every competing upper bound fails the pointwise inclusions on at most a countable union of null sets, still null. For all types, a family countable in the native sense has an internal enumeration: for each member choose its least assigned Frege number in its counting sort. These numbers form an initial segment of the internal naturals in finite sorts and the internal naturals in infinite sorts, by the full actual extensions. At root stages all joins exist. At a forcing site, the countably closed collapse adds no countable sequence of old elements. A countable family of its return coordinates has a countable enumeration in the ground, and its ground join and current union give the least upper bound. This proves necessary Countable Boolean Completeness in all four settings.

At a site a nonzero ordinary scalar germ splits on two positive subsets, giving failure of Atomicity at that site. A current-only root atom transports to such a splittable germ. A root scalar supported on just one ordinary address splits where instantiated. These arguments give respectively failure of Strong Actuality, failure of the scalar self-atom strength bridge and failure of local Self-Atomicity. As in the principal-entrance proof, any root self-atom must have empty extensions at the entrances and a singleton actual extension. The current root bit guards two-hat necessity of every truth, while it is itself a truth failing ND-necessity. At an ordinary or forcing site a current-only true bit guards ND-necessity there. Without forcing the root has all-type Atomicity. With forcing the name coordinate has an atomless scalar interval.

## Arithmetic and higher analysis

All ordinary ultrapower maps are onto the target naturals by the partition argument. The initial structure has standard naturals; so does every structure in the history, also after the optional forcing. At every counting type satisfying the Peano guard, the full internal actual extensions identify the Frege numbers with these naturals. Their values transport as the corresponding numerals and exhaust the numbers everywhere under the necessary Peano guard. Hence Arithmetic Necessitism holds for all counting types.

At every relational type there are at least continuum many persistent distinct labels. At $t$ use scalars coding subsets of the countable entrance addresses. At other relational types use their all-or-nothing extensions on nonempty argument domains. The injective entrance tags preserve distinctness, including at a forcing site. At $e$, singleton individuals preclude a real structure anywhere. At $t$ a real structure always exists at the root because all internal current relations exist. Any real structure has at least continuum many distinct real labels, as its number labels are an internal copy of the naturals with every internal subset available. For $\lambda=\aleph_0$, the size bound excludes a rigid real carrier there, so Analytic Necessitism fails.

For $\lambda$ at least the continuum, choose disjoint natural and real labels at each relational type and represent their carriers, successor and membership graphs by the corresponding $K_E$. Their sizes are at most $\lambda$. The exact-image calculation proves the rigidity of every such relation. At every ordinary return the ultrapower is onto its set of reals from the old reals; at the forcing site the collapse adds no real. Therefore every internal subset of the transported natural labels has its corresponding real label at each continuation. This proves Analytic Necessitism, including in the collapse setting. If $\lambda$ equals the continuum, a represented power of the real carrier would need at least $2^\lambda$ current members to cover the distinct current subsets. At $t$ its required rigidity contradicts the size bound. Thus Second-Order Analytic Necessitism fails at this cutoff.

For $\lambda=2^{2^{\aleph_0}}$ with no forcing, each set of finite-arity relations on the chosen natural and real labels has size at most $\lambda$. Take the family of the $K_B$ for every such subset $B$ of the appropriate finite product. This family itself has a rigid $K_E$ representative. At each stage every current subset of the transported product is the transport of an old one, by surjectivity on the powerset. Distinct chosen predicates have distinct actual extensions, and their extensions cover every actual extension, so the native represented-power clause holds throughout. This proves Second-Order Analytic Necessitism at this cutoff, although Rigid Power fails for larger carriers.

Without the collapse, full current relations interpret each fixed second-order analytical sentence in the underlying set model and elementary excursions preserve its sign. With the collapse, the ground and extension have real structures at type $t$ and agree on first-order analysis, while CH changes from false to true. This gives failure of Non-contingency of CH.

OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, 27 November 2026. Two independent GPT-6 researchers checked the low generic, the inextensibility cutoff and the power tester in the original settings. The argument uses the [larger-ideal analysis construction](countable-ideal-retraction.html) on the return side of an ordinary entrance.

Cantor rotations on both sides of a return by GPT-6.3 Astra (OpenAI) in New R-to-T, prompted by Daniel Kodsi, 25 December 2026.
