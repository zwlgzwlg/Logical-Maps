# Interpretation towers with and without atomless layers

We construct two countermodels to Tame Rigidity. Both satisfy even Possibly Witnessed Possibility. The first satisfies necessary Grzegorczyk; the second satisfies necessary Atomlessness and Vicinity.

The construction iterates the interpretation-arrow construction of **Coalesced sum: interpretation arrows into every component object, finitely pinned root**. Two modifications are useful: retaining all the earlier stages when adding a root, and optionally replacing each object by a reversible layer with a finite-support symmetry condition.

## Objects and arrows

Fix a signature $\Sigma$ and enlarge it to a set $L$ of names containing infinitely many names of each type. Let $J$ be either empty or $\mathbb N$, and put $K=2^J$, with coordinatewise addition modulo two.

The underlying levels are

$$D,\quad B,\quad W_0,W_1,\ldots.$$

Each level $V$ has objects $(V,z)$ for $z\in K$. The domains at these objects are identified, and every pair of objects in a level is connected by a unique horizontal arrow, acting identically on entities. In describing other arrows we suppress their source and target colours: each described arrow label is available for every choice of these colours, and composition retains the outermost colours.

At $D$ the individuals are $0,1$; at $B$ there is one individual $b$. There is one downward arrow label $d:B\to D$, taking $b$ to $0$.

Construct the levels $W_n$ successively. The individuals at each are the individual names of $L$. For every earlier level $V$ add arrow labels

$$h=(V,I):W_n\longrightarrow V,$$

one for every interpretation $I$ of $L$ in the already constructed domains at $V$. On individuals, $h$ takes $a$ to $I(a)$. For any further arrow label $k:V\to V'$ set

$$k\circ(V,I)=(V',k_*I),$$

where the interpretation is transported name by name. Horizontal arrows have identity labels. Associativity follows from functorial transport in the earlier levels. In particular the composites through $B$ are identified with their corresponding direct interpretation arrows into $D$.

## Domains and symmetry

Translations $g\in K$ act on colours by addition and trivially on individuals. They fix the label $d$ and act on interpretation labels by $(V,I)\mapsto(V,gI)$, using the actions on the earlier domains.

At each level construct relational domains recursively on type. An intension $F$ assigns to every outgoing label $h$ and target colour $z$ a set $F_{h,z}$ of argument tuples in the target domains. This description is independent of the source colour. Transport is restriction by composition:

$$(h_*F)_{k,z}=F_{k\circ h,z}.$$

The translation action is specified by

$$(gF)_{gh,z+g}=g[F_{h,z}],$$

acting coordinatewise on argument tuples. Admit precisely the intensions satisfying the following conditions.

1. **Translation support.** Some finite $E\subseteq J$ supports $F$: every translation zero on $E$ fixes $F$.
2. **Interpretation pinning.** At $W_n$ some finite $S\subseteq L$ pins $F$: into any fixed earlier level, interpretations agreeing on $S$ give equal extensions at each target colour.
3. **Landing.** Every downward transport belongs to the previously constructed target domain.

There is no interpretation-pinning condition at $B,D$. For $J=\varnothing$ translation support is vacuous.

These definitions are well-founded by level and type. Translation preserves the conditions: agreement of interpretations on a set of names is preserved by translating their values, and landing is preserved by equivariance of transport in the earlier levels. Translation support is preserved since the group is abelian. Restriction commutes equivariantly with translation. Horizontal transports are identities, and downward transports are admitted by landing. Constant empty and full relations are admitted at every type.

## Interpretation and closure

At $W_n$ interpret each individual name by itself. For a relational name $c$, take $\widehat c$ with empty horizontal extensions and with

$$(\widehat c)_{(V,I),z}=I(c)_{1,z},$$

where $1$ is the horizontal label at $V$. The composition rule gives

$$(V,I)_*\widehat c=I(c)$$

as an identity of whole intensions, not merely a current coextension. Thus landing holds, and $\{c\}$ pins the intension. It is translation invariant by the definition of the action on interpretation labels. Restrict these designated interpretations to $\Sigma$.

We verify comprehension for the underlying action models, treating nonlogical constants like other parameters. For a term with parameters, compute its intension at each arrow by evaluating its body at the target with transported parameters and arguments. Horizontal targets use the common domains of their level.

The simultaneous structural induction on terms and formulas gives equivariance of evaluation: translating the object and the assignment translates the resulting entity and preserves satisfaction. The quantifier step uses bijectivity of the translation action on the entire quantified domain, and the modal step uses the translated bijection of outgoing arrows. Consequently the union of the finite translation supports of the parameters supports the resulting intension.

At $W_n$, take the union of the interpretation pins of the parameters, including an individual parameter's own name. Agreement on this union gives equality of the transported parameters as whole entities: every continuation transports agreeing interpretations to interpretations still agreeing on the indicated names. Hence evaluation at the same target colour gives equal extensions. This proves interpretation pinning, including for abstractions whose bodies contain higher quantifiers.

Finally, restriction of a term's intension along a downward arrow gives the denotation of that term in the earlier level with transported parameters, by composition. Its membership in the earlier domain proves landing. Application in particular satisfies $h_*(Fa)=(h_*F)(h_*a)$. This establishes closure by induction, with the same argument at the bottom levels omitting interpretation pinning. Equality of intensions is equality of all their extensions along outgoing arrows. We therefore have action models of C.

## The common obstruction to Tame Rigidity

At every $W_n$ and every colour, the universal individual property $U$ is weakly rigid. Persistence is immediate. For weak inextensibility, suppose an admitted tester $G$ holds necessarily of every current individual. At every horizontal target it is consequently universal. At a downward arrow $(V,I)$, fix any target individual $y$ and target colour $z$. Choose an individual name $a$ outside a finite interpretation pin of $G$. Change just $I(a)$ to $y$, obtaining $I'$. Then

$$G_{(V,I),z}=G_{(V,I'),z}\ni I'(a)=y.$$

Thus $G$ covers $U$ throughout the cone.

At $B$, however, the tester with horizontal extension $\{b\}$ and downward extension $\{0\}$ at every colour is admitted. It holds necessarily of the sole current individual but misses $1$ at $D$. The universal individual property there is not weakly inextensible. Since $U$ transports to that property along an entrance into $B$, it is not rigid at $W_n$. This argument uses an admitted tester at $B$; it does not assume arbitrary sets of arrows are propositions at the higher roots.

## The two choices of colour space

With singleton colour space, every cone from $W_n$ has finite strict height, and all endomorphisms are identities. For any proposition true at any point of such a cone, choose a reachable occurrence of truth of minimal remaining height. At every proper continuation of that occurrence the proposition is false and stays false. Therefore the selected occurrence satisfies

$$p\land\Box(\neg p\to\Box\neg p).$$

This proves Grzegorczyk throughout the cone, including for arbitrary admitted propositions at later points. The proposition supported just at the current identity is admitted and is an atom, so Atomlessness fails.

With $J=\mathbb N$, consider any possible proposition $p$ at any object. Choose a witnessing label and target colour $z$. Choose a coordinate $j$ outside a translation support of $p$. Translation in coordinate $j$ gives another witnessing occurrence, possibly with a translated interpretation label, whose target colour has the opposite $j$-bit. The proposition $r$ requiring that the target colour have $j$-bit $z_j$ is admitted at every level: it has support $\{j\}$, needs no interpretation pins and restricts to the same cylinder at all lower levels. Consequently $q=p\land r$ is possible, lies below $p$ and differs from $p$ as an intension. This proves necessary Atomlessness.

Grzegorczyk fails in this variant: use a colour cylinder true at the current colour. From every occurrence of its truth a horizontal move falsifies it and a further horizontal move restores it.

In either variant, the proposition true exactly on the horizontal layer is admitted, with empty downward transports and empty supports. It witnesses Vicinity: from each of its occurrences one can return horizontally to the original object, with composite the identity, recovering every original truth.

## Simultaneously realizing the witness schemas

Evaluate stage $n$ at $(W_n,0)$ with its designated interpretation. Fix a pure formula $P(\bar x)$ and any distinct matching names $\bar c$ of $\Sigma$. If $\Diamond\exists\bar x\,P$ ever holds at one of these evaluation points, some object $(V,z)$ in that stage's cone has a witnessing tuple $\bar y$. Its domains and outgoing arrows never change when further roots are added.

Every sufficiently late $W_m$ has a direct interpretation entrance into $(V,z)$. Choose its interpretation to send $\bar c$ to $\bar y$, extending arbitrarily on the remaining names. The whole-intension transport identity for the designated names and purity of $P$ give $\Diamond P[\bar c/\bar x]$ at stage $m$. If the antecedent never holds, the implication is automatic. Thus each Possibly Witnessed Possibility instance is eventually true, and so is each Witnessed Possibility instance by reflexivity.

To obtain a single site, take a nonprincipal ultrapower over $\mathbb N$ of the tower, distinguishing the sequence of evaluation objects and the sequences of their designated constant values. More explicitly, use the many-sorted first-order presentation with objects, arrows, typed entity fibres, transport, composition and current application. The category and transport laws, equality of relational entities by agreement at every outgoing arrow and tuple, and each term-comprehension requirement are first-order sentences in this presentation. They transfer by Łoś's theorem. In particular the ultrapower entities identify injectively with their induced intensions on the ultrapower arrows, and the transferred comprehension instances give closure for all terms. Modal satisfaction translates by quantifying over outgoing arrows and transporting assignments; higher quantification translates by quantifying over the requisite fibre. Thus the same transfer applies to each displayed modal assertion and each schema instance separately.

Every eventual instance now holds at the distinguished site, with one simultaneous interpretation of the entire signature. All the stagewise positive and negative verdicts proved above transfer as well. This yields the two claimed models in ZFC.
