# Self-atoms, invisible passages, and witnessed possibility

## Semantic conventions

Use action models, writing $ag$ for passage along $g$ followed by $a$. Individuals will form a singleton. A relation at $v$ is a profile $R(g)$ of actual extensions on the tuple domains at the targets of arrows out of $v$. Transport is $(gR)(a)=R(ag)$. For propositions the extensions are truth values. Equality is equality of whole profiles, and entailment is rowwise inclusion. In particular, equality of the current extensions alone is not identity.

The domains below are specified recursively in the argument types. At each stage admit precisely the profiles satisfying the indicated restrictions. Application uses the identity row. A lambda abstraction has at $g$ the extension obtained by evaluating its body at the target, with the parameters transported along $g$. The modal clause ranges over all outgoing arrows. We verify closure under this interpretation in each construction.

We use two elementary observations. First, the existential projection $p_X=\exists\bar x\,X\bar x$ of an instantiated atom is a true propositional atom: a propositional split of the projection splits $X$ by conjunction. More generally projection takes self-atoms to self-atoms, since a nonzero relation has possible instantiation and projection commutes with transport. Second, a profile whose every later extension is contained in the direct image of its current extension satisfies the unboxed defining implication for inextensibility. Indeed a tester necessary on each current member covers all those images. If the containment holds also at every transport, the profile is inextensible. These arguments require no availability of arbitrary external testers.

## Surjective substitutions with label-forgetting exits

Let $J$ be countably infinite, disjoint from $2=\{0,1\}$. At the root $r$ the endomorphisms are the surjections of $J\cup2$ onto itself fixing $2$. At each of $b,l$ take the two-element group $K$ as endomorphisms, and from $b$ to $l$ take two copies of $K$. Group composition acts on the group coordinate and leaves the copy unchanged. From $r$ to each of $b,l$ take all assignments $J\to2$, extended by fixing $2$. Precomposition is substitution; postcomposition by any arrow in the exit system leaves the assignment unchanged, changing only its target. There are no other arrows. These rules are associative and have the indicated identities.

At $b,l$ use full profiles. At $r$ require a finite pin $S\subset J$: rows into the same object agree whenever the arrows agree on $S$. Require in addition, for every permutation $\pi$ of $J$ fixing the two values,

$$R(\pi g)=\pi[R(g)]\qquad(g:r\to r),$$

where the action on tuples is transport. There is no extra condition on exit rows.

Transport along $f:r\to r$ preserves the permutation condition and has pin $f[S]\cap J$; exit transports land in full domains. Permutations are automorphisms of current application by the displayed condition at the identity. They preserve modal evaluation by the bijection of outgoing arrows given by precomposition, and preserve quantification because their transports are bijections. Consequently lambda profiles satisfy the permutation condition. They are pinned by the union of the parameter pins: agreement there gives identical transported parameters as whole entities, so evaluation at the common target agrees, including for quantified bodies. This proves closure, with the full-domain verification at the exits immediate. In particular a current extension of a profile pinned by $S$ is invariant under permutations fixing $S$ pointwise.

Every nonempty root proposition splits. In a nonempty row cylinder one can prescribe the value of a fresh index to be either $0$ or $1$, extending the finite prescription to a surjection for a root row or an assignment for an exit row. The test that this index has value $1$ is admitted. Thus the root is atomless.

### Joins and inextensible representatives

Let $X$ be an admitted property at the root, pinned by $S$, and $A=X(1_r)$. Define $U(g)$ as the union of $Y(g')$ over $Y\in A$ and arrows $g'$ into the same target agreeing with $g$ on $S$. This profile is pinned by $S$ and satisfies the permutation condition by postcomposing the indexing arrows. It bounds $A$.

Suppose $V$ is any admitted upper bound, pinned by $T$, and $z\in Y(g')$ occurs in that union. Choose a permutation $\pi$ fixing $S$ and moving the portion outside $S$ of a finite pin of $Y$ off $T$. Then $\pi Y\in A$. Choose $a$ agreeing with $g$ on $T$ and with $g'\pi^{-1}$ on the moved pin. The prescriptions agree on their overlap and extend to an arrow of the required kind. Thus

$$z\in(\pi Y)(a)\subseteq V(a)=V(g).$$

This proves leastness, not merely that $U$ is a convenient upper bound. Complementation gives the required greatest lower bounds (apply the construction to the family of complements, definable by abstraction). At both exits arbitrary rowwise unions work. Hence Boolean Completeness holds necessarily.

For an actual extension $A=R(1_r)$ with pin $S$, define $Y(g)=\pi[A]$ at a root arrow $g$ mapping $S$ injectively into $J$, where $\pi$ is any permutation extending $g|S$. Give $Y$ empty rows otherwise, including at the exits. Invariance of $A$ makes this well-defined, pinned and permutation-equivariant. Its current extension is $A$.

For such a good $g$, each tuple $\pi x$ with $x\in A$ belongs to $g[A]$. Indeed choose a finite pin for $x$ and a permutation $\rho$ fixing $S$ which, on that pin outside $S$, chooses preimages under $g$ of the corresponding values of $\pi$. The values are distinct and outside $g[S]$, so this is possible by surjectivity. Then $\rho x\in A$ and $g\rho x=\pi x$. After a good arrow the same construction describes the transported profile with renamed pin and extension; after a bad arrow the profile is empty, since a collision or a fixed value cannot be undone. The direct-image observation proves inextensibility. In the full exit domains take direct images along all arrows, which compose exactly. This proves necessary Inextensible Comprehension.

### Self-atoms and names

No root relation is a self-atom. At a root endomorphism an instantiated atom would project to a true atom in the atomless root algebra. At an exit assignment the transported profile is invariant under precomposition by the nonidentity group element at that exit. If instantiated, its projection therefore contains both identity and nonidentity rows, and is not an atom in the full exit domain. This exhausts the arrows. Both local self-atom principles hold vacuously.

At $b$ take the proposition supported on the two passage arrows with group coordinate the identity, one in each copy. At either supporting arrow its transport is the identity singleton at $l$, an atom. It is thus a self-atom but is split by the two singleton profiles at $b$. This refutes the necessary principle.

To impose Witnessed Possibility, first fix finitely many instances. For each true existential antecedent choose an actual witnessing tuple. Allocate separate binary words of a common finite length to these instances, using a finite block of indices disjoint from all witness pins. For each name prescribe its profile on the cylinder for a word to agree with its chosen witness for that instance, when specified. Here the cylinder requires the index images to be exactly the indicated fixed values. Outside the prescriptions use empty profiles. The cylinders are disjoint, pinned, invariant under postpermutations, and remain selected under all further composition. Individual names need no prescription. Distinctness within a tuple prevents conflicts. For each instance a surjection can set its word and fix all witness pins. At that arrow the named tuple is literally the chosen tuple, so the pure matrix holds. Pure antecedents do not depend on the interpretations chosen.

Take an ultraproduct over finite sets of instances using an ultrafilter containing every inclusion cone. As in the Henkin ultraproduct of finite binary trees with named witnesses, use the many-sorted presentation with arrows, transports, application and domains; the modal clause quantifies over arrows and each lambda interpretation is verified by its defining first-order instance. Łoś's theorem transfers all the asserted fixed sentences and each schema instance, including the failure at propositional type. This gives a single interpretation for the entire signature.

## Linear cylinders with a doubled passage

Put $G=\bigoplus_{i\in\mathbb N}\mathbb F_2$. Again use stages $r,b,l$, now with endomorphism group $G$ at each stage, one copy of $G$ from $r$ to each later stage, and two copies from $b$ to $l$. Compose by addition, retaining the passage label except that composition from $r$ forgets it. Identities are zero in the endomorphism groups.

Let $H$ be the group of invertible linear changes on finite coordinate blocks, extended by the identity elsewhere. It acts simultaneously on all arrow coordinates, preserving stages and labels. Require finite external support at every type: for some finite coordinate block $S$, every change acting only outside $S$ fixes the profile under the action

$$(hR)(g)=h[R(h^{-1}g)].$$

At $r$ require additionally that rows in each arrow copy depend only on finitely many coordinates of the arrow, uniformly in the argument tuple. There is no cylinder restriction elsewhere.

These recursive specifications are invariant under $H$ (enlarge blocks to include the finite block of a change). Transport preserves external support upon adjoining the coordinates of the transporting vector, and root translations preserve cylinder pins. The external changes are isomorphisms of the entire action system, by induction on types and the composition rules. Hence lambda profiles have external support contained in the union of the parameter supports. At the root, equality of the finitely many pinned coordinates in a given arrow copy gives identical whole transported parameters, by addition and the label-forgetting rule. This verifies lambda closure there too. In particular higher quantifiers range over the indicated supported domains, not unrestricted powersets.

A nonempty root proposition can be split by testing a fresh coordinate in a nonempty cylinder. Every two arrows from $r$ are comparable by postcomposition: translations suffice in the same stage and a passage plus translation suffices between stages. If both disjuncts of .3 failed, there would be arrows witnessing $\Box p\land\neg q$ and $\Box q\land\neg p$ respectively; either comparison contradicts one of these facts. At $b$ the proposition supported on the two zero-coordinate passages is again a split self-atom. The singleton testers and the identity singleton at $l$ have finite external support.

### Rigid codes and represented powers

Call a type low if it is $e$ or a relation all of whose arguments are individuals, including $t$. At every stage the low relational domains identify with the propositional domain. For any fixed finite block $S$ there are only finitely many low entities fixed by all changes outside $S$. Indeed on each arrow copy the orbits are determined by the vector on $S$ and whether its remaining part is zero: finite-block linear changes act transitively on nonzero finite tails. There are finitely many copies. A real structure supported by $S$ would have its zero and every standard successor iterate fixed by these changes, giving infinitely many distinct fixed entities. Thus no low type can carry a real structure anywhere.

For the other types we construct a continuum of rigid entities with persistent distinctness. At each stage and for each $n\ge1$, let $C_n$ consist of the propositions given in **every** outgoing copy by the same indicator of a coset of a codimension-$n$ subspace defined by finitely many coordinates. These are admitted profiles. The families are disjoint, externally invariant, and transport maps each family onto the corresponding family at the target: translation merely translates the coset, and one can translate back, including across either passage. Each family is nonempty at every stage.

For any relational type $\tau$, embed a proposition as the relation of type $\tau$ with full tuple extension on its true rows and empty extension elsewhere. This embedding is injective, natural for transport and equivariant; the tuple domains are nonempty. Now let $\sigma$ be non-low and choose a nonindividual argument position of type $\tau$. For each $D\subseteq\mathbb N_{>0}$ form an entity $E_D$ of type $\sigma$ whose extension at each target consists of the tuples having in that position an embedded member of $\bigcup_{n\in D} C_n$ and in all other positions the canonical bottom entities or the unique individual. These extensions are specified independently of the arrow vector and label. They are externally invariant, and satisfy root pinning with empty pin. Each transport gives exactly the corresponding $E_D$ at the target; moreover the extensions are exactly the direct images of the current extensions, by the onto property of the families. Hence these entities are rigid. Distinct codes remain distinct at every target.

Choose distinct such codes for the members of an ordinary full standard number-and-real structure, using disjoint codes for the two sorts. Interpret its domains, zero, successor and membership by the very same coded sets and graphs at every stage. These profiles are admitted with empty supports and pins, and their extensions are exact direct images along every arrow. In particular the structure is rigid and necessarily satisfies the real-structure conditions: all ordinary relations on the coded carrier are available by the same construction, so the second-order quantifiers there have full standard range on restriction.

More explicitly, for every finite arity $k$ and every ordinary subset of the $k$th power of the coded carrier, use its constant coded graph at all stages. This gives a rigid relation, transported to its corresponding graph independently of the arrow. Take as power predicate the property whose extension at each stage consists of all these graphs. It too is externally invariant, has empty cylinder pin and has exact direct-image extensions. Any admitted relation at any target restricts on the carrier to an ordinary subset and hence agrees there with one of the graphs. This verifies the represented-power requirement simultaneously for every finite arity. Together with the low-type exclusion it proves Second-Order Analytic Necessitism.

## Realizing a split self-atom

The implication uses just one relational constant, as in the
[[signatures|signature conventions]]. Write $p$ for the existential closure
of that constant, or the constant itself at type $t$. Every proposition can
be represented this way when witnessing the pure matrix. For a nonempty
argument tuple use the constant-valued relation, whose existential closure
is necessarily equivalent to its value.

Suppose it is possible that a propositional self-atom is not an atom.
Possibly Witnessed Possibility, applied to that condition on the
existential closure of a variable, gives

$$
\Diamond\bigl(\operatorname{SelfAtom}_t(p)\land\neg\operatorname{Atom}_t(p)\bigr).
$$

Put $B=p\land\Box(p\to\operatorname{Atom}_t(p))$. Wherever the displayed
matrix holds, $B=p$ by 4 and Intensionality. In particular $B$ is possible.
Wherever $B$ holds it is a nonzero part of the atom $p$, hence is itself
an atom. Thus $B$ is a self-atom here. The local premise makes it a strong
atom, so necessarily it is bottom or an atom. This contradicts the
displayed possibility since $B=p$ there and $p$ is nonzero there.

This proves the necessary conclusion at $t$. At any accessible point take a
self-atom $Q$ of any relational type. Its existential closure is a self-atom
by [[atom-instance-proposition]], so is an atom by the scalar conclusion.
Any nonzero $Z\le Q$ has the same existential closure. Thus wherever $Q$
is instantiated, $Z$ is nonzero and $Q$ is an atom, so $Z=Q$ there.
Consequently $Q\le Z$ and $Q$ is an atom.

Single-constant proof by OpenAI Codex, prompted by Daniel Kodsi, 25 December 2026.
