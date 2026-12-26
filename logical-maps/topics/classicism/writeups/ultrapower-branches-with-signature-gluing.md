# Self-similar ultrapower hierarchies

The construction separates two features of a modal hierarchy. Its future cones can agree with it on every pure sentence, even though the image of its standard numeral orbit does not exhaust the numeral predicate in those cones. The essential point is to use well-founded construction for the addresses and coinductive construction for the relations. Neither construction requires a nonstandard model of set theory.

## Addresses and entities

Fix a free ultrafilter $U$ on $\omega$, and write $J A=A^\omega/U$. Let $L$ be a nonempty set of letters. Products indexed by $L$ below are unrestricted.

Form the least address set satisfying

$$W=\{o\}\amalg (L\times JW).$$

More precisely, iterate the functor on the right from the empty set, taking direct unions along the canonical injections at limits. At $\omega_1$ the union is closed, since a sequence uses only countably many stages. Write $a[w_i]$ for a nonroot address. Each such address has representatives of strictly lower construction rank. Use these for recursion; changing representatives on a $U$-small set has no effect.

The root precedes everything. Off the root, addresses with different letters are incomparable, and

$$a[w_i]\leq a[v_i]\quad\Longleftrightarrow\quad\{i:w_i\leq v_i\}\in U.$$

Recursion on construction ranks defines this order; the order laws follow by the same induction and finite intersection in $U$. In particular the entire part with letter $a$, starting at $a[o]$, has address order the ultrapower of the original order. These are not just the finite-depth addresses.

There is one individual. Define the root domains by induction on types. For a relational type $\tau=\bar\sigma t$, put $A=\prod_j D_{\sigma_j}(o)$, using the singleton product for propositions. Take $D_\tau(o)$ to be the final coalgebra

$$D_\tau(o)\simeq\mathcal P(A)\times (J D_\tau(o))^L.$$

Here is a set construction of this coalgebra. Use trees on $(L\times\omega)^{<\omega}$ labelled by subsets of $A$. Identify trees by the greatest bisimulation: related trees have equal root labels and, for each letter, related immediate subtrees on a $U$-large set of indices. The union of all bisimulations is a bisimulation; identities, inverses and composition show it is an equivalence. The displayed decomposition is bijective on the quotient, by grafting representatives and by the bisimulation condition. Moreover any system of equations specifying labels and successor classes has a unique coalgebra map into this quotient: choose representatives of its successor sequences and unfold, with uniqueness again by bisimulation. Write $E(R)$ for the root label and $R_a$ for a successor class.

## The hierarchy and its closure

At $a[w_i]$ use the reduced product $\prod_U D_\tau(w_i)$ at each type, with application interpreted coordinatewise modulo $U$. Between comparable nonroot addresses use the reduced product of the coordinate projections. From the root to $a[w_i]$ project $R$ to

$$[\pi_{o,w_i}R_i],\qquad [R_i]=R_a.$$

Individual maps are unique. At the root application uses $E$. These definitions recurse on address ranks, using the canonical identifications of reduced products on equivalent representatives. The identity and composition laws follow coordinatewise, including composition from the root by the displayed formula. Every projection is onto: for the root formula lift the desired coordinates by induction and graft their class at $a$; for other projections take coordinatewise lifts. This proves the Barcan formula at every point.

For clarity, regard the hierarchy as a many-sorted first-order structure with addresses, entities in fibers, application, order and projection graphs. A cone is the restriction to the addresses above its base, with that base distinguished. By construction the cone at $a[w_i]$ is the reduced product of the cones at $w_i$: its addresses are precisely the classes of sequences lying above $w_i$ almost everywhere, and the same description works for entities and all structural graphs. In particular the cone at $a[o]$ is an ultrapower of the whole rooted hierarchy. Łoś's theorem applies to this description. Any first-order assertion about the distinguished cone that holds at $o$ therefore holds at every address, by induction on address rank.

Literal equality at a relational type is extensional over the whole future, not merely over the current extension. To see this at the root, relate two trees when their projections have the same extensions at every address. Their root labels agree. If for some letter their chosen successors failed to be related on a large set, choose on that set a distinguishing address and tuple for each pair. The resulting reduced-product address and tuple distinguish the original trees, a contradiction. Thus this relation is a bisimulation. The resulting extensionality assertion transfers to all cones. In particular the tree quotient has not retained any invisible distinctions.

We verify comprehension, including parameters and higher quantifiers. In the structural language let $F(\bar x,\bar b)$ be any first-order test of a distinguished cone with parameters in its base fibers. At the root prescribe for each parameter tuple $\bar b$ the label

$$\{\bar x:F(\bar x,\bar b)\},$$

and for each letter prescribe as successor the class of the same prescriptions for $\bar b_i$, where $[\bar b_i]$ is the projection of $\bar b$ to $a[o]$. This is a coalgebra on the set of parameter tuples. Its map into the tree quotient supplies relations $R_{\bar b}$. At every address the projection of $R_{\bar b}$ has exactly the extension given by $F$ in that cone with the projected parameters. Indeed this holds at the root by definition, and at $a[w_i]$ by the induction hypothesis for $R_{\bar b_i}$ at $w_i$ and Łoś's theorem. The comprehension assertion itself transfers to every cone.

This suffices for the language of C. Quantifiers are fiber quantifiers, modal quantifiers range over later addresses with projected parameters, and an abstraction is specified by agreement at every later address with its defining formula. Induction on syntax now gives first-order structural translations, using the comprehension just proved for existence of abstractions and future extensionality for uniqueness. Constants can be treated as additional parameters. Thus the construction verifies closure for nested abstractions as well as for tests containing modal and higher-order quantifiers.

## Exact images and rigidity

Call a relation exact if at every later address its extension is precisely the tuplewise image of its extension at the base. The following two facts hold in this hierarchy.

First, a tester can be true on all tuples at all addresses except one specified tuple at one specified address. At $o$ this uses the arbitrary root label and everywhere-top successors. At $a[w_i]$ choose the coordinate testers by induction, graft their class at $a$, and use top elsewhere, including at the root. The reduced-product description shows that the sole omission is the specified address and tuple. This assertion also transfers to every cone.

Consequently the exact-images argument of **Entrance to one nonstandard classical arithmetic** applies here: weak rigidity forces exact images, and exact images give rigidity. Explicitly, persistence supplies the forward image condition; a proposed extra later tuple is excluded by the inextensibility test using the single-omission tester, which is necessary on every current instance. For the converse, a test necessary on the current instances holds on every later extension by the image condition. Exactness continues to hold from every later base by composition of projections, giving the leading boxes as well. Thus weak rigidity and rigidity coincide here, including for zero-place relations. The tester used in this argument is an admitted entity, not an arbitrary external predicate on the cone.

Second, every rigid relation at any address has a rigid lift to the root. Prove this by induction on the address rank. At $a[w_i]$ represent the given relation by $[B_i]$. Almost everywhere $B_i$ is rigid at $w_i$, by the cone description and Łoś. Lift these to rigid $C_i$ at the root by induction, filling exceptional coordinates with bottom. At $a[o]$ the relation $C=[C_i]$ is rigid. Prescribe $C$ as the $a$-successor of the desired lift, and take as root extension the full inverse image of its extension under the tuple projection to $a[o]$.

This gives exactly the required image at that branch entrance, by surjectivity. If this root extension is empty, use bottom at every other branch; otherwise use top. Indeed, when nonempty, its image at each different entrance is the entire tuple domain: keep the prescribed $a$-coordinates of a witnessing tuple and independently prescribe its coordinates at the other letter by grafting. Individual coordinates cause no obstruction since there is just one individual. This argument also works for the empty tuple. Top is exact by surjectivity. Hence the proposed lift is exact at every entrance and throughout every branch, and projects to the requested relation at $a[w_i]$.

The lifting assertion transfers to every cone. Rigidity persists under projection, and the lifting assertion gives the reverse image inclusion for the property of being rigid. This property is therefore exact, hence rigid, everywhere. The same holds for the property of being weakly rigid by their coincidence throughout the hierarchy. This proves both necessary rigidity principles.

## The canonical numbers

Use counting type $t$. Its root domain is infinite: already the truth labels along successive constant-index successors of one fixed letter can encode arbitrarily many different binary streams. All current subsets and all current graphs on the relevant domains are available as root labels.

We recall the standard-orbit argument of **Entrance to one nonstandard classical arithmetic**. At a full current extension site with infinitely many objects of the counting type, the successive pure numeral terms have the usual finite-cardinality extensions: zero tests emptiness, and the successor step is the one-element deletion calculation. Finite bijections and the required subsets are available by the arbitrary current extensions. Thus the numerals are pairwise distinct, zero is not a successor on this orbit, and successor is injective there. The property with current extension exactly the external orbit is available and inductive; conversely every inductive property contains every standard iterate. The canonical number predicate consequently has exactly this orbit as its current extension. This argument uses the iterates themselves as entities, not an identification of entities having equal current extensions.

In particular $I^*_t$ holds at the root and hence throughout the hierarchy by cone transfer. But at $a[o]$ the number predicate contains the class $[\underline i]$ of the sequence of successive root numerals, by Łoś. Every root number projects to a constant numeral class, since the numerals are closed pure terms and their interpretations commute with projection. Freeness of $U$ separates $[\underline i]$ from every such class. The number predicate is not exact, so is not rigid. This refutes arithmetic necessitism with its antecedent necessary.

## Two interpretations of the signature

Every closed pure sentence true at the root is true throughout, by cone transfer; applying this also to negations gives agreement on the entire pure theory. In particular pure B holds.

For the first interpretation take a separate letter for every test consisting of a pure formula and a finite tuple of distinct matching constants, plus a spare letter. For each test having a root witness tuple, prescribe the corresponding constant projections at its entrance to be the constant ultrapower classes of those witnesses. Fill unused coordinates arbitrarily. The tree decomposition realizes all these prescriptions simultaneously; the sole individual requires no choice. Łoś gives the tested formula at that entrance. Conversely, a formula possible at the constants has its pure existential closure true somewhere and therefore at the root. Thus possibility at distinct matching constants is equivalent to actual existential truth. Dualization gives Logical Necessity. The converse witnessed-possibility schema follows directly, and modal freedom follows by combining the two actual witness tuples for disjoint tests and using the joint test at their distinct constants.

For the second interpretation take a single letter and give every relational constant the everywhere-top value of its type. The unique individual interprets all individual constants. These interpretations are preserved by the cone ultrapower identifications, so the cone-transfer induction applies to closed signature sentences as well. Every true signature sentence is necessary and hence necessarily possible. This proves signature B without changing the arithmetic argument.
