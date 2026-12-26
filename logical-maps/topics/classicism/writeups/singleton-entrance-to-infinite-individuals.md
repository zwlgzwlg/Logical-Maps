# Finite entrances and individual infinity

Work in ZFC with the free signature containing a single propositional name. We use the action semantics of [stone terminal maximalist](stone-terminal-maximalist.html). A relational entity has an extension at each continuation, transport restricts these data by composition, and literal equality is agreement on all continuation extensions. Abstraction must admit the table obtained by evaluating the matrix with transported parameters and all target arguments. In particular, one must check closure under terms, not just Boolean closure of proposition tables.

## A. A full two-world expansion

Take the reflexive chain r<s, with one individual at r and countably infinitely many at s. The individual map is any injection. At s use the full one-world model. Recursively, at each relational type τ=σ₁…σₖt put

$D_\tau(r)=\mathcal{P}(\prod_i D_{\sigma_i}(r))\times D_\tau(s)$.

For propositions the empty product is a singleton. Transport projects onto the second coordinate. Interpret names by root entities and their transports.

Application takes the corresponding sections; abstraction takes its current extension and its entire denotation at s. These are independently admitted, including for matrices with quantifiers over the enlarged target domains. This verifies term closure. The coordinates are precisely the continuation extensions, giving the required extensionality and hence the action-model soundness conditions for C.

At either world the entailment order at τ is the powerset order on the disjoint union of the local tuple spaces over its continuations. Every nonbottom entity therefore contains a singleton. Such a singleton is a strong atom: at every continuation it becomes either a singleton or bottom, and in either case entails any given entity or its complement. This proves necessary strong atomicity at all relational types. In particular every propositional atom is a singleton and remains an atom wherever true.

The singleton of the current world witnesses vanishing actuality at each world. Grz holds because a current truth already satisfies the required conditional at every continuation: any later falsity is at the terminal world. For .3, failures of the two boxed implications would give comparable worlds witnessing respectively □p∧¬q and □q∧¬p, which is impossible.

For inextensible comprehension, keep the given current extension and put the empty extension at every strict continuation. At the current world the antecedent in the definition of inextensibility gives the needed inclusion by reflexivity, and elsewhere inclusion is automatic. The same construction works at s and for zero arguments.

All relational transports are surjective, giving Barcan at every relational type. Individual transport need not be surjective. The first Frege numeral counts the universal individual property at r. At s the external set of standard Frege iterates is an admitted inductive property, and every inductive property contains those iterates. Zero counts empty extensions and successor increases the counted finite size by one, as in the [finite cardinality calculation](growing-return.html). Thus no finite cardinal counts the universal property at s. This proves all signs for A.

## B. Generic entrance tables

The decisive change from the old-component construction is to permit fresh relational parameters independently at every possible entrance, while requiring each root table to depend on only finitely many such parameters.

Use the [signature-definable Possibility+ model](coalesced-definable-root-signature.html) K,w for free signatures. For now take a finite nonempty set I of individuals at w, containing the interpretations of the individual names in the signature being retained. Use I as the new root domain. Unfold the old generated component if needed so names transport coherently.

Introduce countably many auxiliary slots at each relational type, not object-language names. For every old point u reachable from w, every map f:I→Dₑ(u) respecting the retained names, and every assignment a of the slots to entities of their respective types at u, add a separate entrance (u,f,a). Its individual transport is f. Include all old continuations of each entrance, with no returns to the root.

At relational type τ admit independently any current extension and a table F(u,f,a)∈Dτ(u) satisfying:

1. F depends on a through a fixed finite set of slots.
2. For every old arrow g out of u, gF(u,f,a)=F(gu,gf,ga), where gu denotes its target and ga is pointwise transport.

Entrance transport reads the table; composites use old transport. These clauses are recursive on argument types for the current extension. Constant-bottom tables and all slot projections are available. A retained relational name uses its old interpretation as table and any current extension.

For term closure take the union of the finite slot sets of the parameters. At an entrance evaluate the term in the old model with the indicated parameter values. Its result depends only on those slots and commutes with old transport by the old term lemma. This includes abstraction over all old arguments and quantification over whole old domains. The current extension is unrestricted. Equality of tables and current extensions is exactly agreement at all continuations, by old extensionality. Thus the construction again satisfies C.

To prove relational Barcan use its existential dual. Suppose a root property U of σ-entities, σ≠e, possibly has an instance. A current instance suffices. Otherwise an instance occurs at an entrance or a composite. By condition 2 the composite can be replaced by the direct entrance with transported data, without changing U's target value. Write b for the witnessing target entity. Change a single σ-slot outside the finite support of U to b. This leaves U unchanged. A root entity whose table projects onto that slot now witnesses possibly satisfying U. This works for every U, not merely definable predicates.

In particular the old component may itself fail Barcan. The argument does not assume surjectivity at an individual entrance; it moves to another entrance preserving the whole tested property. A table singling out an arbitrary bad composite need not be admitted.

The entrance at w with f the inclusion preserves every eligible current tuple. Its old Possibility+ witnesses remain accessible. For the signature with one propositional name take I singleton, giving B. Possible Infinity follows also from the empty-tuple instance, since the full infinite one-world model witnesses consistency. Actual Infinity fails as in A.

## C. External infinity without internal infinity

For each positive n run B with |I|=n. To obtain enough old individuals use the same Possibility+ construction for the signature enlarged by n fresh individual names. Their interpretations are distinct: each pairwise inequality is consistent, hence possible, and equality persists. Retain only the original signature in the entrance construction. Consistency of original formulas is preserved by adding fresh names (equivalently eliminate fresh names from a purported finite derivation using fresh variables). The eligibility test for an original formula mentions only its own constants.

Each finite root admits the standard nth numeral counting the universal individual property, irrespective of its future extensions. This uses the same current Frege calculation as A, not identity of properties with matching current extensions.

Take a nonprincipal ultraproduct of these pointed models over the positive integers. To make explicit why this remains legitimate for C, use rooted unfoldings and the many-sorted first-order coding with worlds, successor order, typed entity bundles with their world projections, transport, and current application. Include the term interpretation operations on typed assignments. Functorial transport, separation by continuation extensions, and the term evaluation and abstraction clauses are first-order schemes in this coding: boxes quantify over successors and typed quantifiers over the corresponding fibers. Łoś's theorem preserves each clause, yielding an action model with term closure, not a claim of full powersets in the ultraproduct. It likewise preserves each fixed object-language sentence at the distinguished root.

Consequently all relational Barcan and signature Possibility+ instances survive. Each external lower bound holds eventually, whereas the negation of the single internal Axiom of Infinity holds throughout. This establishes external infinity, relational Barcan and signature Possibility+ at the ultraproduct root while the internal Axiom of Infinity at e fails.
