# Coalesced trees over a countably closed collapse

Necessary countable Boolean Completeness at every relational type, necessary Strong Atomicity, Analytic Necessitism, Necessity of Analysis and Witnessed Possibility can hold together while CH varies. Full relational Boolean Completeness fails at the root.

## The two universes

First work in forcing semantics over L; the descent to ordinary ZFC is explained below. Add ℵ₂ Cohen reals, obtaining M, and then force over M with countable partial functions from ω₁ to ω₂, ordered by extension, obtaining B. The second forcing is countably closed and collapses ω₂ of M to ω₁. Consequently M and B have the same natural numbers and reals, M satisfies ¬CH, B satisfies CH, and every B-countable sequence of members of any fixed M-set belongs to M.

In both universes there are only finitely many infinite cardinalities up to any fixed finite iterate of the power set of the reals. Indeed the Cohen extension has continuum ℵ₂ and GCH at infinite cardinals ≥ℵ₂, by the usual nice-name bound and ccc. The collapse has size ℵ₂ in M, since there ℵ₂ = 2^ℵ₀. It preserves cardinals above that size, and the name bound gives GCH there in B. At ω₁ the bound is (2^ℵ₂)^M, the new ℵ₂.

## Finite trees

Use the extensional terminal models of [the coalesced CH construction](coalesced-two-extensional-ch-models-root.html), one calculated in M and one in B, with individuals the reals. Inside B form a new full root over these terminals. Allow further finite iterations of full roots over finitely many disjoint copies of already constructed trees. Accessibility is reflexive descent, with a unique path to each descendant.

Explicitly, at a nonterminal v individuals are the product of the immediate children's individual domains. At each relational type τ the domain is the product of the full B-power set of the current argument tuples and the children's τ-domains. For t the tuple is empty. Transport is projection, composed along paths. Application reads the current extension; equality is identity of the entire entity. Constants are transported from their chosen root values.

These are again C models: transport respects identity and composition; relational identity is exactly agreement on all tuples at all descendants, by induction down the finite tree. An abstract has the extension given by its satisfaction test at the current node and the abstracts on the projected assignment at the children. The former is available by full comprehension in B; at an M-terminal its entire evaluation is internal to M, with the projected parameters, so Separation there suffices. This verifies closure, application and transport of abstracts at every type, including abstracts with modal tests. The box reads all descendants, as in that coalescence. In particular the added levels require no new closure of the M-domains under tests using inaccessible ancestor parameters.

## Order and countability

At v, a relational entity is equivalently a profile of extensions indexed by the finitely many descendants including v. Entailment is coordinatewise inclusion. A profile with just one tuple at just one coordinate is available, even at an M-coordinate. It is a strong atom: after any projection it is either bottom or still a singleton, deciding every entity against its complement. Every nonempty profile contains one. This proves necessary strong atomicity. The propositional algebras are finite and complete.

The decisive countability check concerns literal Frege cardinalities, not merely their current coextensions. In B, at each fixed type σ and node v there are at most countably many such cardinalities, even allowing infinite cardinalities. Indeed the cardinality abstract of F tests equinumerosity with F. At each coordinate its extension is determined by the cardinality of the transported extension of F calculated in that coordinate's universe: current graphs are unrestricted there, internally to M at an M-terminal and in B elsewhere. The possible sizes form a countable list there. For nonterminals this follows by induction on types from the finite-product domain description and the finite power-set bounds above; terminal sizes are calculated in their own universes. A finite product of these countable lists is countable, and agreement throughout the profile is literal identity. In particular the finite cardinalities used in Ctbl form an at most countable collection.

Thus at any nonterminal an admitted injection as in Ctbl makes the family B-countable. Take its coordinatewise union. At an M-terminal coordinate the enumerated extensions form a B-countable sequence of elements of a fixed M-set, hence a sequence in M. Its union is available there. All other coordinates allow the union outright. The resulting profile is the LUB by coordinatewise inclusion. At terminals completeness holds internally without a countability restriction. This proves every boxed countable-completeness instance.

This argument would be invalid for arbitrary families. For example choose in B a subset of the reals coding a well-order of the reals of order type ω₁, using a fixed pairing of reals. It cannot belong to M. At the root take the property of unary individual profiles consisting of singletons concentrated at one M-terminal, for precisely the reals in that subset. A LUB would have exactly the missing subset at that coordinate: every unwanted point can be excluded by an available co-singleton upper bound. Complementation therefore witnesses failure of Boolean completeness.

## Analysis

At types built solely from t all domains in these finite trees are finite, so there is no real structure. At every type containing e, choose at each terminal an injection of the disjoint union of ω and P(ω) into the domain, internally in the terminal universe. Such injections exist by the type recursion. The label sets are identical in M and B. Lift the labels recursively to the parent by taking the corresponding child entries, with empty current extension for relational labels. These lifts are injective at every descendant.

Give N, S, X and E the actual extensions of the ordinary labeled number-and-subset structure at every coordinate. These profiles exist by the domain description and the internal terminal choices. They are persistent, and each descendant extension is exactly the transported image of the earlier extension, proving inextensibility: any tester necessarily covering the earlier tuples covers every later tuple by lifting it. Both checks apply starting at every node. Distinct labels remain distinct. The structure is necessarily real: the admitted number subsets at each node are exactly the common P(ω), by current fullness or terminal internal fullness. This proves Analytic Necessitism. The same common two-sorted structure, and within-world categoricity, give Necessity of Analysis. But the terminal CH answers differ, refuting both Non-contingency of CH and Necessity of Second-Order Analysis at e.

## Adding Witnessed Possibility

Use the [first-height argument](barcan-r-and-witnessed-possibility-r-imply-possibly-witnessed-possibility-r.html).
For $k$ requests start with the two-terminal tree above and give each
successive root $k$ disjoint copies of the preceding tree as children.
Use a height above all marked heights. The product construction lets
each name have its required value independently in each designated
subtree, including all descendants. This holds at individual type too,
by the projections from each product of child domains.

## Descent and compactness

Use the ordinary many-sorted first-order presentation with worlds, typed fibers, transport, application and constants, the profile-separation and abstract-closure schemes, and the standard satisfaction translation of the displayed principles. The preceding construction gives finite satisfiability of this theory with the other assertions in the construction (the negative schemas have the fixed witnesses at e or et above). Compactness supplies a single Henkin counterpart model. No transitive-model or consistency assumption is needed: the construction is a set-forcing argument over L proving consistency of this syntactically specified theory. A finite formal contradiction in V would already be in L and persist through both forcings, which is impossible. For arbitrary signature size the same argument applies after renaming the finitely many constants in any proposed contradiction. Completeness in V therefore supplies the required model of C.
