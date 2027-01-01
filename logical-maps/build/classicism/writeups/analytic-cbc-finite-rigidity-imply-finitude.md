# A guard for the numerical codes

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

**Theorem.** Over C assume Analytic Necessitism and either Countable Boolean Completeness or Transversal. With Finite Rigidity this gives Finitude. With Potential Infinity at t it gives necessary Potential Infinity at t.

The key is to use a present Peano system to obtain the real structure. We need no advance guarantee that this system will remain Peano.

Fix a counting type σ, assume Potential Infinity there and write P for the equivalent current Peano condition I* at σ. Let N be its Frege number field, ν = (σt)t, τ = νt and hₙ = λx. x=n for n in N. With Countable Boolean Completeness, take the join J(A) of the hₙ with Nn and An. This is a countable family by the injection hₙ ↦ n.

If Nm and Am, then J(A)m. If Nm and ¬Am, use as an upper bound the predicate λx. ¬P ∨ x≠m. Indeed every n in the join differs from m, so □(P → n≠m) by [Goodsell’s Lemma 4](countable-boolean-completeness-implies-necessity-of-arithmetic.html). Since P holds here, ¬J(A)m. Predicates agreeing on N determine identical joins because their families have exactly the same upper bounds. This is the only change needed in the map’s [join construction](analytic-necessitism-and-countable-boolean-completeness-imply-arithmetic-necessitism.html).

Alternatively use a transversal for coextension of predicates of ν. Let J(A) be its unique representative of λx. Nx ∧ Ax. This also gives the required identity and membership clauses.

In either case the hₙ with their induced zero and successor, and the J(A) with membership hₙ ∈ J(A) iff J(A)n, form a real structure on τ. Pulling tests back along h proves induction. For any property Y on the number labels, take A = λn. Y(hₙ) for fullness. Thus Analytic Necessitism provides a rigid structure at τ that is necessarily a real structure.

* Under Finite Rigidity its number field is finite. This contradicts the injective successor missing zero by the [finite-carrier argument](finite-rigidity-excludes-a-necessary-real-structure.html). Thus no type has Potential Infinity. Each type is finite by the ordinary implication from its Axiom of Infinity to Potential Infinity. Each tuple field embeds by haecceity into the corresponding finite relation type, giving Finitude.
* At σ = t the type τ consists entirely of predicate types over propositions. Apply the [necessary Peano bound](analytic-necessitism-and-potential-infinity-t-imply-possible-infinity-t.html), starting at its section “A bound in the numbers of the structure”. At any site failing Potential Infinity at t, match its unattainable Frege count with k in the transported Peano system. Propositions stay bounded by k there and later. The predicate bound m ↦ (2^m)^k iterated three times bounds τ by a number of that system, contradicting its own longer initial segment in τ. Hence □Potential Infinity at t.

The second step uses the pure t choice of σ. No transfer of the bound to individual types is assumed.
