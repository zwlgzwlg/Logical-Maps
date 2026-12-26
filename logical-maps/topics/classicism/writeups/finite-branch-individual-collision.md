# Sharp signature boundary of the Barcan argument

If all nonlogical symbols are relational, BF at relational sorts and Witnessed Possibility imply Possibly Witnessed Possibility. Apply the final proof in [the witnessing argument for trees](barcan-r-and-witnessed-possibility-r-imply-possibly-witnessed-possibility-r.html), which uses only BF at the variable types matching the requested constants.

For any allowed signature containing an individual constant d, this implication fails even for necessary BF at relational sorts. The following countermodel has that explicit signature scope. It answers uniform map questions only where a counterexample in one allowed signature suffices.

Decorate each leaf of the finite binary tree by a private chain Y → Z, with the unique ancestor arrows and no other arrows. Take singleton individuals {a} at all tree vertices. At Y take {a,b,c} and at Z take {a,u}, keeping a fixed and mapping both b and c to u. All arrows from tree vertices preserve a. Use full domains at every relational sort.

All points see finite partial orders, giving necessary Grz by maximal occurrences and necessary Vanishing Actuality by identity singletons. The factors are finite. Restriction to any descendant is onto at every relational sort, by arbitrary extension of the rows on the descendant's subtree. The argument applies also to relations with individual arguments. Thus BF holds necessarily at relational types, with no assertion at e. The same restriction maps take a singleton row with a single tuple to either another singleton of that form or bottom. Hence every relational atom is necessarily strong, and all relational types are necessarily strongly atomic.

Apply the first-height argument from [the witnessing argument for trees](barcan-r-and-witnessed-possibility-r-imply-possibly-witnessed-possibility-r.html). All root witnesses to be copied into the disjoint selected subtrees are at ordinary tree vertices, so their individual coordinates have the uniquely available value a. Relational tables can be copied in full. This yields each finite list of Witnessed Possibility instances.

The fixed pure matrix Q(x) says that some y is distinct from x and could become identical to x. At Y this holds of b, with c as witness. But d denotes a throughout. Nowhere is it possible for any locally different individual to become a. Thus ◇∃x Q(x) and □¬Q(d), uniformly in the list. Henkin compactness gives the stated full countermodel.

The fixed assumption is nonvacuous for the usual signature with a relational and an individual symbol. See [[signatures|the signature conventions]] and e.g. [[coalesced-definable-root-unary-signature|the coalesced definable root with a unary signature]] for explicit signature scoping.

OpenAI Codex, prompted by Daniel Kodsi, 24 December 2026.
