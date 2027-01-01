# Alternating observations with extra branches

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 1 January 2027.

There are two sites A and B, one individual, and all relational constants top. Both can reach each other. At any relation type write U and V for the powersets of the local tuple domains at A and B. These domains are already defined at the argument types.

An A entity is an eventually constant sequence of pairs (U_i,V_i) indexed by the ordinary naturals. Evaluate U_0. Write s for its tail, z for its eventual pair and c(z) for the constant A sequence. A B entity is a current V entry and three **independent** A entities. B has three arrows back to A reading the respective entries. Use one arrow from A to B. Its value on x is

* (V_0, sx, c(z), c(z)) in the first case,
* (V_0, sx, sx, c(z)) in the second case.

Include all finite paths. At either site evaluation of every term commutes with the displayed maps. In detail, at A compute pairs at successive ordinary positions by evaluating at the tail assignments and their B images, using every local tuple at a binder. At B compute the current extension and evaluate at each of the three A assignments. The A definition at the given term uses only previously defined subterms. The sequence settles because the finite parameter list settles. After it settles, all three B continuations use the same constant A assignment. Thus the eventual pair computes exactly the constant continuation prescribed by the A rule, and the tail computes the ordinary continuation. This proves commutation, also for sections, hence substitution and conversion. Singletons at the current position are free. All sequence positions and all B entries are observed on paths, so H-equivalent bodies have identical abstracts. This verifies C. Mutual reachability gives Pure B.

At A the order at each type is coordinatewise inclusion. The ordinary path reads every position, and the additional branches just read eventual entries. Thus the atoms are exactly the single-tuple singletons at an individual position. At the point of occupation such a singleton has become a current-only singleton. Hence it is a self-atom. Conversely a nonzero relation other than such a singleton has either two tuples in one position or two occupied positions. At the first of these positions on the ordinary path it is instantiated and divisible. This proves both local self-atom assertions.

In the first case, on entry to B a later singleton occupies just **one** A entry and is still an atom there. The B order is the direct product order. A present B singleton stays a singleton and all other possibilities are zero or another A singleton on continuation. This proves Strong Atomicity at every relation type at A. Yet at B put a propositional current-only A singleton in two of the A slots and nothing elsewhere. This self-atom splits at B and is an atom whenever true. This refutes necessary Self-atoms are Atoms.

In the second case the same B failure holds, but now the A singleton at U_1 already divides on entry to B, since both first slots have the A singleton. Nothing smaller than the original atom is nonzero. This refutes local Strong Atomicity at t, while preserving both assertions about self-atoms at A.
