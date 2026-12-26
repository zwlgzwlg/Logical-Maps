# Pair-switching fan

Both action models satisfy necessary BF and fail Rigid Rigidity at the root. Work in ZFC. In the first, Strong Atomicity holds necessarily at all relational types. In the second, Mathematical Possibilism holds at the root.

## The discrete fan

There is a root and one ordinary terminal for each $n\in\mathbb N$. There is also a distinguished terminal $\ast$. Each terminal is the same full extensional model on ℕ with no moves except the identity. Root individuals are ℕ. Send them identically to $\ast$ and to terminal n by the permutation $\pi_n$ swapping $2n$ and $2n+1$ and fixing all other individuals. Give individual names zero and its images, and relational names top.

At a relational type take an arbitrary current extension on root argument tuples, an arbitrary whole value at $\ast$, and a sequence of values at the ordinary terminals that is eventually constant. Its eventual value need not agree with its value at $\ast$. Use coordinate projections for the exits.

Each individual is moved at most once. Apply the [whole-value agreement calculation](fans-with-limit-observations.html#agreement-on-whole-values) with the cofinite filter. This is the only restriction on term rows. All coordinates are projections, so evaluation commutes with transport. All local tuples are tested, giving C by equality of profiles.

Every terminal projection is onto. One exceptional sequence entry is allowed, the distinguished value is free and individual maps are bijections. Thus BF holds throughout. Without Stone sinks the [singleton argument](fans-with-limit-observations.html#a-free-middle-row-and-a-prescribed-limit) gives necessary Strong Atomicity.

For a rigid predicate of individuals with current extension E, persistence puts every exit image of E in its corresponding row. Weak inextensibility gives the reverse inclusion by testing with top except at that one terminal, where the tester accepts precisely the prescribed image. If the $\ast$ row were the set of even numbers, E would therefore be that set, and the ordinary rows would be the sets of evens with the nth even replaced by its odd neighbour. This sequence is not eventually constant.

At $\ast$ the set of evens is rigid. Give a tester on predicates of individuals the full extension everywhere except at $\ast$, where it accepts everything except that set. All currently rigid predicates pass necessarily, but the property of being rigid does not entail this tester. It is not even weakly inextensible. Thus Rigid Rigidity fails.

## Adding the Stone component

Apply the [independent Stone sink construction](stone-terminal-maximalist.html) with $I=\mathbb N$ and one individual at each new sink. The old record consists of the value at $\ast$ and the eventually constant sequence. These records include top and bottom, are closed under term evaluation as above, and are fixed independently of the catalogue. Hence the ordinal bound and interval argument give Mathematical Possibilism.

Constant sections project onto each sink domain. Thus necessary BF still holds. The tester at $\ast$ extends by top at the new sinks, so Rigid Rigidity still fails.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 26 December 2026.
