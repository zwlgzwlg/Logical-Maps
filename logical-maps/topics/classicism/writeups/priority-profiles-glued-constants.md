# Priority profiles with glued constants

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.

Work in ZFC with any set-sized signature $\Sigma$. We extend the [priority profiles](priority-profiles.html) by allowing a new kind of letter. This permits one interpretation of all the names witnessing Logical Necessity.

Use the [extension by compulsory letters](priority-profiles.html#compulsory-letters-and-whole-components)
with one individual, no extra coordinates and a letter $G_A$ for every
sentence $A$ of the signature. Each $G_A$ acts on classes because it is
mandatory. Names are treated as additional free parameters in the shift
law. Only pure closed sentences are guaranteed constant profiles.

## Choosing the name assignments

For each sentence $A$ realizable in this pure model by assigning its constants, fix one such assignment, extended to the other constants by defaults. For other sentences take default assignments. For every relational name $c$ choose raw representatives $p_{A,c}$ of these prescribed values. Give $c$ any fixed extension on words with no new letter and set
$$
 P_c(wG_Au)=p_{A,c}(u)
$$
when $w$ has only indexed letters. Before the first new letter every indexed letter fixes the whole residual, so the displayed prescriptions satisfy all three laws there. Afterwards the laws hold in the chosen raw profile. This proves admission without a common cutoff across the prescribed values.

If a pure matrix $P$ has actual witnesses, then $A=P[\bar c]$ is realizable for distinct matching constants. After the mandatory $G_A$ it is true with the prescribed denotations and hence possible. Conversely a possible $P[\bar c]$ must be true at some word, since otherwise its negation holds on the full tree. The shifted representatives at that word give actual witnesses in the fixed domains. This proves the dual form of Logical Necessity for every instance, including the empty tuple.

## Further consequences

The stack proof gives necessary Finite Weak Inextensibility since a
letter $G_A$ ends every omission. The same convention for death gives
the two-hat argument and the other [shared conclusions](priority-profiles.html#compulsory-letters-and-whole-components).
At $e$ there is just one individual, so even the second Frege numeral
has no possible instance. Two unmatched returns can settle a bit in
opposite ways, refuting .2. The parity argument against Irrecoverability
also refutes Grz.

For the following application use the stack tests $P_C$ for a single
exposed frame with label in $C$, and partition the naturals into infinite
blocks $B_k$, as in the countable-join proof.

The assignment $C\mapsto P_{\bigcup_{k\in C} B_k}$ injects the power set of the naturals into $t$ by the same first-row test. Thus there is room for disjoint copies of the numbers and their subsets. Full current extensions supply successor and membership, giving a real number structure. Every such structure has an infinite number field. Rigidity would make that field weakly inextensible, contradicting the tester above. Hence [[analytic-necessitism]] and [[second-order-analytic-necessitism]] both fail at $t$. Both hold vacuously at $e$, where even the successor axioms are impossible. The sentence principles [[necessity-of-analysis]] and [[necessity-of-second-order-analysis]] hold since full current relations give categoricity and every closed pure sentence has a constant profile.
