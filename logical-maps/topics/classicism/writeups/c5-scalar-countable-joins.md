# In C5, countable joins of propositions give countable joins at all relation types

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 26 December 2026.

Fix the type $\sigma$ at which countability is measured. The argument uses just the corresponding instance of scalar Countable Boolean Completeness. Assume □ND at all types. Use [[necessary-nd-implies-bf]] and [[c5-implies-arithmetic-necessitism]]. In particular we have the S5 laws, BF at all types and stability of numberhood. Call an assertion settled when it or its negation is necessary. Equalities, boxes and diamonds are settled. If all current instances of a matrix are settled then its universal and existential closures are settled too, by BF for the universal direction and the actual witness for the existential direction. These rules also apply successively to tuples. All assertions about prefixes below will use internal numbers.

## Recognizing a finite prefix

Fix the Frege numbers N of type ν = (σt)t. If the Peano guard fails, $N$ is finite by the [finite-field argument](plenitude-and-arithmetic-necessitism-imply-countable-boolean-completeness.html#when-the-peano-conditions-fail), which uses neither Plenitude nor Arithmetic Necessitism. Finite joins suffice in this case. Otherwise use the ordinary Peano arithmetic. On N the numerical order is settled, by the sum and number facts of [[c5-implies-necessity-of-arithmetic]] and BF.

Let X be an actual family of τ-relations injecting into N. Read the inverse of its injection as an actual graph F[n,y] on N with one output y of type τ per n, filling gaps by bottom. This requires no selecting operation. We will replace it by a graph with the same current values and settled instances.

Call a binary relation P on ν and τ fixed if every current membership instance is settled. For n in N put
$$
d(n,P) = \forall j\in N\, (j<n \to \forall y\, (F[j,y] \leftrightarrow P[j,y])).
$$
At each n there is a unique fixed Pₙ whose present extension is the current graph through positions j<n and empty elsewhere. Induct from the empty graph and at the successor adjoin the pair (n,y) for the actual output there, by disjoining its tuple haecceity. Fixedness follows by necessary distinctness and necessary identity. Current agreement of two fixed relations gives necessary agreement by BF, hence whole identity. The construction gives a definable current graph n ↦ Pₙ, without requiring that the graph itself be fixed.

Set qₙ = d(n,Pₙ). These are decreasing true propositions. For any fixed P, if its prefix of length n differs now from Pₙ, let i<n be the first differing position. Then
$$
d(n,P) \le q_i\land\neg q_{i+1}.
$$
Indeed agreement of P with Pᵢ through positions below i and disagreement with $P_{i+1}$ at i are settled by the rules above. So matching P through n forces precisely this success and failure, with no requirement that F be functional elsewhere. The same reasoning gives decreasingness.

## Recovering the graph

If the qₙ stabilize, take a true common lower bound u. Then the graph ◇(u ∧ F[n,y]) has settled instances and at current numerical positions gives exactly the current graph. For this last assertion use u ≤ $q_{n+1}$ and fixedness of $P_{n+1}$.

Otherwise the indices i with nonzero drop qᵢ ∧ ¬$q_{i+1}$ are unbounded. Colour them alternately by the parity of the number of strictly earlier such indices. This is ordinary internal finite counting, so both colours are unbounded. Use Countable Boolean Completeness at t to take the join p of the drops of the first colour. The family is countable by associating each nonzero drop with its unique index. Every second-colour drop entails ¬p, since its complement is an upper bound of the first colour. Thus both p and ¬p meet every qₙ. Every competing prefix cell at length n lies wholly on one side, by the first-difference calculation. Consequently the following graph has settled instances and exactly the current outputs on N.
$$
R[n,y]=\exists P\,(\operatorname{Fixed}(P)\land P[n,y]\land\Diamond(d(n+1,P)\land p)\land\Diamond(d(n+1,P)\land\neg p)).
$$
The current $P_{n+1}$ witnesses the intended output. For settledness, fixedness is itself settled by BF and S5. For each fixed P, its displayed membership is settled, and for a nonfixed P the conjunction is necessarily false. Apply BF again to the existential. This is why possible fresh arguments in a prefix test cause no exception.

## Leastness

In either case, with R the resulting graph, put
$$
J[a]=\exists n\in N\,\exists y\,(R[n,y]\land y[a])
$$
on the full argument tuple a. This is an upper bound by the necessary membership of each original output in its slot. For any upper bound Z, at every current n,y the implication from N(n) and R[n,y] to y≤Z is necessary. Its antecedent is settled, and a true antecedent gives either bottom or an original member, with entailment persistent by 4. BF therefore gives the universal implication necessarily, hence J≤Z. This proves the local result. Necessitate the instancewise derivation and apply K, using 4 for the □ND premises, to obtain the boxed form from necessary countable joins at t.
