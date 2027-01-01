# Persistent comparison of atoms

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

**Theorem.** Local Strong Atomicity at t, local Self-atoms are Atoms at t and local Rigid Comprehension entail necessary .3 and consequently necessary Self-atoms are Atoms at every relational type.

Take a rigid property A whose present members are exactly the strong propositional atoms. Necessarily every A-member decides every proposition by entailment, since this is necessarily true of its current members and A is weakly inextensible. The necessary cover
$$
                        \Box\exists a(Aa\land a)
$$
holds. Indeed, if its matrix could fail, some current strong atom below the failure would itself belong to A necessarily by persistence. This contradicts nonzeroness.

Any two current members a and b satisfy
$$
                 a\le\Diamond b\quad\text{or}\quad b\le\Diamond a.
$$
Otherwise by atomhood each excludes the very possibility of the other. Thus their union splits, yet is a self-atom. Whenever a holds, b is impossible there and the union is just a, an atom there. Likewise wherever b holds.

The disjunction persists since either disjunct does. Hence it holds necessarily of all pairs from A. Explicitly for each current a apply weak inextensibility of A on b to the comparison. Apply it again on a to the resulting universal statement on b.

At any visit take a possible proposition p. Some current A-member meets p, since otherwise weak inextensibility there gives necessary disjointness from p of all A-members, contrary to the cover. This member is nonzero and entails p by decision. Failure of .3 would give two possible propositions each excluding the possibility of the other, by taking $\Box u\land\neg v$ and $\Box v\land\neg u$ from a counterinstance. The corresponding members of A would contradict comparison. This proves necessary .3.

The map's [transfer from .3](modal-dot-three-implies-self-atoms-are-atoms-r.html) uses arbitrary tuple types. The proof above adapts the [rigid stock](strong-atomicity-and-rigid-comprehension-imply-necessary-strong-atomicity.html) argument. The local comparison alone would not give the result. In [the central construction](proof-central-cantor.html) the current hypotheses on atoms both hold and .3 fails later.
