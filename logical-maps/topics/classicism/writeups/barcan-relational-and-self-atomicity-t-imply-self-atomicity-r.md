# Relational Barcan transfers each form of Atomicity at t to all relational types

Fix a nonempty tuple type and τ the corresponding relation type. For a relation F write U(F) for the actual assertion that F holds of exactly one tuple, and I(F) for existential closure. All three transfer proofs use BF only at input type τ. This is allowed even when some arguments of F have type e.

For nonbottom X of type τ we have ◇I(X) by Intensionality. Hence
$$
 \Diamond\exists F^\tau\,(U(F)\land F\subseteq X).
$$
Indeed a witnessing tuple supplies its haecceity by H and the inclusion is actual. By dual Barcan choose a current F with
$$
 \Diamond (U(F)\land F\subseteq X).
$$
Let w be a scalar atom, self-atom or strong atom, according to the premise, below this possible proposition. Define A pointwise by $A[\bar x]:=w\land F[\bar x]$. Then $A\le X$, $I(A)=w$, and necessarily A has at most one instance. These facts persist by 4 and NI.

Whenever A has this necessary uniqueness and $Z\le A$, we have
$$
 Z=\lambda\bar x\,.\,I(Z)\land A[\bar x].
$$
The forward inclusion is immediate. For the reverse, at every visit a witness to Z is also an A-witness and must equal the displayed tuple. Thus if w is an atom, any such Z is bottom or A, according as $I(Z)\le w$ is bottom or w, and A is nonzero. The argument uses only the necessary uniqueness and the identity $I(A)=w$. At each visit where w is a local atom it therefore gives atomhood of A. So self-atomhood transfers whenever A is instantiated, and strong atomhood gives bottom or an atom at every visit. In all cases A has the required form and is nonzero. The empty tuple case is the premise.

Necessitating each closed instance of this implication and applying K proves the corresponding implications with both premises and the conclusion boxed. In the map the ordinary and self cases are the key new rules. Relational Barcan already implies that every atom is strong.

This adapts [[atomicity-t-and-bf-imply-atomicity|Dorr’s proof for full Barcan]]. The singleton need only be uniquely instantiated on w, so no Barcan instance at e is required.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.
