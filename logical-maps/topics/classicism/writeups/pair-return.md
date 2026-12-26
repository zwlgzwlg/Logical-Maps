# One extra pair after a folded return

This variant of the [folded return](folded-return-atom.html) can preserve every scalar atom at every site and still split a higher atom where it is occupied.

Work in ZFC. Use the same three kinds R,S,K and the cofinite convention of that model, with the following changes. Drop the time shifts at K. Individuals at R and S are natural numbers. At K add two new ones. The map u from S to K is inclusion, the return from K fixes the numbers and sends both extras to zero. The auxiliary involution at K exchanges the new individuals. It acts trivially at R and S.

At each relational type let $E_i$ be all rows on the already constructed tuples of kind i. Write $E_K^+$ for the rows invariant under the involution acting on the argument tuples. Use
$$
 D_R= E_R\times((E_S\times E_K^+)^\omega/\mathrm{Fin}),\qquad
 D_S= E_S\times E_K^+\times D_R,\qquad
 D_K= E_K\times D_R.
$$
The involution acts on K by relabelling the first row and fixing the return. At S the exit drops the S row. Both returns read the last coordinate. An entrance n from R reads the two rows at n and keeps the original object as its return, with identity transport on numbers. Interpret names by zero and tops.

The term construction in the original proof now uses one K row, with no shifts. The involution commutes with K evaluation by relabelling the arguments bijectively, and with return since the return data are fixed. In particular a K abstraction computed with u-images as parameters has invariant extension, even though its bound variables range over all K objects. Thus every prescribed entrance and u-projection qualifies. The cofinite comparison uses equality of entire rows exactly as before. All tuple singletons are available as local extensions, and identity is equality on all these rows modulo the indicated filter. This verifies C.

At R apply the [two return tests](descending-star-returns.html) with the cofinite filter and two rows per index. The returns agree along u, and the K return is invariant under the involution. Thus the two row prescriptions give Functional Choice and Gallin Extensional Comprehension. For the finite bounds use the S entrances. The S tester has full S and K rows with a return omitting one current tuple only. The R tester omits the chosen fibres in the S rows and has full K rows. Thus Finite Weak Rigidity and Finite Inextensibility hold at R. The separate failure of Finite Weak Inextensibility there follows as in the [folded return](folded-return-atom.html). Current-only copies at every site give Weakly Inextensible Comprehension. The current bit witnesses Strong Actuality throughout.

At t the extra restriction has no effect. The cofinite entrance factor has no atoms. An R atom is current-only and transports to the return factor alone at S and K. At S and K a scalar atom therefore occupies exactly one of the available independent bits, namely S current if present, K current or R current via return. Each projects to another atom or zero, proving necessary Atoms are strong atoms at t. At S however the individual property occupying only its K row and there holding of exactly the two new individuals is an atom, by transitivity of the involution on the pair. Its image at K is instantiated and splits into two singleton rows. Thus even necessary Atoms are self-atoms at relational types fails at R.

## Choice and the scope of the finiteness bounds

The R property full in the current and S rows with the extra pair in every K row is necessarily inhabited. Any necessarily singleton subproperty would have to select a singleton of this pair in cofinitely many K rows, impossible since each such row is invariant. Thus Intensional Choice fails at R. Similarly the K row of a proposed Modal Well-Ordering at e cannot be a linear order, as the swap would interchange its comparison of the two individuals.

The finiteness signs at R are local. At K take the property of unary relations on individuals with return bottom. Use the returning predicate expressing equality to bottom. This is infinite since the local extension of the unary relation can vary freely. Its image at every later row is precisely the singleton of bottom. The resulting table is rigid by the exact image test. Hence the four necessary finiteness bounds fail.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.
