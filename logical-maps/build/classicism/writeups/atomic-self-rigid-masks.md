# Lifting scalar atoms by weakly rigid parts

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 1 January 2027.

## Two local rules over C

Assume Atomicity at t, Rigid Comprehension and Rigid Power. Either additional condition suffices for Atomicity at every relational type.

1. Every scalar atom is a self-atom.
2. Necessary Boolean Completeness at all relational types.

The first is a weakening of case 1 of [An atom from a rigid part](masked-predicates-lift-strong-atomicity-t.html). In the second, given scalar Atomicity and necessary Boolean Completeness, one may equivalently assume Weakly Rigid Power instead of the two rigidity premises. Indeed, the [label argument](atomic-labels.html) gives Weakly Rigid Power from our assumptions. Conversely Weakly Rigid Power implies Tame Rigidity and Rigid Power, and local Boolean Completeness and scalar Atomicity give Actuality and weak rigid copies, hence rigid copies by tameness.

## Proof

Fix any nonzero relation P of type τ on tuples x. Choose a scalar atom w below ∃x P(x). Take a rigid property A at type τt coextensive with X=wX, where wX is pointwise conjunction. Thus every original wX belongs to A necessarily, and □∀X(AX→X=wX) by weak inextensibility and necessary identity. Let B be the field of weakly rigid parts of A. B is weakly inextensible by Weakly Rigid Power as just noted.

For Z of type τt put

    D_Z(x) = w ∧ P(x) ∧ ∀X(AX → (ZX ↔ X(x))).

For original Z any nonzero D_Z is an atom below P. Indeed for each original X the scalar atom w decides Z(wX), which necessarily agrees with X(x) on D_Z. Thus it suffices to find possibly a Z in B and x satisfying D_Z. Otherwise if every present B-member had D_Z empty necessarily, weak inextensibility would extend this to all possible B-members.

Go where w holds and take a local a with P(a). We need a weakly rigid Z≤A recording the current answers X(a) on A.

**Case 1.** Here w is a true atom. Put ZX = AX ∧ □(w→X(a)). This is persistent and agrees on A with X(a). Suppose T necessarily accepts every present Z-member. In particular T necessarily accepts the constant relation λx.w, which belongs to Z. For a present X in A not in Z, w entails ¬X(a). Thus wherever ZX later holds, w is impossible, so X=wX equals the constant relation λx.w there and TX holds. Thus for every present X in A, □(ZX→TX). Weak inextensibility of A gives Z≤T.

**Case 2.** At the source any two members X,Y of A satisfy

    X=Y ∨ □(◇w → X≠Y).

Indeed w decides X=Y. If w entails equality then X=Y by X=wX and Y=wY. Otherwise any later equality excludes further w by necessity of identity. Both alternatives persist. Extend this disjunction necessarily to all pairs of A-members by weak inextensibility twice, first on Y with X fixed and then on X with the inner universal as test.

At the chosen w-point let Z be the Boolean join of the singleton predicates (=Y) for all current Y in A with Y(a). This family is a property by abstraction, so the join exists there. It lies below A by persistence of A. For a current X in A with ¬X(a), each such Y differs from X and so necessarily differs from X while w is possible. The predicate λV.(◇w→V≠X) is therefore an upper bound, and ZX is false since w holds. The positive answers belong to Z necessarily by the singleton bounds. Hence Z is exact and weakly persistent. A test necessarily accepting every current Z-member bounds all the generating singletons, hence bounds Z. Thus Z is weakly rigid, as required. No later join has to be identified with this join.

This proves both rules. In each case only the original weak inextensibility of B is used for lifting. The target may have new tuples and, in case 2, entirely new tests splitting w.
