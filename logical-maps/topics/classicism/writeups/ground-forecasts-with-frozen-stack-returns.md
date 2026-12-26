# Ground forecasts with frozen stack returns

At the ground point, Functional Choice, Plenitude, necessary Finite Weak Rigidity and necessary Finite Inextensibility hold. The ground and its extension disagree on a first-order analytical sentence as well as on CH.

Work in L, with a free ultrafilter U on ω. Use Boolean-valued forcing adding ℵ₂ Cohen reals, and fix a name for a free ultrafilter V in the extension. Write A for the ground point and B for the forcing layer. Statements about B below are forced statements, not evaluations at an externally chosen generic. In particular CH holds at A and its negation is forced at B.

## Domains

Individuals at both layers are ω, with identity projections. Define the relational domains by induction on type complexity, writing τ = σ₁⋯σₖt and T_A,T_B for the products of the corresponding argument domains (including the empty product).

In B form the one-kind stack algebra K_τ of tables of subsets of T_B, on reduced words in H_i,R with H_i R erased. Equality is agreement of entire rows on a broad tree: a prefix-closed tree containing the root, every return from every node, and V-many entrances from every node. Equivalently one can use unreduced trees and read the rows at reduced words. Stack necessity means truth on such a tree. This is the stack construction of [Arithmetic and continua on stacks with actual worlds](disagreeing-atomic-stacks.html), before adjoining exit coordinates.

Let N_τ be a ground set of names representing all forced members of K_τ, up to forced equality (use bounded-rank names). Put

D_A(τ) = P(T_A) × N_τ^ω / ≡,

where the quotient affects only the second factor, and sequences agree when 1 forces their entries equal at U-many indices. Put D_B(τ) = K_τ × check(D_A(τ)). These definitions are not circular: K_τ uses only lower argument types. All ground sets and maps used in B are frozen check objects. At both layers all internal current extensions are available, using arbitrary first components at A and constant tables at B.

Write z for the B-to-A coordinate. Choose forecast representatives for ground entities a and let J_i(a) be the B entity consisting of forecast i and return coordinate a. Thus zJ_i is literally the identity. Stack shifts in B affect only the table component and always preserve z.

## Semantics and C

For a ground proposition p with forecasts p_i define its box test L_A(p) by current truth and

{i : 1 forces stack necessity of p_i} ∈ U.

For a B proposition q define L_B(q) by stack necessity of its table and L_A(zq). These are definitions on previously constructed domains, not recursive invocations of each other. Forcing is used in the box test, not as ground current truth.

Here are details of the term construction, important because the return coordinate is not an independent disconnected exit. Simultaneously interpret each term at A and B. At B compute its table by the ordinary stack calculation: at word w shift the parameter tables by prefixing w, keep their return coordinates, and evaluate the current row with the full B argument domains. For application take the function's row on the shifted argument and remaining arguments; for abstraction use the body on the shifted assignment extended by the arbitrary local bound arguments. Logical tests use local truth, literal domain equality, local quantification and the box tests above. At A compute the current row by the corresponding local rules, and take forecast i to be the B table calculation on the J_i-projected assignment. The B return coordinate of the term is its A interpretation on the z-projected assignment. Constants can be zero and top.

This recursion computes the B table of a compound term from its proper subterms before assigning the compound's return coordinate. In particular a box test uses the already interpreted operand. Ground interpretations on projected assignments in B are ground maps, since finite tuples of old entities are old.

For precision, the two transport checks are these. At B, residual tables of a term equal its interpretation on the residual assignment, with representatives obtained by prefixing; replacing representatives preserves this calculation on a common broad tree. This follows by induction using the reduced word law, exactly as for the stack with fixed whole-component coordinates in the stack construction. At A, for every fixed finite assignment, J_i of the term value equals the B term value on the projected assignment, forced at U-many i: the tables agree by construction up to representative choice, and the return coordinates agree identically. These checks give substitution and both conversions, first on B tables, then on A forecasts and current rows, then on B return coordinates. They require no common U-large set for an entire argument domain.

Logical equivalence of bodies under the boxed universal test gives equality of abstracts: at A it gives entire current-row equality and forced broad-tree row equality at U-many forecasts, with all B arguments included; at B it gives broad-tree row equality and the A test for the return coordinates. Singleton current tests distinguish whole entities. The box tests preserve finite intersections and imply current truth. For transitivity, a witnessing broad tree supplies witnessing residual trees at its nodes; the return test throughout a projected B stack is the same L_A(p), already true. This gives transitivity at A and then at B. Validity at both layers is preserved by necessitation. Thus the stack verification of C applies with the indicated transport checks; in particular no inference from separate tests on old arguments to universal truth on fresh arguments is being made.

## Functional Choice at A

Given a currently serial relation, choose in the ground a whole output f(a) for every ground input a. For relational outputs form the operation with current row given by the current rows of f(a). For forecast i choose in the extension representatives of the stack tables of all f(a)_i simultaneously. At every word w, on input b and remaining tuple d, use the row at w of f(zb)_i on d. This is an available stack table, and names for these tables can be chosen in the ground. When applied to J_i(a), the argument at every word still has coordinate a. The resulting output table is therefore exactly that of f(a)_i, not merely currently coextensive with it. The current rows also agree, proving whole equality at A. This works for individual inputs as well. Hence Functional Choice and Plenitude hold there.

## Finiteness

Use the [two omission tests](return-series-forecasts.html#the-two-finite-bounds). The following checks explain why they remain valid across the forcing step. Let $F$ at A have distinct current members $x_k$ for $k\in\omega$. For each $k$ we need $U$-many indices $i$ at which it is forced that some tuple in the current row of $J_i F$ returns under $z$ to $x_k$.

For weak persistence use $J_i x_k$ itself. For inextensibility it is forced at $U$-many indices that $J_i F$ is weakly inextensible. If $x_k$ is missed there, take a B tester with full stack table and ground component full except for deleting $x_k$ from the ground current row. Each current member passes necessarily since its return differs from $x_k$ and every ground forecast of the test is full. Yet the return of $J_i F$ is $F$, which fails inclusion there. This proves the required coverage.

At each $i$ take the greatest successful $k\le i$ in the ground if there is one. Use a name for one witnessing tuple and omit it only at the empty stack word in forecast $i$ of a ground tester, leaving everything else full. The selected indices tend to infinity modulo $U$. Since every shift preserves $z$, each fixed ground member passes necessarily. Inclusion nevertheless fails on a large set of forecasts, contradicting weak inextensibility.

Inside B apply the [stack test](disagreeing-atomic-stacks.html#finiteness-and-atomicity) with the frozen component top in both testers. The return from $H_i$ here is the **stack** return $R$. Coverage for an inextensible field follows by deleting a missed tuple only at reduced word $R$. The varying omission is made only at reduced $H_i$. For a fixed original tuple, exclude the negligible set of offending entrance indices whenever the reduced word is empty. This leaves a broad tree, since all returns are kept. Current fullness gives Frege finiteness by finite adjunction in the respective universes. Both bounds therefore hold necessarily, including for the empty tuple.

## Disagreement

At type et use distinct current set codes for numbers and subsets of ω (for example tagged subsets), with the local arithmetic and membership relations. All required current relations on the codes are exactly the internal sets by restriction and constant extension. Hence there is a real structure satisfying CH in the ground, and the forcing layer has one falsifying CH, forced at its current stack root. The latter suffices to defeat the ground box of universal CH; ground current truth defeats the opposite box. Apply [the constructibility test](ground-with-terminal-cohen-extensions.html#analysis-and-the-return-edges) to these same structures. Every ground real is constructible, but a Cohen real in the extension is not. The two opposite universal analytical verdicts thus also fail to be necessary at $et$. The construction uses only sets of fixed finite type in L and its Boolean-valued universe, so needs neither a transitive set model assumption nor any extra consistency hypothesis.

The additional argument is due to GPT-6.3 Astra (OpenAI) in New R-to-T, prompted by Daniel Kodsi, 25 December 2026.
