# Boolean meets, inextensible comprehension and rigid powers

Boolean Completeness and Tame Rigidity give Inextensible Comprehension. The proof uses Tame Rigidity only for the meet constructed below, at the original type and point. The model in the second part satisfies even necessary Boolean Completeness and necessary Weakly Rigid Weak Rigidity, yet fails Rigid Power.

## The comprehension theorem

Write WR for weak rigidity. Given E of any relational type, use Boolean Completeness to take the meet A of the admitted property of tests T satisfying ∀x̄(E[x̄] → □T[x̄]). For each current E-tuple its tuple-haecceity is a lower bound, hence lies below A. In particular E is currently contained in A, and each E-tuple necessarily belongs to A.

To see that A itself is weakly persistent, note that λx̄.□A[x̄] is one of the tests defining A, by 4. Weak inextensibility follows because any test necessarily accepting the current A-tuples is among the tests defining A. Thus WR(A). Tame Rigidity therefore makes A rigid.

Define the proposition D and relation Y by

$D:=\forall T((\forall\bar x((A[\bar x]\land E[\bar x])\to\Box T[\bar x]))\to A\le T)$,

$Y[\bar x]:=A[\bar x]\land(D\to E[\bar x])$.

Currently D holds by the meet construction, so Y and E are coextensive. Necessarily Y ≤ A. At any future point where D holds, a test necessarily accepting the current Y-tuples entails A's inclusion in it by D. Where D fails, Y is currently coextensive with A, so the same conclusion follows by weak inextensibility of A. Consequently Y is inextensible. This uses no identification of Y with A and no choice of representatives. It also covers the empty tuple. For each fixed tuple the argument uses only the corresponding Boolean completeness and Tame Rigidity instances. Necessitating the discharged implication and using K yields the version with both premises and the conclusion boxed.

## A separating model for the power implication

Let B be the complete Boolean algebra of regular open sets of Cantor space, and $b_n$ the clopen event that coordinate n is 1. For every ordinary subset S of ℕ,

$\left(\bigwedge_{n\in S} b_n\right)\land\left(\bigwedge_{n\notin S}\neg b_n\right)=0$.

Indeed no nonempty open set fixes the entire sequence.

Terminal domains. Use separated complete B-valued sets $D_\sigma$ with Boolean equality δ. Individuals are B-partitions of unity indexed by ℕ, with $\delta(a,c)=\bigvee_n(a_n\land c_n)$. For each relational type ρ=σ̄t take all maps u:∏$D_\sigma$→B respecting Boolean equality, meaning δ(a,c)≤(u(a)↔u(c)), using coordinatewise conjunction for tuple equality. Put $\delta(u,v)=\bigwedge_a(u(a)\leftrightarrow v(a))$. In particular $D_t$=B. These definitions are inductive on type.

Every domain admits mixing over any Boolean partition ($d_i$): given objects $a_i$ there is a with $d_i$≤δ(a,$a_i$). For individuals mix each coordinate. For predicates mix each function value, taking the join of its intersections with the $d_i$. These constructions preserve the domain conditions.

Use one terminal site for every ultrafilter U of B, with domain $D_\sigma$ modulo δ∈U and application by evaluation modulo U. Each site sees only itself. Boolean truth calculations descend correctly to these sites, including quantification: every equality-respecting B-valued predicate attains the join of its values, by refining the covering values to a disjoint partition of their join and mixing witnesses (use an arbitrary witness on the complement). Thus existential truth modulo U is witnessed in the quotient, and universally quantified truth is handled by negation. In particular two predicates are equal in the quotient exactly when coextensive there.

Root domains. Individuals at the root are $D_e$. At each relational type ρ an object is an arbitrary pair (E,u), with E any subset of the product of the already constructed root argument domains and u∈$D_\rho$. For propositions E is a bit. At the root use E for evaluation. Transport to U is $[u]_U$, and individuals transport to their own classes. Write π for the map to the terminal B-valued component, the identity on individuals. Each π is onto.

Verification of C. Use the reflexive root with arrows to all terminal sites. Application takes sections of both components. Abstraction takes the actual extension at the root and the Boolean-valued abstraction at the terminals. The latter respects Boolean equality by induction on terms: application respects it, Boolean operations and quantification preserve it, and terminal necessity is identity. The mixing calculation above gives the quantifier step for transport of terms to every quotient. Thus the two components of every abstraction are admitted, and substitution, beta and eta follow by evaluation and sections. Interpret names by fixed objects and their projections. Current predicates separate root objects. Terminal separation follows from Boolean equality and the quotient calculation. Necessary coextension at the root means equality of current rows and equality of terminal components, since all ultrafilters together detect Boolean inequalities. This gives Intensionality and the identity clauses of C. The modal clauses are the ordinary reflexive transitive ones. No full external powerset assumption at a terminal quotient is required.

Necessary inclusion at the root is componentwise inclusion, with pointwise Boolean order on terminal components. Consequently arbitrary external families have meets at the root, hence so do admitted properties. At terminals the modality is trivial and the meet of a property X is given by λx̄.∀w(Xw → w[x̄]). This proves even necessary relational Boolean Completeness.

## Calculation of weak rigidity

For a root tuple set E put

$j(E)(a)=\bigvee_{c\in E}\delta(a,\pi c)$.

This is an admitted terminal predicate. A root relation (E,u) is WR exactly when u=j(E). Indeed weak persistence requires u≥j(E). The test (E,j(E)) then forces the reverse inequality by weak inextensibility. Conversely this pair passes every required test by the definition of j. At terminals every relation is rigid, so root WR also equals rigidity.

We must verify WR of WR itself at every type. Its root row consists of the pairs (E,j(E)), and its terminal component is top. We show that the Boolean join of the singleton predicates of all j(E) is top.

Fix any terminal predicate u and put $b=\bigvee_a u(a)$. Choose a₀ with u(a₀)=b by mixing. Let S consist of all terminal tuples c with b≤u(c), and take E=π⁻¹[S]. On b, j(E) agrees with u: one inclusion follows from equality-respect. For the other, given a, mix a on u(a) with a₀ on its complement. The resulting tuple belongs to S and agrees with a on u(a). On ¬b, u agrees with j(∅). Hence δ(u,j(E))∨δ(u,j(∅))=1. The same calculation works for nullary predicates. The characterization of WR now proves the required property at the root, and it holds trivially at all terminals. This verifies the boxed schema, not just the instance used below.

## The failed exact power test

Let F be the rigid unary predicate on individuals whose current members are exactly the constant partitions naming ordinary naturals. Its terminal component j(E) is top, since every individual is a partition of unity.

The current members of P(F)=λX.Rigid(X)∧X≤F are precisely the rigid pairs obtained from ordinary subsets S⊆ℕ of these constants. Their terminal components are the Boolean characteristic predicates $\chi_S(a)=\bigvee_{n\in S}a_n$. At every terminal P(F) is top.

Define the terminal predicate $\gamma(a)=\bigvee_n(a_n\land b_n)$. For every S, $\delta(\gamma,\chi_S)=0$: evaluation on constant individuals bounds that equality by the zero meet displayed above.

Now take the admitted root test with current row exactly that of P(F) and terminal component $v(z)=\bigvee_{S\subseteq\mathbb N}\delta(z,\chi_S)$. It necessarily accepts every current member of P(F), but v(γ)=0. Thus P(F) is not below this test. It fails weak inextensibility already at the root, despite rigidity of F. This refutes both the unboxed and boxed power conclusions in the stated model.
