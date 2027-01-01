# A new cut after a bijection on individuals

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

**Claim.** ND, Atomicity at every relational type, necessary Boolean Completeness at every relational type and Necessity of Second-Order Analysis together do not give Rigid Power. The construction uses ZFC. The individual field is rigid. Every move rearranges the individuals bijectively. A rearrangement can nevertheless miss a cut of the individual order. At the intermediate site a single test detects the omission, whereas at the initial site every independent row has atoms.

## Pins and changes of coordinates

Partition the rationals strictly between zero and one into three dense sets U⁺, V and D. Use U = U⁺ ∪ {0} for individuals, and distinguish a cut c in V. Let G consist of order automorphisms preserving the three sets, extended to fix 0. A pin is a finite subset of U ∪ V. In particular it cannot contain a member of D. A pin fixes an object if its pointwise stabilizer in G fixes it. Finite colour-preserving order matches fixing 0 extend to G by back and forth.

For each b in D choose an increasing bijection $l_b$ of the ordered set sending U onto U, V onto V minus c, b to c and D minus b onto D. Match the three dense sets separately on either side of the marked point. Write $g_b = l_{gb}g l_b^{-1}$ for g in G. Then $g_b$ belongs to G, fixes c, and $(fg)_b=f_{gb} g_b$.

On every G-set of pinned objects put $k_b$ x = a x for any a in G agreeing with $l_b$ on a pin of x. This is well-defined by taking the union of two pins. On any finite list one a works throughout. Thus $k_b$ is injective and commutes with every equivariant finitary operation, by including the result on the list. Also $k_{gb}(gx)=g_b k_b x$, by matching on a pin.

## Three rows and the intermediate site

Use the cycle R → A → S → R and its finite composites. The middle step has one arrow $h_b$ for each b in D. On individuals use identity, $l_b$ and identity respectively. The first and last maps are called i and j. At a relation type let $T_R$, $T_A$ and $T_S$ be the already constructed tuple sets. Use direct actions on sets, components and tuples. Write $\mathcal P_0$ for pinned subsets. Define the domains in the displayed order, with the first component the current extension.

$$
\begin{aligned}
 R &= \mathcal P_0(T_R)\times\mathcal P_0(T_A)\times\mathcal P_0(T_S),\\
 S &= \mathcal P_0(T_S)\times R,\\
 A &= \mathcal P_0(T_A)\times\{v\in S^D:v\text{ is pinned}\}.
\end{aligned}
$$

The action on families is $(gv)_{gb} = g_b v_b$. This is an action by the composition law above. Write z(r)=(L,r) for r=(E,F,L) in R, and z(x)=x on individuals. This equivariant map is only an aid to computing the third row. The actual arrows on relations are

$$
 i(r)=(F,(k_b z(r))_{b\in D}),\qquad h_b(H,v)=v_b,\qquad j(L,r)=r.
$$

Covariance of $k_b$ makes i equivariant, so every pin of r pins i(r). Also $h_{gb}(gx)=g_b h_b x$, j is equivariant, $h_b i=k_b z$ and $j h_b i=k_b$. These identities hold on individuals too.

Read current operations by the ordinary clauses at each site on its full local domains, using the body at all local arguments for abstraction. At R use for the other two rows the A and S current calculations on parameters mapped by i and z respectively. At S give the result the R denotation on returned parameters as tag. At A take as its b-entry the whole S calculation on $h_b$ parameters. Thus the current calculations need only proper subterms, and one then builds the R, S and A results in that order. Use 0 and top for constants.

By induction all current operations are equivariant, including quantifiers and identity. Hence the whole results are equivariant by the stated arrow laws, using the family action at A. This proves admission with the parameter pins. Term calculations commute with j and $h_b$ by construction, and with z by its current row and jz = identity. For i the current row agrees by construction. At entry b the S calculation on $k_b$ z of the parameters agrees with $k_b$ of the S calculation on their z-values by finite matching, exactly as needed. This establishes naturality, sections, substitution and both conversions. All current singletons are available. Any difference at A is current or detected from one S. At S it is current or detected from R. At R a third-row difference is seen after $h_b$ i, since the same permutation implements $k_b$ on the two z-values, and a second-row difference is seen at i. This gives intensional separation without circularity, and rowwise theorem equivalence gives Logical Equivalence.

## ND, Atomicity and completeness

Every path from R is injective since every full circuit acts by $k_b$. This proves local ND. The relation order at R is coordinatewise inclusion. Forward comparison sees all three rows, the third by the same permutation argument. Conversely comparisons persist through any number of full circuits since each is implemented on any two given objects by a common permutation. At S the order is current inclusion and the R order on tags. At A it is current inclusion and the S order at each b. At all three sites any pinned family has its coordinatewise union, since the action preserves unions and any pin of the family pins the union. Thus Boolean Completeness holds necessarily. At R a singleton in any occupied row, empty elsewhere, gives an atom at every relational type.

## The missing cut

Every pinned E ⊆ U has the following representations.

$$
 R(E)=(E,E,E),\qquad S(E)=(E,R(E)),\qquad A(E)=i(R(E)).
$$

The action of $k_b$ on the pinned subset E gives $l_b$[E]. Indeed membership in E is constant on each interval determined by its pin, apart from pinned points, by transitivity on each interval. A permutation matching $l_b$ on that pin therefore carries the entire subset correctly. So all three representations have exact images along every arrow, including $h_b$ A(E) = S($l_b$[E]). This proves rigidity by persistence and weak inextensibility at each step. Two weakly rigid coextensions are equal by testing each against the other, so these are all the rigid individual properties.

The universal individual field is rigid. At S let Z be the rigid representation of the cut below c. It is not the $h_b$-image of any rigid individual property at A, for any b. Its inverse extension would be the cut below b, which has no permitted pin, since an individual can be moved across b while fixing any such finite pin.

At A take a tester on individual properties full currently, with entry at every b equal to the S tester omitting just Z currently and with top return tag. Each $g_b$ fixes c and hence Z, so this family is pinned even by the empty pin. Every present rigid part passes necessarily, whereas Z fails at S. Thus the property of rigid parts of the universal field fails weak inextensibility at A. The same property at R enters A by term commutation, so it is not rigid at R. The use of A is essential to this argument for local Atomicity. The tester there need not be available on entrance from R.

## Analysis

At every site the current interpretation admits every pinned subset or graph by setting unused components empty. Any current real structure has a common finite pin for its data. This pin fixes each of its ordinary numeral iterates individually. Their set is therefore admitted, so induction leaves no other numbers. All subsets of those numbers are now available. Fullness and extensionality give exactly the ordinary reals, each fixed by the same pin. Every relation on finite tuples of these carriers is likewise admitted. All such structures therefore agree on every second-order analytical sentence, giving the required modal conclusion.
