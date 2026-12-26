# Homogeneous and mixed Boolean models for analytic necessitism and the continuum hypothesis

## Boolean-valued interpretations with and without a designated atom

Two modifications of the full Boolean-valued construction give the separations. The first removes the atom and uses homogeneity to settle the entire closed signature. The second retains the atom but changes the individual domain. The construction with an atom and the forcing calculation for CH are based on **public full-boolean-valued-atom-and-atomless**.

### 1. The common interpretation

For a nontrivial complete Boolean algebra $B$, put

$$D_e=\omega,\qquad D_t=B,\qquad D_{\sigma\to\tau}=D_\tau^{D_\sigma}\quad(\tau\ne e).$$

Interpret every individual constant by zero and every relational constant by the constantly top object of its type, including $1_B$ at type $t$. Interpret application by evaluation, abstraction by function formation, propositional operations by the Boolean operations, and quantifiers by meets and joins over the indicated domains. At every type identity has value $1_B$ for identical domain elements and $0_B$ otherwise.

These are full function spaces at every admitted arrow, including arrows with higher-order arguments. In particular, every abstract, with arbitrary parameters, denotes an admitted function. Beta and eta are literal identities. Distinct functions are distinguished by an argument, recursively down to their output types. Identity is not equality of extensions at a designated evaluation.

The Boolean interpretation validates H: the quantifier rules follow from the order properties of meets and joins, and crisp identity validates substitution. An H-provable equivalence gives equality of Boolean values under every assignment, hence equality of the corresponding abstracts. This validates Logical Equivalence and thus C. In particular,

$$\llbracket\Box P\rrbracket=1_B\quad\Longleftrightarrow\quad\llbracket P\rrbracket=1_B,$$

with value $0_B$ otherwise. Both distinctness schemas hold with value one at every type. The Barcan calculation is

$$\bigwedge_d\Box u_d=\Box\bigwedge_d u_d,$$

since both sides are top exactly when every $u_d$ is top, and bottom otherwise.

Potential Infinity at $e$ also has value one. For each ordinary $k<\omega$ let $h_k$ be the function on individual properties giving the Boolean value of having exactly $k$ instances. Zero is $h_0$, and the deletion definition of successor sends $h_k$ to $h_{k+1}$: deleting one selected instance leaves exactly $k$ precisely in the case of exactly $k+1$ instances. These finite counting identities hold in the Boolean interpretation by the ordinary finite quantifier arguments. The crisp characteristic property of $\{h_k:k<\omega\}$ is admitted and inductive, so the ancestral definition of the numerical predicate includes no other objects. Conversely ordinary induction gives each $h_k$ numerical status with value one. The crisp property of the first $k$ individuals witnesses $h_k$ with value one. This proves even the corresponding realization assertion without the diamond.

### 2. Full analysis and the obstruction to rigidity

We use the following two facts about the interpretation. First, in the Boolean-valued universe for $B$, relations on fixed ground domains range extensionally over all subsets of the corresponding products of ground sets. Indeed, a name for such a subset gives the ground function assigning to each tuple its Boolean membership value. Conversely every such function gives a name. The same argument applies to relations used as injections, bijections and induction tests. Consequently the ordinary full second-order characterization of the natural numbers and the representation of all their subsets in a real number structure are available in the forcing interpretation. This assertion concerns extensions, not intensional identities between arbitrary relations.

In particular, if forcing makes $|\check D_t|$ at least the continuum, the existential assertion of a real number structure at $t$ has value one. A copy of the requisite structure can be put on the available ground carrier in the extension, with its predicates and relations represented by the membership-value functions just described. The same reasoning works separately on the components of a Boolean product.

Second, suppose that a nonzero Boolean component adds a real and that a ground tuple of structure parameters has nonzero value for

$$\operatorname{RigidStr}(\mathfrak R)\land\Box\operatorname{Real}_t(\mathfrak R).$$

For each of its four rigid relations, the leading box on persistence entails that each ground tuple's membership value $u$ satisfies $u\le\Box u$. Thus $u$ is either bottom or top. This uses only the persistence part of rigidity. All four extensions are therefore fixed ground sets, and the boxed real-structure assertion requires them to form a full real number structure with Boolean value one.

Their natural number part is already a standard copy of $\omega$ in the ground universe. Indeed the elementary Peano conditions hold there, and every ground subset is among the induction tests. Equivalently the ground orbit of zero under successor is itself an available induction test. Fix its ground enumeration. The subsets coded by the ground real objects via the fixed membership relation are then all ground subsets of $\omega$. A new real in the indicated component provides an available subset of the number part not coded by any of them, contradicting fullness. This argument is unaffected by any extra necessary-distinctness requirements on the structure.

It follows that every candidate tuple contributes zero to the existential rigid-structure assertion. Whenever the possible-existence antecedent holds, Analytic Necessitism fails, and so does each strengthening by represented powers, independently of the arity bound.

### 3. Homogeneity and a witnessed point

Take $B=\operatorname{RO}(\operatorname{Add}(\omega,1))$. Its cardinality in the ground universe is the continuum: the countable forcing gives the upper bound, and the complete algebra contains all joins from a countably infinite antichain. The forcing preserves cardinals and leaves the cardinality of the continuum unchanged, by the countable-name bound. Thus the preceding existence calculation applies, while the generic real supplies the obstruction to rigidity.

Every automorphism $g$ of $B$ acts on the entire hierarchy. It acts trivially on individuals, by $g$ on propositions, and at an arrow by

$$f\longmapsto g_\tau\circ f\circ g_\sigma^{-1}.$$

These are bijections, preserving application and transporting abstractions. They preserve the identity interpretation and commute with quantifiers by reindexing and preservation of arbitrary meets and joins. All the chosen signature constants are fixed. Induction on expressions therefore shows that the value of every closed signature sentence is invariant under every such automorphism.

The Cohen algebra is weakly homogeneous: given two nonzero elements, choose finite conditions below them and flip finitely many coordinates to make the first condition compatible with the second. Consequently an invariant element cannot have both itself and its complement nonzero. Every closed signature sentence has value zero or one, proving all the required No Contingency instances with value one.

There is a point requiring care: an arbitrary ultrafilter on this atomless algebra need not supply existential witnesses. We now specify the actual designated interpretation.

Take a sufficiently large regular $\theta$ and a countable elementary substructure $M\prec H_\theta$ containing the algebra, the hierarchy and the interpretation data. Use $D_\sigma\cap M$ at each type, restricting functions to the restricted argument domains. Equivalently retain their ground codes with evaluation on these domains. Distinct codes in $M$ remain distinguishable, since a distinguishing argument exists in $M$ by elementarity. Evaluation and the formation of every abstract with parameters in $M$ are closed in $M$ by the same argument. For arbitrary signature size it suffices in this construction to use one interpreted constant per type: replacing every constant by its type's chosen constant preserves denotations exactly.

Compute quantified values by the original quantifier operations on the codes in $M$. These are indeed meets and joins in $B\cap M$ of the restricted instance values: any purported better bound in $M$ would, by elementarity, have a counterinstance in $M$. The operations consequently give the same Boolean values as before for all formulas with parameters in $M$, by induction, including formulas with higher quantifiers and nested abstracts.

For every existential instance with such parameters and value $v$, impose the following dense requirement on nonzero conditions in $B\cap M$: refine below $\neg v$ or below an instance value for some witness in the restricted domain. Density follows by distributivity over the original join, followed by elementarity to obtain a witness and nonzero refinement in $M$. Also impose the requirements deciding every element of $B\cap M$. There are only countably many requirements. A descending sequence meeting them generates an ultrafilter $U$ satisfying them all. Designate precisely the values belonging to $U$.

Existential truth now has a witness, and universal truth is equivalent to truth at every restricted argument, by duality. The quantified inference rules are truth-preserving at this point. This is a witnessed interpretation of C, not an assumption of a complete ultrafilter on the original Cohen algebra. All the closed values calculated above survive the restriction, including the zero values of the two necessitism assertions. Homogeneity was used before restriction; no invariance of $U$ is needed.

### 4. A designated atom and opposite continuum hypotheses

For the second interpretation let $B=\mathbf2\times A$, where

$$A=\begin{cases}\operatorname{RO}(\operatorname{Add}(\omega,\omega_2))&\text{if CH holds},\\\operatorname{RO}(\operatorname{Col}(\omega_1,2^{\aleph_0})\times\operatorname{Add}(\omega,1))&\text{otherwise}.\end{cases}$$

Use the unrestricted hierarchy of Section 1 and designate first-coordinate truth. This projection preserves all meets and joins, so witnesses and the quantified rules are immediate. Changing the individual domain to $\omega$ does not restrict any relation domain or alter the forcing algebra.

At the first coordinate the real structures have ordinary full ground extensions. At the second they have the full forcing extensions described in Section 2. In the CH case the ccc forcing adds $\aleph_2$ reals and the countable-name bound gives continuum $\aleph_2$, since under CH $(\aleph_2)^{\aleph_0}=\aleph_2$. The algebra has at least that many elements. In the other case the countably closed collapse adds no reals and makes the old continuum $\aleph_1$; adding one Cohen real then preserves CH. Again the ground carrier $D_t=B$ is large enough for a real structure in both components. Both choices of $A$ add a real, so Section 2 also gives the two analytic failures here.

Finally full real structures are isomorphic in each component, and the injections and bijections in the CH assertion have the full relational ranges there. The universal real-structure CH assertion and its universal negative therefore have respective values $(1,0_A)$ and $(0,1_A)$ in one order or the other. Neither is top. Both boxes are bottom, refuting Non-contingency of CH at $t$. The crisp identity and infinite-individual calculations of Section 1 hold simultaneously with this failure.
