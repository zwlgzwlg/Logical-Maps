# Propositional atomicity and Plenitude with contingent CH

There is a model of C in which Plenitude and necessary Atomicity at type $t$ hold, but Non-contingency of CH fails. The construction uses homogeneous forcing differently from the full Boolean-valued model with one atom and an atomless component. Only invariant names are admitted as future extensions of ground relations. A separate return component allows ground operations to be represented without requiring the future evaluation to have the same extensions as the ground evaluation.

## 1. The forcing

Work in ZFC. If CH holds, use $P=\operatorname{Add}(\omega,\omega_2)$. If CH fails, use the countably closed collapse of the ground continuum onto $\omega_1$, presented by countable partial functions from $\omega_1$ to the ground continuum, ordered by extension. Write $K=\max(\omega_2,2^{\aleph_0})$ in the ground universe.

In the first case the forcing is ccc and adds at least $\aleph_2$ reals. It adds at most $\aleph_2$ reals by the countable-antichain description of names for reals and $(\aleph_2)^{\aleph_0}=\aleph_2$ under CH. In the second case the forcing adds no reals, preserves $\omega_1$, and makes the ground continuum have cardinality $\aleph_1$. Thus $P$ forces the opposite of the ground CH verdict, and in both universes $K$ is large enough to carry a real number structure on a subset.

Both forcings are weakly homogeneous: permutations of the domain coordinates can move the support of one condition away from that of another. Use the corresponding automorphism group $G$ of the Boolean completion $B$. Its only fixed Boolean values are $0$ and $1$: if a fixed value and its complement were nonzero, conditions below them could be made compatible by an automorphism.

Use Boolean names modulo equality of Boolean value $1$. An invariant name means a class fixed by every member of $G$, not necessarily a hereditarily symmetric name. For an invariant name $E$ for a set, write $I(E)$ for the ground set of invariant classes of names for subsets of $E$. These are sets: representatives can be taken among the Boolean-valued subsets of a fixed set of names for the elements of $E$. All future constructions below are forced constructions; notation referring to the future universe abbreviates Boolean-valued interpretation and does not assume a generic extension of the ambient universe.

## 2. Domains and the two transports

Use superscripts $0,1$ for the ground and future domains. There are maps $i_\sigma:D^0_\sigma\to D^1_\sigma$ and $r_\sigma:D^1_\sigma\to D^0_\sigma$, with ground sets on the future side read as check names. Their composite $r_\sigma i_\sigma$ is the identity. All the future domains and transport maps have invariant names.

At type $e$ take $K$ at both stages and the identity maps. Write every other type in its flattened form $\tau=\sigma_1\cdots\sigma_n t$, including $n=0$. Put $E^j_\tau=\prod_{k=1}^n D^j_{\sigma_k}$, with the empty product a singleton. Recursively define

$$D^0_\tau=\mathcal P(E^0_\tau)\times I(E^1_\tau),\qquad D^1_\tau=\check D^0_\tau\times\mathcal P(E^1_\tau).$$

The second powerset on the right is the full powerset in the future universe. For $u=(S,[T])$ set

$$i_\tau(u)=(u,T),\qquad r_\tau(u,L)=u.$$

Here and below a ground element in a future expression denotes its check name. The definition of $i$ is independent of representatives up to forced equality. Invariance of its graph follows from invariance of each $[T]$; the remaining invariance assertions follow recursively. The recursion first constructs the ground domain at a type from the argument domains, then constructs its future domain, so there is no circular domain equation.

The local extension of a ground relation is its first component; that of a future relation is its second component. In particular

$$D^0_t=2\times2,\qquad D^1_t=(2\times2)\times2,$$

using homogeneity for the ground second component. Designated truth is the first bit at stage $0$. Future local truth is the last bit at stage $1$.

## 3. Application, abstraction and logic

For a relation of type $\sigma\tau$, application at stage $0$ is section-taking:

$$(S,[T])x=(S_x,[T_{i_\sigma x}]).$$

At stage $1$ it is

$$(u,L)y=(u(r_\sigma y),L_y).$$

The sections in the ground definition are invariant. Both transports commute with application, by these formulas and $ri=1$. Consequently arbitrary composites of transports commute with application. Besides identities and $i,r$, the only composite needed is the future endomorphism $ir$, which is idempotent; it must not be identified with the future identity.

Here is the abstraction verification in detail. Interpret terms simultaneously at both stages, requiring transport along $i,r$ to commute with their denotations, and requiring equivariance of the future interpretation. For a body $M$ of relational type, flatten its remaining arguments after the variable being abstracted. At a ground environment $s$, give $\lambda x.M$ the ground extension obtained by evaluating $M$ locally on all ground arguments, and the name for the future extension obtained by evaluating $M$ locally at $is$ on all future arguments. The latter is invariant by equivariance and invariance of $is$. At a future environment $v$, use as return component the ground abstraction at $rv$, and as future extension the local evaluation of $M$ at $v$ on all future arguments.

Section-taking now gives beta at stage $0$ by the transport requirement for $M$ along $i$, and at stage $1$ by that requirement along $r$. The two abstraction clauses commute with $i$ because $ri=1$, and with $r$ by construction. They are equivariant. Eta follows by recovering both components of the original relation by section-taking. This also explains why merely specifying the two local extensions without a return component would not suffice.

For logical operations use the same construction from their local truth tables and local quantifier operations. In particular a universal quantifier tests all members of its local domain, including **all** future members at stage $1$, not just transported ground members. The resulting future truth operation is equivariant, so its restriction at transported ground parameters gives an invariant truth value. Equality locally tests literal equality in the corresponding domain. This agrees with Leibniz equality: each local domain of predicates has all subsets as local extensions, and hence separates every pair of distinct local elements. Nonlogical constants may be assigned arbitrary ground elements, with their $i$-images at stage $1$.

These clauses give the simultaneous induction just used for abstraction. At each local evaluation classical reasoning, the quantifier rules, reflexivity and substitution are sound; beta and eta are identities of denotations. For Logical Equivalence, an H-provable equivalence holds locally at both stages under every assignment. Its abstractions therefore agree in both ground components and in both future components, including the return component. The same verification applies to the closure under the rules of C. In particular no optional premise is being used as a rule of necessitation. The designated evaluation is an ordinary bivalent evaluation with witnesses for true existential formulas.

## 4. Necessary propositional Atomicity

Boolean operations on propositions act coordinatewise, as follows either from the logical clauses or from the two transport equations. The local order defined by the identity $q=p\lor q$ is consequently the ordinary Boolean order on $2^2$ at the ground stage and on $2^3$ at the future stage. Both are atomic. Here the quantifiers in the atom definition range over the whole corresponding propositional domain.

For a closed sentence $A$, its ground proposition consists of its ground local truth and the invariant future local truth of $A$. Thus the Atomicity sentence at $t$ denotes $(1,1)$, literally the ground top. Since $\Box A$ is $A=\top$, its box is true at the designated evaluation.

## 5. Plenitude

Let $U$ be locally functional and total at the ground stage, of the types in Plenitude. Its ground extension determines a set-function $h:D^0_\sigma\to D^0_\tau$. This function can be represented exactly, not just up to coextension.

Indeed use the future operation

$$k(y)=i_\tau(h(r_\sigma y)).$$

It has an invariant name, satisfies $r_\tau k=h r_\sigma$ and satisfies $k i_\sigma=i_\tau h$. Construct a ground relation of type $\sigma\tau$ by taking the ground local extensions of $h(x)$ on the remaining arguments, and the invariant name obtained from the future local extensions of $k(y)$ on all remaining future arguments. The section formulas show that its application to each ground $x$ is literally $h(x)$: the ground extension agrees by construction and the future extension agrees by $ki=ih$. It therefore selects in $U$. This argument covers every admitted relational output type, including $t$. It establishes unboxed Plenitude.

## 6. Analysis and the scope of atomicity

At either stage every subset of every finite product of local domains occurs as a local extension, by choosing the other component arbitrarily. Thus the ordinary relational formulations of real number structures, their subproperties, injections and bijections have full local semantics. At type $e$, real structures exist at both stages by the choice of $K$. Categoricity of the full real number structure and the full range of relations give opposite CH verdicts at the two stages.

In consequence the two ground propositions asserting, respectively, that all such structures satisfy CH and that all such structures falsify CH are $(1,0)$ and $(0,1)$ in some order. Neither is top. Both boxes are false, as required.

The restriction to propositional Atomicity matters. Consider the ground type $(et)t$ and the element with empty ground extension and future extension consisting of those unary individual predicates whose future local extension is a subset of $K$ not belonging to the ground powerset. This is invariant and nonempty in the future: the forcing adds a new subset of $K$ in either case. In the collapse case one can code the new collapsing function by a subset of $K$ using a ground pairing injection.

Every nonzero element below this element has empty ground extension and a nonempty invariant future family of such predicates. Some $k\in K$ splits that family by membership in the local extension. Otherwise, for each ground $k$, homogeneity decides which constant membership verdict holds throughout the family, yielding a single ground subset of $K$ as the extension of every member, a contradiction. Both parts of the split are invariant. Pointwise Boolean operations on flattened relations act componentwise, so this supplies a strict nonzero lower bound. No atom lies below the displayed element. Ground relational Atomicity fails, and hence so does its necessary version by reflexivity of necessity.
