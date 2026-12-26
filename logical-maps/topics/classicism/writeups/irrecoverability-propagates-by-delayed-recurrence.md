# Witnesses, recurrence and Boolean intervals in C

## 1. Supported witness cones

Choose an infinite cardinal $\kappa\geq |\Sigma|$ and a set $G$ of cardinality greater than $\kappa$. Let $M=G^*$, writing composition right to left. Objects $r,s$ each have endomorphism monoid $M$. The other arrows are $dw:r\to s$ for $w\in M$, with $md=d$ for every target endomorphism $m$. There are no arrows back. The individual domains have respectively one and two elements, with trivial endomorphism actions and $d$ selecting one target individual.

Use extension profiles as in *Eventually stationary entrance to the full successor action*, with a different restriction. Inductively on types, a relational entity has a row of target argument tuples at each outgoing arrow, with $(uF)_v=F_{vu}$. Require at every shift $u$, including the identity,
$$
|\{g\in G:g(uF)\ne uF\}|\leq\kappa,
$$
using the generators of the codomain of $u$.

The restriction is hereditary under transport. First interpret the pure language. At any shift, outside the union of the exceptional sets of the finitely many transported parameters, every generator fixes the parameter tuple and hence the entire term table. This proves closure by the compositional transport clauses, including for abstractions evaluated on all local arguments and quantifiers ranging over the whole local domain. Slicing and reassembling tables gives beta and eta. Arbitrary current tests are available by repeating their extensions on endomorphisms and using empty exit rows. Thus Leibniz identity is literal identity. Agreement at every observation verifies the abstraction rule for H-equivalent bodies. These are the required C checks.

For each generator $g$, let $P_g$ mark the paths on which $g$ occurs anywhere in the word of loops at the starting object. For an exit $dw$ use the word $w$. This proposition is admitted. A loop word omitting $g$ leaves the whole table unchanged, while one containing $g$ sends it to top. After an exit the table is constant, since target loops are absorbed. Thus at every shift at most the single generator $g$ is exceptional.

Every nonzero profile splits. Choose an occupied arrow $u$ and a generator $g$ fixing the profile and absent from the finite word of $u$. This is possible because $|G|>\kappa$. The rows at $u$ and $ug$ are equal and occupied, whereas $P_g$ is false at $u$ and true at $ug$. Intersecting with $P_g$ and its complement gives two nonzero parts. There are therefore no atoms at either object, at any relational type. Every nonzero profile is instantiated at some observation, so there are no self-atoms either, necessarily.

There are at most $\kappa$ witnessed-possibility instances. For each with true existential antecedent at $r$, choose an actual witnessing tuple and reserve a different source generator. Prescribe the transport of each displayed constant at this generator to be the corresponding chosen entity. Individual prescriptions are automatic.

For each relational constant, read a path from its first move, discarding source generators without a prescription for that constant. At the first prescribed generator use the chosen profile on the remaining path; if none occurs use the empty row. This defines the exit rows as well. Unprescribed generators fix the profile, prescribed shifts satisfy the restriction by construction, and exit shifts are fixed by all target generators.

Interpret constants on histories from $r$ by transporting these root values. Pure satisfaction depends only on the endpoint and the transported assignment. The term-closure argument applies with constants as additional parameters. Every reserved generator thus witnesses its instance, simultaneously for the schema.

For a relational constant $c$, take the pure property saying that there are at least two individuals, the relation is instantiated, and possibly it is not instantiated. At $s$ take the relation with full rows where $P_g$ is false and empty rows where it is true. This admitted relation is instantiated at the identity and empty after $g$, giving a possible witness. The individual guard fails at every source observation, and every exit image of $c$ is fixed by all target moves. Thus the property is not possibly true of $c$.

## 2. Propagation of Irrecoverability

By [[possibly-witnessed-possibility-r-implies-witnessed-possibility-r|Witnessed Possibility]]
and Irrecoverability, the [[witnessing-excludes-the-second-hat-gap|one-name argument]]
gives $\Theta$, that is, $\Box\neg L(p)$ for every original $p$, with
$L(p)$ as in the [[irrecoverability-and-barcan-t-imply-necessary-irrecoverability|common proof]].

If Irrecoverability could fail, $\Diamond\exists p\, L(p)$. Write $C(X)$
for the existential closure of a relation of the type of a single name $R$,
taking $C(X)=X$ at type $t$. At the possible failure use a constant-valued
relation to obtain $\Diamond\exists X\, L(C(X))$. Possibly Witnessed Possibility
now gives $\Diamond L(C(R))$. This contradicts $\Theta$ for the original
proposition $C(R)$. Only this last transfer needs the stronger witnessing schema.

## 3. A group entrance

Take only the identity at $r$, the group $(\mathbb Z,+)$ at $s$, and arrows $h_i:r\to s$ with $mh_i=h_{m+i}$. Use one individual at $r$, two at $s$, trivial group action and the same individual map at every exit. Use full extension profiles throughout, interpreting relational constants by top and individual constants by the selected individual. The table verification of C in Section 1 applies without a support restriction.

At every relational type the target domain has cardinality at least continuum, by independently choosing the empty or full extension at each integer. A root entity consists of a current extension and a target component. Choose continuum many with distinct target components. They remain distinct under every arrow because group shifts are bijections.

Use these codes for disjoint copies of $\mathbb N$ and $\mathcal P(\mathbb N)$ with ordinary successor and membership. Give the four structure relations precisely the direct images of their current extensions at every arrow. Subsequent rows are again exact images by composition. These give persistence and inextensibility at every observation: every necessary test of the current members accepts their images. The codes are necessarily distinct, and every local subset and relation is available, so the structures satisfy the full real-structure conditions necessarily. At individual type the antecedent of Analytic Necessitism is impossible.

The same direct images give **Second-Order Analytic Necessitism**.
Let $D$ be the chosen field of codes. For each $k\ge 1$ and each
$A\subseteq D^k$, form the relation $Q_A$ with row $h[A]$ at every
arrow $h$ out of $r$, acting coordinatewise. Put the set of all these
$Q_A$ at the identity row of the power property and use the direct
image of that set at each exit. Both constructions are allowed in the
full tables. After any move their later rows are again the exact
images of the local members, giving persistence and inextensibility.
At $h$ every relation on the local codes cuts out a subset of
$h[D]^k$. Pull that subset back along $h$ on $D^k$. Its image is
the original subset, so the corresponding local $hQ_A$ represents it.
This works for every arity on the same real structure.

For Mathematical Possibilism use the finite-table argument of *Mathematical Possibilism and Functional Choice without Barcan*. Bound the inductive ordinal carrier by profiles whose current ordinal test is extensional in the supplied field and relation extensions and whose exits use one common extensional table on the two-element domain. There are finitely many such whole profiles. Zero and restricted-initial-segment successor preserve the class. A rigid family currently contained in it has finitely many members. Its necessary extension is precisely their transported list: persistence gives inclusion, and the finite disjunction of their haecceities gives the reverse inclusion by inextensibility. The limit therefore conjoins a finite list of ordinal tests with well-ordering and again uses a common exit table. The bounding class is an admitted current predicate, so induction bounds the benchmark by a finite cardinal.

Every infinite current carrier contains a countably infinite subcollection above this bound. Its strictly smaller subcollections are finite, and full current coding graphs supply their powers, including all nonrigid subcollections. Revised-small carriers are therefore finite. The scalar algebra is the powerset of the identity and the integer-indexed exits. A proposition with $k$ positions realizes the Boolean algebra with $k$ atoms as its interval, including the trivial case $k=0$.

The pure sentence saying there is exactly one individual is true at $r$ and impossible at $s$. Thus pure B fails.

## 4. Free identities and isolated Boolean intervals

Use three distinguished root individuals and a separate root individual for each individual constant of $\Sigma$. Write $D$ for this set. Choose an infinite cardinal $\kappa$ bounding both the term language with infinitely many additional variables of each type and the set of Boolean truth tables on pairs of binary-relation and unary-field extensions on $D$. Put
$$
\kappa_0=\kappa,\qquad \kappa_{n+1}=2^{\kappa_n},\qquad L=\sup_{n<\omega}\kappa_n.
$$
Take a set of representatives of all nontrivial complete Boolean algebras of cardinality below $L$.

### Auxiliary coordinates

The free coordinate $T$ consists at each type of open terms modulo C$(\Sigma)$-provable identity, with additional variables available as names. Use capture-free substitution, well defined by substitutivity of identity, with fresh names for binding. Agreement identically on all argument classes gives identity of functions by applying to fresh variables and using eta. Logical operations and quantifiers are the corresponding term operations. This coordinate is used for identities, not as a two-valued satisfaction relation.

For each representative $B$ use a coordinate with one individual, truth domain $B$ and all functions on argument domains with values in $B$ at relational types. Use Boolean operations, arbitrary meets for universal quantification, and ordinary function abstraction and application. Leibniz equality is crisp literal equality since singleton characteristic functions are available. Relational constants denote top.

These Boolean interpretations validate the H calculations with value one: Boolean propositional reasoning is sound, universal instantiation is meet elimination, generalization uses the meet of all instances, and crisp equality permits substitution. Conversion and substitution hold as function equations. Thus H-equivalent bodies have identical values at every assignment and yield literally equal abstractions. No existential join need be attained.

### The current interpretation

Project the three distinguished individuals to one fresh individual name in $T$, and the individual corresponding to each signature constant to its own name. Project all individuals to the unique individual in each Boolean coordinate.

At every relational type take the full product of an arbitrary current extension on root argument tuples and one entity in each auxiliary coordinate. A relational constant has its own class in $T$, its specified Boolean interpretations and an arbitrary current extension. Individual constants denote their corresponding root individuals.

Application uses current slicing and coordinate application to projected arguments. Abstractions have their usual current extensions and the auxiliary denotations computed with projected parameters. Quantifiers have ordinary current truth conditions over the whole root domain and auxiliary quantifier values elsewhere. Substitution follows inductively, including binding by fresh names in $T$. Beta and eta hold coordinatewise. Actual singleton tests distinguish unequal whole entities. The current logical clauses validate H, and the abstraction rule holds in the auxiliary coordinates by the Boolean verification and C-provability in $T$. This gives C; in particular root necessity tests literal identity with top.

Every closed signature term projects to its own class. Hence every unprovable closed signature identity is false. The pure schema follows too, since fresh variables can replace the additional signature constants in a proof of a pure identity.

### A cardinal bound on the ordinal benchmark

Consider ordinal entities with an extensional current table on the relation and field extensions, arbitrary $T$ coordinate, and Boolean coordinates given by one common finite Boolean truth table on the singleton relation and field bits, evaluated in the respective algebras. There are at most $\kappa$ such whole entities. This class is an admitted current predicate.

Zero and successor preserve it. At the Boolean coordinates the extensional well-order and initial-segment calculations are Boolean polynomials. Quantifying over a field or relation bit in such a calculation reduces to its two crisp values, since
$$
f(b)=(b\land f(1))\lor(\neg b\land f(0)).
$$
This also handles the subfield tests in well-ordering.

For a rigid family currently contained in the class, its membership function in each Boolean coordinate is exactly the crisp characteristic function of the projected current members. Persistence gives value one on each image. Conversely, use a root test with full current extension, top in every other coordinate and that characteristic function in the chosen coordinate. This admitted test necessarily accepts every current member. Inextensibility gives the required upper bound.

The ordinal limit therefore conjoins the well-order test with precisely the tables represented by the current members. Only finitely many different Boolean tables occur, so this is again one common table. The current limit is extensional in the supplied field and relation; the free coordinate is unrestricted. Induction now bounds the benchmark by $\kappa$.

Every carrier of cardinality at least $L$ contains a subcollection of size $L$ strictly above the benchmark. For every smaller cardinal $\mu$, $2^\mu<L$, so the entire powerset of each smaller subcollection can be coded by a strictly smaller subcollection of this same carrier. All current subsets, injections and coding graphs are admitted. Thus every revised-small carrier has size below $L$.

For a representative $B$ choose the proposition having top in its $B$ coordinate and bottom everywhere else. Its interval is exactly $B$. Indeed the implication-to-top test forces every other Boolean coordinate and the current bit to bottom; in $T$, provable identity of $q\to\bot$ with top implies provable identity of $q$ with bottom by classical propositional identities. The remaining coordinate has exactly its Boolean order. The trivial algebra uses bottom itself. Arbitrary current graphs supply the relational isomorphisms, proving Forcing Possibilism.

### Failure with individual parameters

Choose two distinguished individuals and use the pure formula
$$
P(x,y)=(x\ne y)\land\Box(x\ne y).
$$
It is consistent, as witnessed by a full identity-only model with two distinct individuals. At the root the second conjunct is false because the two projections agree in every auxiliary coordinate. In each auxiliary coordinate the first conjunct is bottom, including in $T$ by reflexivity of the common name. Thus the whole proposition is literally bottom, not merely currently false.

The chosen individuals are actually distinct and neither denotes any individual signature constant. This refutes both Possibility+ schemas.
