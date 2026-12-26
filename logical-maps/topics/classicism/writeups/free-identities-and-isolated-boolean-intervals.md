# Free identities and isolated Boolean intervals

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026.

A term coordinate separates all unprovable closed identities. Independent
Boolean coordinates supply the intervals required by Mathematical Possibilism.
The projections of two distinct individuals prevent a possible realization
of a consistent formula with those individuals as parameters.

Use three distinguished root individuals and a separate root individual for each individual constant of $\Sigma$. Write $D$ for this set. Choose an infinite cardinal $\kappa$ bounding both the term language with infinitely many additional variables of each type and the set of Boolean truth tables on pairs of binary-relation and unary-field extensions on $D$. Put
$$
\kappa_0=\kappa,\qquad \kappa_{n+1}=2^{\kappa_n},\qquad L=\sup_{n<\omega}\kappa_n.
$$
Take a set of representatives of all nontrivial complete Boolean algebras of cardinality below $L$.

## Auxiliary coordinates

The free coordinate $T$ consists at each type of open terms modulo C$(\Sigma)$-provable identity, with additional variables available as names. Use capture-free substitution, well defined by substitutivity of identity, with fresh names for binding. Agreement identically on all argument classes gives identity of functions by applying to fresh variables and using eta. Logical operations and quantifiers are the corresponding term operations. This coordinate is used for identities, not as a two-valued satisfaction relation.

For each representative $B$ use a coordinate with one individual, truth domain $B$ and all functions on argument domains with values in $B$ at relational types. Use Boolean operations, arbitrary meets for universal quantification, and ordinary function abstraction and application. Leibniz equality is crisp literal equality since singleton characteristic functions are available. Relational constants denote top.

These Boolean interpretations validate the H calculations with value one: Boolean propositional reasoning is sound, universal instantiation is meet elimination, generalization uses the meet of all instances, and crisp equality permits substitution. Conversion and substitution hold as function equations. Thus H-equivalent bodies have identical values at every assignment and yield literally equal abstractions. No existential join need be attained.

## The current interpretation

Project the three distinguished individuals to one fresh individual name in $T$, and the individual corresponding to each signature constant to its own name. Project all individuals to the unique individual in each Boolean coordinate.

At every relational type take the full product of an arbitrary current extension on root argument tuples and one entity in each auxiliary coordinate. A relational constant has its own class in $T$, its specified Boolean interpretations and an arbitrary current extension. Individual constants denote their corresponding root individuals.

Application uses current slicing and coordinate application to projected arguments. Abstractions have their usual current extensions and the auxiliary denotations computed with projected parameters. Quantifiers have ordinary current truth conditions over the whole root domain and auxiliary quantifier values elsewhere. Substitution follows inductively, including binding by fresh names in $T$. Beta and eta hold coordinatewise. Actual singleton tests distinguish unequal whole entities. The current logical clauses validate H, and the abstraction rule holds in the auxiliary coordinates by the Boolean verification and C-provability in $T$. This gives C; in particular root necessity tests literal identity with top.

Every closed signature term projects to its own class. Hence every unprovable closed signature identity is false. The pure schema follows too, since fresh variables can replace the additional signature constants in a proof of a pure identity.

## A cardinal bound on the ordinal benchmark

Consider ordinal entities with an extensional current table on the relation and field extensions, arbitrary $T$ coordinate, and Boolean coordinates given by one common finite Boolean truth table on the singleton relation and field bits, evaluated in the respective algebras. There are at most $\kappa$ such whole entities. This class is an admitted current predicate.

Zero and successor preserve it. At the Boolean coordinates the extensional well-order and initial-segment calculations are Boolean polynomials. Quantifying over a field or relation bit in such a calculation reduces to its two crisp values, since
$$
f(b)=(b\land f(1))\lor(\neg b\land f(0)).
$$
This also handles the subfield tests in well-ordering.

For a rigid family currently contained in the class, its membership function in each Boolean coordinate is exactly the crisp characteristic function of the projected current members. Persistence gives value one on each image. Conversely, use a root test with full current extension, top in every other coordinate and that characteristic function in the chosen coordinate. This admitted test necessarily accepts every current member. Inextensibility gives the required upper bound.

The ordinal limit therefore conjoins the well-order test with precisely the tables represented by the current members. Only finitely many different Boolean tables occur, so this is again one common table. The current limit is extensional in the supplied field and relation; the free coordinate is unrestricted. Induction now bounds the benchmark by $\kappa$.

Apply the [Boolean factor test](small-algebras-with-growing-targets.html#isolating-a-boolean-factor) with $\mu=L$. Full current extensions give all the comparisons and graphs. To isolate $B$ we also need the free coordinate to stay at bottom throughout the interval. In $T$, provable identity of $q\to\bot$ with top implies provable identity of $q$ with bottom by classical propositional identities. This proves Forcing Possibilism.

## Failure with individual parameters

Choose two distinguished individuals and use the pure formula
$$
P(x,y)=(x\ne y)\land\Box(x\ne y).
$$
It is consistent, as witnessed by a full identity-only model with two distinct individuals. At the root the second conjunct is false because the two projections agree in every auxiliary coordinate. In each auxiliary coordinate the first conjunct is bottom, including in $T$ by reflexivity of the common name. Thus the whole proposition is literally bottom, not merely currently false.

The chosen individuals are actually distinct and neither denotes any individual signature constant. This refutes both Possibility+ schemas.
