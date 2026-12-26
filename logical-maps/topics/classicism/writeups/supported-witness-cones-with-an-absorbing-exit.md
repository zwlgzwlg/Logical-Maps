# Supported witness cones with an absorbing exit

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026.

The source generators can name every required actual witness. Every image
at the exit, however, is fixed by all further moves. This separates Witnessed
Possibility from Possibly Witnessed Possibility even with necessary atomlessness.

## Generators and supports

Choose an infinite cardinal $\kappa\geq |\Sigma|$ and a set $G$ of cardinality greater than $\kappa$. Let $M=G^*$, writing composition right to left. Objects $r,s$ each have endomorphism monoid $M$. The other arrows are $dw:r\to s$ for $w\in M$, with $md=d$ for every target endomorphism $m$. There are no arrows back. The individual domains have respectively one and two elements, with trivial endomorphism actions and $d$ selecting one target individual.

Use extension profiles as in [[stationary-entrance-successor|the stationary entrance]], with a different restriction. Inductively on types, a relational entity has a row of target argument tuples at each outgoing arrow, with $(uF)_v=F_{vu}$. Require at every shift $u$, including the identity,
$$
|\{g\in G:g(uF)\ne uF\}|\leq\kappa,
$$
using the generators of the codomain of $u$.

The restriction is hereditary under transport. First interpret the pure language. At any shift, outside the union of the exceptional sets of the finitely many transported parameters, every generator fixes the parameter tuple and hence the entire term table. This proves closure by the compositional transport clauses, including for abstractions evaluated on all local arguments and quantifiers ranging over the whole local domain. Slicing and reassembling tables gives beta and eta. Arbitrary current tests are available by repeating their extensions on endomorphisms and using empty exit rows. Thus Leibniz identity is literal identity. Agreement at every observation verifies the abstraction rule for H-equivalent bodies. These are the required C checks.

## Splitting profiles

For each generator $g$, let $P_g$ mark the paths on which $g$ occurs anywhere in the word of loops at the starting object. For an exit $dw$ use the word $w$. This proposition is admitted. A loop word omitting $g$ leaves the whole table unchanged, while one containing $g$ sends it to top. After an exit the table is constant, since target loops are absorbed. Thus at every shift at most the single generator $g$ is exceptional.

Every nonzero profile splits. Choose an occupied arrow $u$ and a generator $g$ fixing the profile and absent from the finite word of $u$. This is possible because $|G|>\kappa$. The rows at $u$ and $ug$ are equal and occupied, whereas $P_g$ is false at $u$ and true at $ug$. Intersecting with $P_g$ and its complement gives two nonzero parts. There are therefore no atoms at either object, at any relational type. Every nonzero profile is instantiated at some observation, so there are no self-atoms either, necessarily.

## Assigning the names

There are at most $\kappa$ witnessed-possibility instances. For each with true existential antecedent at $r$, choose an actual witnessing tuple and reserve a different source generator. Prescribe the transport of each displayed constant at this generator to be the corresponding chosen entity. Individual prescriptions are automatic.

For each relational constant, read a path from its first move, discarding source generators without a prescription for that constant. At the first prescribed generator use the chosen profile on the remaining path; if none occurs use the empty row. This defines the exit rows as well. Unprescribed generators fix the profile, prescribed shifts satisfy the restriction by construction, and exit shifts are fixed by all target generators.

Interpret constants on histories from $r$ by transporting these root values. Pure satisfaction depends only on the endpoint and the transported assignment. The term-closure argument applies with constants as additional parameters. Every reserved generator thus witnesses its instance, simultaneously for the schema.

For a relational constant $c$, take the pure property saying that there are at least two individuals, the relation is instantiated, and possibly it is not instantiated. At $s$ take the relation with full rows where $P_g$ is false and empty rows where it is true. This admitted relation is instantiated at the identity and empty after $g$, giving a possible witness. The individual guard fails at every source observation, and every exit image of $c$ is fixed by all target moves. Thus the property is not possibly true of $c$.
