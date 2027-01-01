# Lifting through replicas

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

## When a local Barcan witness can use a different arrow

**Theorem.** Barcan can hold without holding necessarily, even with necessary Barcan at all relational types and necessary Rigid Power. Also Barcan can hold while Barcan at a relational type fails later, even with necessary scalar Barcan, necessary Strong Atomicity and necessary Intensional Choice.

Use the *replication construction* with one change. Individuals too can have exceptional values. Start with an isolated site S having one arrow to A and no other generating arrows out of S. A can itself have successors. Give a new root B one arrow to S, and countably many independent arrows to A alongside the composite. An individual at B consists of an S individual and a list of A individuals eventually equal to its A transport. For a relation at B use an arbitrary current extension, an S object and a list of A objects eventually equal to the transported S object. The equality here is of whole objects. Use zero and top constants.

Sections and abstracts agree with the composite on the common tail of their finitely many parameters. Quantifiers use all local tuples, with the same A calculation on all copies. Further continuations are prescribed by those whole A values. Current singleton tests are available throughout. Agreement throughout implies equality of each entry and hence of the table, giving the usual C verification.

**Common observations.** Every S object lifts, and every A object lifts through any single numbered copy. A possible witness on the composite repeats on a numbered copy, since its property agrees there on all arguments. For a witness further along use BF at A. Thus B has BF even if S lacks it. For Strong Atomicity, keep a singleton on an occupied isolated row, using a numbered copy for any occupation which followed S past its current row. At a numbered copy one can use any strong atom of A below the property. At S the singleton supported only at the identity is admitted. This proves Strong Atomicity at B when A has it.

For Intensional Choice at B, choose at the identity, choose the S component by Intensional Choice at S, and on the tail use its A transport. At the finitely many exceptions choose using Intensional Choice at A. Similarly lift a modal well-order at S, using an ordinary well-order at the identity. Identity-only propositions give Actuality.

**A new individual.** Take S and A to be full with one and two individuals respectively. S has all possible terminal relation values and lacks a lift for the second individual. Thus all relational Barcan instances hold necessarily, but individual Barcan fails at S. Strong Actuality holds everywhere by isolated identity rows. For Rigid Power every rigid field has exact images on the generating arrows, by omitting any unwanted tuple just at that row, and hence throughout. Every rigid part of its image on a generating arrow lifts by choosing one preimage per current tuple of that part. The target domains are finite at each type. The finite union of the preimages' haecceities is rigid and gives that very part by exactness. The same proof applies at S. Hence Rigid Power holds necessarily.

**A new predicate.** For S and A take R and A* of [the one-exit diagonal construction](proof-terminal-diagonal.html), case 1. A has BF at all types by transfer. At S an individual predicate with nonstandard singleton terminal extension is missed, witnessed by the test supported only at A's current row. All scalar values lift, and Strong Atomicity holds throughout as proved there. Intensional Choice at A follows by transfer. At S choose at its identity, then choose an internal singleton on the A current row, and a diagonal singleton in the nonempty diagonal terminal component by choosing in the original terminal structure. These are independent entries. The common observations apply and give the second claim.

**A hidden transposition.** In the finite case use one individual at S and three at A. Transport the individual to 0, and require every terminal extension of an S relation to be invariant under the permutation fixing 0 and exchanging 1 and 2, acting recursively on all types. At S, current extensions are arbitrary. Since every transported parameter is fixed, the terminal operation on all local arguments is invariant. Thus the same C verification applies. Scalar Barcan holds at S. A test with empty current row asking at A for one of the two singleton predicates of 1 and 2 is admitted at S and misses every transported predicate. This also defeats Intensional Choice at S after adding a current witness.

All the orders of relations at S are finite Boolean algebras, hence atomic. The scalar atoms are strong. Strong Atomicity at general types fails there since the two-element terminal orbit of individuals is an atom and can be split upon arrival. At B every occupation at that terminal still repeats at an unrestricted numbered copy. All B atoms needed for Strong Atomicity can therefore be taken at isolated rows. Every current S field has its exact table, since its images are pointwise fixed. Every rigid B field has exact images at S and on the numbered arrows as before, hence also at the terminal through S by rigidity at S. The finite-preimage argument for necessary Rigid Power applies unchanged.

## Rigid Power for replicated arrows

### The criterion

At the new root $o$ one arrow $h$ leads to $s$. Replicas $d_{c,i}$ lead independently to the targets $t_c$ of arrows $g_c:s\to t_c$. The index $i$ runs over $I_c$. An object can take any current extension and any values on the outgoing arrows provided
\[
                  x_{d_{c,i}}=(x_h)_{g_c}
                   \quad\text{outside a set in }\mathcal I_c
\]
for each $c$. Each $\mathcal I_c$ is a proper ideal containing the finite sets. Equality is of whole values. As in the map take one individual everywhere. Assume a proposition $v$ at $s$ true there with $v_{g_c}=\bot$ for every $c$. Assume the old cone has Rigid Power throughout, and rigidity there means exact images. Rigidity at $o$ then has the same description by the [one-arrow test](proof-cantor-words.html). To omit a tuple on $h$ alone use the identity-only row at $s$ as in the map, and on one replica use a single exception. Here and below the original cone admits individual tuple tests on an identity row alone.

Call a field **exact** when its direct-image table is admitted. Use $p,r$ for the individual arrows in $\{h\}\cup\{d_{c,i}\}$, so different copies count separately even at the same target.

**Theorem.** Rigid Power holds at $o$ if and only if for every such $p$ and every exact field $Y$ at its target, both conditions hold.

1. For each $c$, a union of $|Y|$ sets in $\mathcal I_c$ belongs to $\mathcal I_c$.
2. For each $r\ne p$, every subset of size at most $|Y|$ of an exact field at the target of $r$ is exact there.

The tests involve only the original cone and the ideals. Sizes are external and the fields may consist of tuples of any fixed finite list of types. Equivalently, allowable sizes must fall strictly below two bounds, the first size at which exceptions can accumulate and the first size at which a part at another arrow can fail to be exact. A bound with no failure is vacuous.

**Sufficiency.** Given an exact field $E$ at $o$ and an exact $Y\subseteq E_p$, choose one representative from $E$ per member of $Y$. Their images are exact at $p$ by prescription and on every other arrow by 2. At each $c$ they agree simultaneously with the original values off a small set by 1. Their exact tables agree there too, by composition of direct images. Hence the selected field lifts $Y$ as required.

**Necessity of 2.** Suppose $Y$ maps onto a nonexact part $Z$ of an exact field $D$ on another arrow $r$. At $o$ make one tuple per $y\in Y$, with value $y$ at $p$ and the prescribed $z(y)$ at $r$. Add one extra tuple per $d\in D$ with that value at $r$. At $p$ give all extras a dummy value and a distinguishing true bit, false on the original tuples. At $r$ make that bit constantly false. Different argument types cause no problem. Concatenate the two lists of slots, filling the unused slots at each arrow with a single fixed tuple. Such padding preserves and reflects exactness by adjoining singleton tables and taking sections.

All these tuples exist. If $h$ is unspecified there, give it one common value. Fill all unspecified replicas by copying from $h$. The prescribed replica coordinates take at most two exceptions. The entire field is exact at the root since its fields at $p,r$ are exact, as are the defaults and copies, and all other replicas agree. But lifting the false-bit part at $p$ requires precisely the original tuples. At $r$ their image would have to be $Z$, a contradiction.

**Necessity of 1.** Suppose $B_y\in\mathcal I_c$ for $y\in Y$ have union outside the ideal. If $p$ is a replica, remove its index from the exceptional sets on its own branch. This cannot make the union small. We construct an exact field whose lift would need all these exceptions at once.

* At $h$ make a primary and a reserve tuple for each $y$. Give both the same data, namely $y$ if $p=h$, otherwise fixed dummy data. Append two scalar slots. Use $(\bot,\bot)$ for the primary and $(v,\bot)$ for the reserve. Include one further tuple $z$ with fixed data and last slot $\top$.
* If $p\ne h$, prescribe at $p$ the data $y$ and slots $(\bot,\bot)$ and $(\top,\bot)$ respectively. Give $z$ the last slot $\top$ there.
* Copy from $h$ on every remaining replica. Only at $d_{c,i}$ for $i\in B_y$ replace the **entire value** of primary $y$ by that of $z$.

The individual tuples obey the exception rule. The full field is exact. At $h$ and $p$ its images are finite unions of padded exact fields. At the changed replicas the original value of each modified primary remains present via its reserve, because $v_{g_c}=\bot$. The replacement is already present via $z$. Thus even the full sets of images are unchanged there.

At $p$ ask for the exact part with two bottom slots. Its only possible lift retains all primaries and nothing else. Its last slot is uniformly bottom at the original $g_c$ and takes top on some tuple at every replica in $\bigcup_y B_y$. This contradicts the exception rule. The reserve tuples are why the argument works without any injectivity of the maps through $g_c$.
