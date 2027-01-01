# Direct images and symmetries of words

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

## When does a rigid part lift?

A single test accounts for the positive and negative power results below. At an arrow $u$ let $E_u=\{x_u:x\in E\}$, where $x_u$ is the transport of the tuple $x$. Call the table with rows $E_u$ the **direct-image table** of $E$. Its admission is a substantive condition.

### The test

**Proposition.** Suppose paths are finite composites of generating arrows and rigid tables have exactly the direct images of their current extensions. Necessary Rigid Power is equivalent to the following requirement at each generating arrow $a$.

If $E$ and $Y\subseteq E_a$ have admitted direct-image tables at the source and target respectively, then some $D\subseteq E$ with $D_a=Y$ has an admitted direct-image table at the source.

**Proof.** Every admitted direct-image table is rigid by composition. A rigid part is therefore precisely such a table on a subset. In the property of being a rigid part, persistence gives one inclusion of the rows automatically. The reverse inclusion is exactly the lift in the statement. Lift backwards through a finite path, one arrow at a time. Conversely, apply the hypothesis on rigid tables to the rigid power itself.

There are two easy ways to check the hypothesis on rigid tables.

* If direct-image tables are admitted for all current fields, even weak rigidity forces this form. Persistence gives one inclusion, and testing weak inextensibility against the direct-image table gives the other. Rigid Comprehension and Tame Rigidity hold.
* If a tester can omit one tuple on one generating arrow alone, weak inextensibility excludes every extra tuple at that arrow. Applying this at successive sites gives the assertion for full rigidity. There need be no such test on composites.

The second observation applies to the [repeated replicas](proof-finite-exceptions.html) and [delayed swaps](proof-delayed-swap.html). The first applies to the models below. It also explains the [line](proof-blocks.html). If every subset of the original field has an admitted direct-image table, take the inverse image of $Y$ in $E$. When even a single representative per tuple cannot be collected, the test identifies exactly what has to be proved.

### Supported tables

The following convention includes the *word models* and [the fan](proof-flat-fan.html). A symmetry $g$ relabels paths out of a site. Its action on continuations after $u$ is denoted by $g_u$, so $g(uv)=g(u)g_u(v)$. The relabellings respect composition of transformations, in particular $(fg)_u=f_{g(u)}g_u$. Individuals are fixed in these examples. At each site use specified support subgroups, closed under common refinement and conjugation up to refinement. A set is supported if it is fixed as a set by one of these subgroups.

At a relational type take all tables on the already constructed argument domains supported under
\[
                    (gx)(gu)=g_u[x(u)] .
\]
Here $x(u)$ is the row, while $x_u$ denotes the whole remaining table. Thus $(gx)_{gu}=g_u x_u$. For transport to preserve admission it suffices that, for each $u$ and each source support subgroup $H$, the residuals $g_u$ for $g\in H$ fixing $u$ contain a target support subgroup.

**Verification.** Conjugation makes each relabelling a bijection of domains, and the residual identity gives the transport assertion. A section or abstract is calculated on the transported parameters and all local arguments at each row. This prescription is equivariant by induction since relabellings permute paths and quantified domains. The common support of the parameters suffices. Restriction commutes with evaluation. Current singleton tests are available using the tuple's support. Literal identity is therefore discernible, and agreement on all local tuples throughout means equality of tables. These give the action interpretation of C, including Logical Equivalence. Use top relations and the sole individual as constants.

**Consequences.** For every supported current field $E$ and $g$ preserving it, $E_{gu}=g_u[E_u]$. Consequently its direct-image table is admitted. Likewise the union of a supported field of tables is supported by the same subgroup and gives its join. Thus Rigid Comprehension, Tame Rigidity and Boolean Completeness hold at every site. Whenever the lifting test succeeds both power principles hold. These arguments need no uniform bound on the number of elements of a field.

### A companion test for atoms

In a supported table let $\Omega$ consist of the pairs $(u,y)$ of a path and a local tuple on that path. The group acts on such pairs by $(u,y)\mapsto(gu,g_u y)$. Include the scalar case by using the empty tuple. The admissible relations are exactly the supported subsets of $\Omega$. One can also apply the test to a single independent row, as in the [hidden block](proof-blocks.html).

**Orbit test.** For $z\in\Omega$ put $C_z=\bigcap_H Hz$, over all allowed support subgroups. There is an atom containing $z$ precisely when some $Hz$ equals $C_z$. In this case $C_z$ is that atom. Atomicity holds precisely when this happens at **every** $z$.

**Proof.** An atom containing $z$ must contain a supporting orbit of $z$, and every orbit is itself admissible. Intersecting the atom with any such orbit forces inclusion in it. Conversely, if $C_z=Hz$, a supported part containing $z$ must contain all of $C_z$. For a part missing $z$ apply the same argument to its complement. Finally the condition on $z$ is invariant by conjugation. If it fails at one point it fails throughout any supporting orbit of that point, leaving a nonempty admissible set with no atom below it.

In particular, if supported sets separate the points of $\Omega$, Atomicity is equivalent to admissibility of all singletons. For independent rows with a finite number of coordinates, the test applies separately to each coordinate. A transitive group can have an orbit with no admissible singleton even when every point is distinguished from every other point by an admissible test.

## Rigid Power from symmetries of the alphabet

### A test at the type of properties of propositions

Take finite words on $K$, including the empty word, as arrows of one object, composed chronologically. There is one individual. Let $G$ act on the letters. Choose a family of subgroups closed under finite intersections, conjugation and passage to larger subgroups. Call them open. Relabel independently at successive positions. Use tables supported by products $\prod_{j\ge0}H_j$ of open subgroups. The residual of a relabelling is its tail. After any given word, any tail relabelling can be realized by prepending identities.

The *supported-table argument* gives C, necessary Rigid Comprehension, Tame Rigidity and Boolean Completeness. To lift any object through a letter, copy its whole table to every first-letter subtree, taking an empty current row and shifting the support. This gives BF necessarily. The unique site gives No Pure Contingency.

**Theorem.** The following are equivalent.

1. Rigid Power at all types.
2. Rigid Power for fields of propositions.
3. For every open $U$ and letter $a$, some open $H\subseteq U$ satisfies
   \[
                    \forall V\text{ open}\ \exists g\in U\quad Ha\subseteq g[Va].
   \]

In ordinary terms, a fixed neighbourhood of $a$ can be moved inside every other one while respecting the prescribed symmetry bound $U$. This criterion concerns only permutations of letters.

**Proof.** Assume 3. In the lifting test let $E$ be a supported field, $Y\subseteq E_a$ supported. Take $U$ from the first position of a support of $E$ and choose $H$ by 3. Put
\[
                   D=\{x\in E:\ \forall b\in Ha,\ x_b\in Y\}.
\]
Use $H$ at the first position and on the tail refine both the remaining support of $E$ and the support of $Y$. This supports $D$, and $D_a\subseteq Y$. For $y\in Y$ take $x\in E$ with $x_a=y$. For the first subgroup $V$ of a support of $x$, the entire residual $x_b$ equals $y$ for every $b\in Va$. Use 3 and apply $g$ at the first position only. The resulting tuple still lies in $E$ and has residual $y$ throughout $Ha$. Thus $D_a=Y$, proving 1.

Conversely assume 2. For $U,a$ take the following field of propositions, written as their truth sets of two-letter words.
\[
          E=\{\, (gC)\times C:\ g\in U,\ C\subseteq K\text{ supported}\,\}.
\]
It is supported by $U$ in the first two positions. Relabelling there by $u,v\in U$ replaces $C$ by $vC$ and $g$ by $ugv^{-1}$. Take $Y=E_a\setminus\{\bot\}$, the nonempty residuals, a supported field. Lift $Y$ to $D\subseteq E$. Take the first support subgroup of $D$, refined inside $U$, as $H$ **before** choosing $V$. For any open $V$, the one-letter proposition $C=Va$ belongs to $Y$ via the identity rectangle. Some $(gC)\times C$ in $D$ gives that residual. Acting by $H$ at the first position keeps this rectangle in $D$. Hence the first side of every translate contains $a$ or bottom would belong to $Y$. Thus $Ha\subseteq gC$, proving 3. The remaining implication is immediate.

### Applications

**Cantor words.** Take $K=2^\omega$ and all homeomorphisms, with basic subgroups preserving each cylinder of a given finite length. Take a cylinder about $a$ from a basic partition whose stabilizer lies in $U$. Choose $H$ so $Ha$ is a proper subcylinder about $a$. Every $Va$ contains such a subcylinder. A homeomorphism supported in the original cylinder sends that subcylinder onto $Ha$, since both pieces and their relative complements are nonempty clopen Cantor spaces. The theorem gives both powers.

The criterion has real force. Restrict to bit translations with the same basic cylinders. No translate of a cylinder fixing more bits can contain a cylinder fixing fewer. Rigid Power already fails for a field of propositions although the admitted scalar truth sets are unchanged. In both cases they are exactly the sets determined by some finite bit bound per position, uniformly across lengths.

Further conclusions only use finite orbit partitions which can always be refined.

* For a necessarily inhabited property, choose one member per word pattern at each length. Use the corresponding singleton at every word. At position $j$ refine the original bound to include position $j-n$ of the supports of all choices at lengths $n\le j$. Only finitely many enter this maximum. This gives Intensional Choice.
* In an occupied relation keep a single tuple on the entire pattern of one occupied word, only at that length. Prefix bounds and the tuple support on the tail suffice. Wherever instantiated it leaves a singleton on the identity, giving Self-Atomicity. Yet the proposition on all one-letter words has no atom below it, since any nonempty part splits on a further bit.
* The identity alone gives Actuality, and there are infinitely many propositions. The standard finite cardinalities form an invariant inductive field, giving the Axiom of Infinity at $t$. All verdicts repeat necessarily.

**A change after one position.** The theorem uses the same allowed subgroups at all positions. The common admission proof only needs that taking a tail gives a valid support at the receiving site. Here is the difference.

Let $K$ have size $\aleph_1$ with all permutations. Permit fixing all letters at position zero and a countable set at each subsequent position. Tails still give valid supports. Thus the direct-image, union, Actuality, No Pure Contingency and infinity arguments persist. Pinning the letters of an individual word isolates it, giving Strong Atomicity at $t$. The [one-individual benchmark argument](proof-finite-exceptions.html) applies because countable unions of supports suffice.

Choose $A\subset K$ uncountable with uncountable complement. After any letter $a$ every incoming scalar has a countable first support. Yet the local proposition on the one-letter words in $A$ has none. The test accepting just scalars with countable first support at $a$ and everything elsewhere is admitted since that condition is invariant. Hence scalar BF fails.

For the corresponding failure of the lifting test use the universal field of propositions. Its image at $a$ includes each singleton letter $b$ by transporting the singleton word $ab$. Keep precisely those singletons with $b\in A$. This supported field has no lift, since any incoming extension would be unchanged by swapping two fresh letters on opposite sides of $A$. Thus Rigid Power fails as well.

For the version over the natural numbers see [fixed individuals in Cantor words](proof-cantor-family-of-retractions.html).
