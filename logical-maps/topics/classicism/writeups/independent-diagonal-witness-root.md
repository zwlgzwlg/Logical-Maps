# Independent diagonal tails on trees of clusters

We use the Cantor permutation obstruction from [the universal diagonal tails](universal-actual-diagonal-tails.html), but replace the single S5 component by a tree. Two features of the construction are important: support bounds can vary independently from node to node, and the number of ancestors of any node is finite.

## The frames and domains

Fix an infinite cardinal $\kappa\geq |\Sigma|$. Use a rooted tree of finite sequences, with either of the following specifications:

* **Mixed tree.** The root is of kind A, and every node has $\kappa$ children of each of kinds A and C.
* **Homogeneous tree.** Every node is of kind C and has $\kappa$ children.

The cluster $W_s$ at a node $s$ is a singleton at kind A and the Cantor space $2^{\mathbb N}$ at kind C. There is exactly one arrow from each point of $W_s$ to each point of $W_u$ for $s\preceq u$, including equality, and no other arrows. Write $T_s$ for the subtree rooted at $s$.

At each Cantor node use the group $\Gamma$ of finite binary prefix permutations, extended identically on subsequent digits. Its subgroup $K_n$ applies the same finite prefix permutation of the remaining tail in every cylinder of length $n$. These groups decrease, and every $K_n$-orbit is dense in its length-$n$ cylinder. A permutation affecting the first $r$ digits commutes with $K_l$ for $l\geq r$. At singleton nodes use trivial groups.

Put $H_s=\prod_{u\in T_s}\Gamma_u$, with the indicated trivial factors. A support subgroup is any product
$$L_b=\prod_{u\in T_s}K_{b(u)},\qquad b:T_s\longrightarrow\mathbb N.$$
There is no uniform boundedness requirement on $b$. Finite intersections contain support subgroups, as do conjugates of support subgroups, by the commutation observation coordinatewise.

Define the domains simultaneously over the nodes by induction on types. The individual domain is a singleton. An entity of relational type $\bar\sigma t$ at $s$ is a family of extensions
$$X_u(w)\subseteq D_{\bar\sigma}(u)\qquad(u\in T_s,\ w\in W_u),$$
where the tuple domain is the product of the indicated argument domains. Require that each fixed-tuple truth fibre in $W_u$ be clopen, and that the whole family be invariant under some $L_b$. The action is diagonal: the factor at $u$ acts on its worlds, and the restriction of the group element to $T_u$ acts on its argument entities. For propositions use the empty argument tuple.

All points of a cluster use the same domains. Transport $r_{su}$ is restriction to $T_u$, with identity transport on individuals. The support and action conditions are preserved under restriction and conjugation, so these are well-defined actions and compositional transports. Restrictions are surjective: extend a profile by empty extensions outside the smaller subtree. This also proves surjectivity on finite tuples.

## Verification of C

Application evaluates the current extension. Partial application fills the initial argument places throughout the cone with the transported arguments; the resulting profile is supported by a common refinement of the supports of the relation and arguments. Its fixed-tuple fibres are clopen. Equality is literal equality of cone profiles, not equality of current extensions. In particular, equality of two relations is equivalent to their coextension at every accessible point, with all arguments there. Distinct profiles may become identical on restriction.

For clarity, term closure uses the following simultaneous induction. Terms commute with restriction of their assignments, and their interpretation is equivariant under the cone group acting on assignments and worlds. Formula truth fibres for fixed assignments are clopen within each cluster. Application and Boolean operations have the required properties directly. Identity comparisons are constant within a cluster, as are modal evaluations since its points have identical outgoing cones and transports. For an existential quantifier the truth fibre is a union of clopen witness fibres. It is open and invariant under a support subgroup fixing the parameters, by equivariance and the action on the whole quantified domain. At a Cantor node it is consequently invariant under the single-coordinate $K_n$ given by that support. An invariant open set is a union of length-$n$ cylinders: otherwise its invariant closed complement in a cylinder would contain a dense orbit while missing a nonempty open part. Thus the union is clopen. At a singleton this is immediate.

A lambda abstraction takes the truth family over the cone, using the transported free parameters and arbitrary local bound arguments. The preceding fibre argument applies with those arguments included among the parameters. Equivariance gives support of the entire abstraction from the free parameters alone. Restriction gives exactly the abstraction at the target assignment. These arguments cover quantification and abstraction at every finite type, including the nullary relational case. They verify the typed action interpretation, without assuming that arbitrary external tuple sets are admitted. Signature interpretations below are transported assignments of entities at the root, so the same verification applies with constants.

## Rigidity and its lifting

Let $E$ be a tuple set at $s$ invariant under a support subgroup of $H_s$. Define
$$I_s(E)_u(w)=r_{su}[E].$$
This is an admitted profile: the fibres are constant within each cluster and equivariance of restriction gives the required support. It is rigid. Indeed, at every point members persist, and every later member is the transport of a current member, by composition of the direct images. Any tester necessarily accepting the current members therefore accepts every later member. This proves inextensibility at every point as well as persistence.

Conversely, suppose $X$ is weakly rigid at a point of $W_s$, with current extension $E$. Weak persistence implies that $E$ is precisely the intersection of the extensions of $X$ over $W_s$: transport within that cluster is identity. In particular $E$ is invariant under a support subgroup of $X$, since that subgroup permutes the cluster. Weak persistence gives $I_s(E)\leq X$. The admitted tester $I_s(E)$ necessarily accepts all current members of $X$, so weak inextensibility gives $X\leq I_s(E)$. Thus $X=I_s(E)$. This proves the same characterization for rigidity and weak rigidity, without identifying current coextension with identity.

At a singleton node every current extension is supported, since the point is fixed. The direct-image construction therefore proves Rigid Comprehension and Weak Rigid Comprehension there.

Moreover every rigid entity $Y$ at a descendant $u$ lifts to a rigid entity at $s$. Write $Y=I_u(B)$ and take $E=r_{su}^{-1}[B]$. This is supported by extending a support on $T_u$ to $T_s$. Surjectivity gives $r_{su}[E]=B$, so $I_s(E)$ restricts to $Y$. Conversely every rigid entity restricts to a rigid entity. Consequently the extension of the rigidity predicate at every later point is exactly the direct image of its extension at the starting point. That extension is invariant under the whole cone group, by the characterization just proved. The direct-image criterion proves necessary Rigid Rigidity, including for propositions.

## Necessary Intensional Choice

Fix any node $s$ and a necessarily instantiated property $F$ there. At each $u\in T_s$ its witness fibres cover the compact space $W_u$. Take a finite subcover and refine it to a finite disjoint clopen partition, assigning a witnessing entity of $D_\sigma(u)$ to each piece. Define $G$ to have the singleton consisting of that entity on that piece. Its fibres are clopen, it entails $F$, and it is uniquely instantiated everywhere in the cone.

To check admission, at coordinate $v$ impose the support requirements of the finitely many chosen entities at each ancestor $u$ of $v$ in $T_s$, restricting their support functions to that coordinate. Also impose a bound fixing the finite clopen partition at $v$. There are only finitely many requirements at each coordinate. Their coordinatewise maxima give a support for $G$. No common finite bound over the tree was needed. This proves the full necessary schema, not merely a choice at the designated point.

## The Cantor obstruction

At a Cantor node $s$ take $w=0^\omega$ and use only the factor $\Gamma_s$.
Every property and every candidate selector is supported under this action
at the level $b(s)$ of its own support. The trace of $p$ is its truth set on
$W_s$. These traces include every clopen, by using empty rows at descendants.
For a flip $g$ the table testing $p_s(gz)$ on input $p$ at $z\in W_s$,
again empty below, is supported beyond the flipped bit at $s$. The other
factors have no effect on that test. The
[diagonal tail argument](supported-diagonal-tail-permutations.html) now
rules out a transversal at $w$. Its uniqueness step fixes a selected property
as an entire subtree profile.

Thus necessary Transversal fails in both trees. At the homogeneous root even local Transversal fails. There the property $\lambda p.p$ also has no weakly rigid coextension: its current extension consists of propositions true at $w$, which is not invariant under any single-coordinate $K_n$, whereas the rigidity characterization requires such invariance.

## Pure theories, signatures and actuality

Unlabelled cones rooted at nodes of the same kind are isomorphic by tree reindexing, preserving supports, domains and transports inductively. Within any cluster a closed pure sentence has constant truth value: its clopen truth set is invariant under the full coordinate group, whose orbits are dense at a Cantor node. Thus pure sentence truth depends only on the node kind.

In the mixed tree every point sees an A child with the pure theory of the designated root. This proves Pure B there. In the homogeneous tree all points have the same pure theory, which also proves Pure B. At any node the proposition true precisely on its own cluster is admitted and is a vicinity, since every point of the cluster sees every other point of it with identity transports. At the singleton root this proposition additionally entails every current truth and is impossible at every proper descendant. It witnesses Vanishing Actuality.

Finally, list all signature requests consisting of a pure formula $P$, an allowed finite variable tuple and a tuple of distinct matching constants, for which $\exists\bar x.P$ holds somewhere in the root cone. There are at most $\kappa$ requests. Assign each a distinct child of the root of a kind where the existential holds. By the cone isomorphisms and constancy of pure sentence truth within clusters, choose a point and witnessing tuple at that child. Prescribe the indicated constants on its entire cone by the corresponding witness entities there. Distinctness of the constants avoids conflicting prescriptions within a request; the child cones are disjoint across requests.

For each relational constant glue its prescribed profiles, using empty extensions elsewhere. This is admitted because supports on disjoint child cones combine coordinatewise, and the root extension is empty. Individual constants use the singleton. Restriction realizes each prescription literally. Purity ensures that the original existential verdicts are unchanged. This proves Possibly Witnessed Possibility simultaneously for all instances, hence also Witnessed Possibility.

In the homogeneous tree, if $\forall\bar x.P$ holds at the root it holds everywhere by pure sentence homogeneity, hence $\Box P[\bar c/\bar x]$. If the universal fails, the request for $\neg P$ supplies an accessible counterinstance at the prescribed constants. This gives the converse and proves Logical Necessity with exactly the required side conditions.
