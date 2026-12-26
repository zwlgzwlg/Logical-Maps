# A fan of exits with return paths

Work in ZFC. The root satisfies Strong Atomicity at every relational type and Possibly Witnessed Possibility for any set-sized signature. Nevertheless neither Atomicity nor Atoms are self-atoms holds necessarily, even at t. The root also has B for pure sentences. A different naming of the same model gives B for all signature sentences.

## Paths and typed domains

Let D be Cantor space together with one isolated point $\ast$. Use two objects R and S with R designated. Concatenation kh means k after h. Introduce free loops at R indexed by a set of size at least the larger of the signature size and countable infinity. Use also generators

* f and $f_{r,n}$ from R to S, for r in D and n a natural number,
* u from S to R,
* $z_r$ from S to S, for r in D.

Put $t_r=z_r f$ and impose

$$
z_s z_r = z_r,\qquad z_s f_{r,n} = t_r.
$$

In particular $z_s t_r=t_r$. There are no other relations. In normal forms reduce a nonempty run of z's to the one applied first. Immediately after f retain its index by writing the combination as $t_r$, and immediately after $f_{r,n}$ replace the combination by $t_r$ regardless of the z-index. This reduces each block independently between free loops and returns. Consequently normal forms are unique. A path starting at R has no z in normal form, but may have t's. A path starting at S may also begin in time with a single z. Neither a return nor a free loop ever disappears.

Use one individual everywhere. At a relational type an entity P at either source assigns an extension on the local argument tuples at the target of each path out of that source. Include scalar bits. Transport is (xP)(k)=P(kx). Require

1. for each path x ending at S, $r\mapsto z_r x P$ is locally constant as an entire transported table,
2. for each path y ending at R and each r, $f_{r,n} y P=t_r y P$ as entire transported tables for all sufficiently large n.

These two conditions are imposed separately at each source and include the identity paths. They are preserved by transport. They give no uniform bound over all paths, parameters or indices r. Read current extensions at the identity. Tables concentrated at the identity give arbitrary current extensions at both sources.

Interpret signature constants by root parameters, transported when moving. A term at a path is evaluated on the transported parameters. An abstract gives the current body extension there on all fresh local bound tuples. For application take the slice at the transported argument. The two regularity conditions hold by induction. For fixed x or y use the common neighborhood or eventual threshold for the finite parameter tuple. The whole shifted assignments then agree, so the entire output tables agree, also at every further continuation and every bound tuple. Composition gives transport, substitution and both conversions. Classical current operations and quantification give H. An H-equivalence holds at all paths and local tuples, proving Logical Equivalence and C. In particular necessity tests every row and entailment is pointwise. When evaluating a signature sentence at a path, read its constants as parameters with those same transports.

## The root and the other object

Every nonempty R table has a nonempty row w containing no t. Indeed replace any occurrence of $t_r$ by an $f_{r,n}$ with n sufficiently large using condition 2 at the path preceding that occurrence. The remaining path after that occurrence is a particular continuation, so the row is preserved. Iterate finitely. The resulting path has no z or t.

A singleton of this row and a single tuple there is admitted. In condition 1 all the indicated transports are empty because z after any path from R ending at S creates or retains a t. For condition 2 the right side is empty and the left side is empty for all n outside the finitely many indices appearing in w. Such a singleton is strong. Given any path h from R there is at most one k with kh=w. Any nontrivial reduction at the seam, which can only occur at S, would produce or retain a t. Ordinary concatenation into the displayed normal form has unique remainder. Thus every transport is empty or a single row with a single tuple. This proves Strong Atomicity at R at every type.

At S the singleton scalar row $z_{\ast}$ is an atom. Indeed, for any clopen V in D the scalar supported exactly on the single-step rows $z_r$ for r in V is admitted. After any $z_r$ the ordinary identity and all $z_s$ have the same bit given by membership in V, and all continuations using u give zero. This verifies condition 1 also at paths already containing z's or a return. Condition 2 only involves paths from S passing through R and is trivial. The translation of the singleton by $z_{\ast}$ itself is true and has both the identity and $z_{\ast}$ in its support, hence is not an atom. Thus Atoms are self-atoms fails there. The scalar given by the Cantor component has no atom below it. The occupied indices of any nonempty subelement are relatively clopen by condition 1 at the identity and can be split by another clopen. This refutes Atomicity at S.

At both objects the identity-only bit gives Strong and Vanishing Actuality. Arbitrary current extensions spelled only at the identity give Inextensible Comprehension, since all nonidentity shifts are empty. Necessary Modal Well-Ordering follows by placing one well-order of each local type in all rows targeting that object. These tables satisfy both conditions because their extensions depend only on the target. Both objects have infinitely many propositions by the distinct isolated rows at R and the clopen tests at S. With all current predicates available, ordinary finite induction and the admitted set of standard Frege numerals give the Axiom of Infinity at t at both objects.

## Witnesses and B

Every S entity Y lifts to an R entity X with $fX=Y$. In the cone beginning in time with f prescribe $X(kf)=Y(k)$, and put

$$
X(k f_{r,n}) = X(k t_r) = Y(k z_r).
$$

Use empty rows elsewhere. These equations agree on all overlaps. Indeed a postcomposition beginning with $z_s$ at f gives $t_s$, and a postcomposition beginning with $z_s$ at $f_{r,n}$ or $t_r$ leaves $t_r$. In the latter case $z_s z_r=z_r$ gives exactly the required consistency. For condition 1 at the initial f the rule uses local constancy of $z_r$ Y. At the other initial exits it is constant. After any path that has returned to R, both conditions hold by the corresponding conditions on Y, since the shifts already take place in Y or $z_r$ Y. At the identity condition 2 holds for every n. The unique individual lifts as well.

There is one distinct free R loop for each pure formula, finite tuple of distinct matching nonlogical constants and kind R or S where the formula has witnesses. Fix such witnesses at that kind before interpreting any constants. To realize a demand at R prescribe the corresponding whole R values for the constants after its assigned free loop. For a demand at S prescribe their lifts at that loop, then use f. The cones beginning with different designated loops are disjoint. Unspecified rows may be empty. Conditions 1 and 2 hold independently inside these cones, and no condition relates two of them since free loops never disappear. The unique individual handles every individual constant. Every possible existential in the pure language is realized at one of the two kinds, hence these assignments prove Possibly Witnessed Possibility, and therefore Witnessed Possibility.

Every target has an arrow back to R, using u at S, so every true closed pure sentence remains possible after every move. This gives B for pure sentences. To obtain B for all sentences of the signature instead, choose the unique individual and top relations for all constants. The truth at R is then restored with exactly the same constant values. These are two evaluations with different names. The second assignment gives signature B, and the first gives Possibly Witnessed Possibility. The B claims concern closed sentences.

OpenAI Codex, prompted by Daniel Kodsi, 24 December 2026.
