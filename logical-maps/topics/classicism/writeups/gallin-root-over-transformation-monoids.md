# Gallin Extensional Comprehension with an accessible self-atom that splits

Use one root $r$ and countably many sites $s_i$. At each site the ordinary arrows are the monoid of all maps $\mathbb N\to\mathbb N$, with the permutations $G$ acting as its designated symmetries. The integers here label arrows. Use either a single individual or the natural numbers, with all individual
transports and actions the identity. In the latter case name zero if needed.

Adjoin $h_i:r\to s_i$ and $j_i:s_i\to r$, with $j_i h_i=1_r$. Each ordinary map $m$ at $s_i$ satisfies $mh_i=h_i$ and $j_i m=j_i$. Include all resets $h_kj_i$ as distinct from the ordinary arrows, and compose any path through $r$ by these rules. The root has no further loops.

At each relational type use the [split Functional Choice construction](functional-choice-over-supported-stages.html). A root entity consists of any actual extension $R$ and a $G$-invariant extension $V_i$ at each site. An entity at $s_i$ consists of a profile on the ordinary arrows satisfying $U_{gm}=g[U_m]$ for $g\in G$, together with an independent whole root entity $x$ for its return coordinate. No finite pin is required. Ordinary $m$ transports the profile by right translation and fixes $x$. The map $j_i$ projects to $x$. The value of $h_i$ on a root entity has the constant ordinary extension $V_i$ and the original entity as return coordinate. The invariance of $V_i$ gives the required equivariance. These definitions proceed by recursion on type. Evaluate an abstract from its current tuples at each arrow; the old group symmetries preserve satisfaction, giving ordinary equivariance and invariance of the extensions on the $h_i$-images. Its return is the root abstract on the returned parameters. This is the term-closure calculation for the split construction. At a site the order is separate inclusion on ordinary profiles and on the entire return coordinate. Take top for relational names.

## The root choice, comprehension and power principles

Apply the split-root arguments for [supported stages](functional-choice-over-supported-stages.html).
The profiles are pointwise, the entrance images are fixed and the unique return
survives every ordinary move. In particular inverse images under the return give
the Gallin coextensions and direct images under entrances give the two powers.
These arguments work with either individual domain.

With the natural numbers as individuals, every site admits all current extensions.
Prescribe one at the identity, use its translates on the permutations and the empty
set elsewhere, with bottom return. The root also has all current extensions. Thus
every finite count occurs and the standard numeral orbit itself is an admitted
inductive property at each point. This gives necessary Axiom of Infinity at $e$.

For revised Mathematical Possibilism **in the singleton case**, apply the singleton-individual argument in the [same construction](functional-choice-over-supported-stages.html). The finitely many uniform extensional order-and-field tables contain zero and are closed under successor. A rigid family of them is bounded by the finite union of the haecceities of its current members, so its limit is again uniform. Thus the inexact ordinal benchmark is finite. Full current graphs make every countably infinite set power-closed, and every infinite carrier contains one. Each finite Boolean algebra occurs as the interval under a sum of finitely many isolated site scalars.

## The two boxed failures

Fix a site. At scalar type its ordinary coordinate consists of all postpermutation-invariant sets of endomaps. Let $f(n)=n+1$ and

$$
    P=\{m:mf\in G\}.
$$

Give the scalar with ordinary profile $P$ the bottom root return. Whenever it is true at an ordinary arrow $k$, $kf$ is a permutation, so the transported ordinary profile is precisely $G$. The return remains bottom. Since $G$ is one postpermutation orbit, $(G,0)$ is an atom in the site's product order. Every reset or return takes the original scalar to bottom. This proves its self-atomhood.

The two maps $m_i(n+1)=n$, $m_i(0)=i$ for $i=0,1$ are both in $P$. Their postpermutation orbits differ, since only the first satisfies $m_i(0)=m_i(1)$. Intersecting $P$ with this equality test splits the scalar. Thus an accessible self-atom of propositional type is neither an atom nor strong. The same argument also shows that the site's true atom $(G,0)$ fails to be strong, since its transport along $f$ is the scalar just split. The root satisfies Gallin Extensional Comprehension with failure of both boxed self-atom principles. Compare the corrected argument for [the second unpinned object](symmetric-two-object-unpinned.html).
