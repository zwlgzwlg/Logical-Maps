# Finite pins with renewable supplies

For every admissible set-sized signature there is a model of C satisfying Logical Necessity, Boolean Completeness, necessary Inextensible Comprehension and necessary Intensional Choice, but failing Transversal at type $e$.

The construction modifies the symmetric infinite classes model. The distinction between symmetries and transport is essential: an auxiliary index can force the availability of fresh parameters after every transport without requiring transport to preserve the original parameters associated with that index.

## The index structure

Let $A$ be countably infinite, partitioned into countably many infinite classes by $\sim$. Take a further countably infinite set $T$ and two distinct markers $0,1$, all disjoint. These are the base indices. Individuals are just $A$.

Build additional indices in finite stages. A node consists of a finite ordered list of parents, a positive integer $d$, and a payload. Parents are previously constructed indices; repetitions are allowed. The base of an index consists of all base indices occurring recursively in it, including payloads. A base index has itself as base. Write $B$ for the union of the parents' bases and $k$ for the length of the parent list.

The payload consists of the following ordered data:

- For each $a\in B\cap A$, indexed by $a$, a list of $d$ fresh members of its class.
- An ordered array of $d$ lists of length $d$, from $d$ distinct classes not meeting $B$.
- A list of $d+k$ fresh members of $T$.

All payload entries are distinct and outside $B$. Include every such node, identifying identical data. The resulting index set $I$ is countable.

Let $G$ act naturally on these data by arbitrary class-structure automorphisms of $A$ and arbitrary permutations of $T$, fixing the markers. Let $M$ consist of the following maps of $I$: on $A$ use any self-map, on $T$ any map into $T\cup\{0,1\}$, and fix the markers. A node must go to a node with the transported parent list and the same $d$, but its payload can be **any** legal payload there. This defines a monoid containing $G$.

Call a finite set parent-closed if it contains the markers and all parents of its nodes, recursively. Compatible prescriptions on parent-closed sets satisfying the indicated mapping rules extend to elements of $M$, by recursion. In particular, two such prescriptions agreeing on their overlap can be combined. An injective prescription on a parent-closed set extends to a unit of $M$: extend on the base sorts by permutations, then extend by bijections between corresponding node fibres, each countably infinite. The markers in the prescription ensure that no ordinary $T$-index has been sent to a marker.

For a finite set $D$ of base indices containing the markers, put
$$P(D)=\{i:\operatorname{base}(i)\subseteq D\}.$$
This is finite. Indeed node depth is bounded by $|D|$, since each node introduces fresh base indices along every parent chain; both $k$ and $d$ are bounded by $|D|$ as well. Induction on depth now gives finiteness. Call these sets closed pins. Every finite set is contained in one.

Two useful consequences are:

1. For a closed pin $P=P(D)$ and finite sets $L,Q$, some $g\in G$ fixing $P$ moves $L\setminus P$ off $Q$. Move the finitely many base indices outside $D$ occurring in $L$ to fresh positions, within their own classes or within $T$, avoiding the bases of $Q$ and $D$.
2. For fixed finite $P$, the restrictions $s|_P$, $s\in M$, have finitely many orbits under left multiplication by $G$. The transported node shapes and parameters are fixed. Their recursively displayed data have bounded finite size, so equality patterns, sorts, markers and class patterns suffice to determine the orbit.

## The action model

Use one object with arrows $M$, composition written $us$. Transport individuals by the given maps. Recursively, an entity $X$ of relational type $\bar\sigma t$ assigns to each $s\in M$ a set $X_s$ of tuples of admitted arguments. Require
$$X_{gs}=g[X_s]\quad(g\in G),\qquad X_s=X_u\quad\text{if }s|_P=u|_P$$
for some finite pin $P$. The empty argument list gives propositions. Transport is $(sX)_u=X_{us}$.

Pins may always be enlarged to closed pins. Agreement on a pin implies equality of transported entities, by left composition, and $s[P]$ pins $sX$. Transport preserves the symmetry condition. At the identity arrow, $G$ acts by automorphisms on membership and on all the domains.

For clarity, application to an argument $a$ uses at $s$ the section at $sa$ of the corresponding row. It therefore respects transport and has the union of the parameter pins as a pin. More generally, the row of an abstraction at $s$ is obtained by evaluating its matrix with transported parameters and arbitrary admitted bound arguments at the object. Agreement on the parameter pins gives identical evaluations. Equivariance follows by induction, since $G$ preserves current application, permutes each entire quantified domain and acts by units on the arrows used for necessity. This proves closure under abstraction, including Boolean operations and higher quantifiers. Literal identity agrees with Leibniz identity: the profile with singleton row $\{sa\}$ at $s$ is admitted for every $a$. Equality of relational profiles is exactly equality of all rows. Thus this is an action model of C. Pure sentences have constant truth at its one object.

## Intensional Choice

Let $F$ be pinned by a closed $P$ and have nonempty row at every arrow. For each of the finitely many orbits of restrictions to $P$, choose a representative $r=s|_P$ and a witness $b_r\in F_s$, with a finite pin. Choose $d$ larger than the sizes of the bases of all those witness pins.

Adjoin a node $c$ with parent list enumerating $P$ and parameter $d$. At every arrow $s$, there is a witness in $F_s$ fixed by the pointwise stabilizer in $G$ of $s[P\cup\{c\}]$. Indeed first transport the representative witness by a symmetry matching its restriction to $s|_P$. Keeping the bases of $s[P]$ fixed, move the remaining base indices of its pin into the payload of $sc$. There are enough fresh entries in every represented class, enough new classes with enough members, and enough ordinary $T$-indices. The required finite partial isomorphism extends to a symmetry. It preserves $F_s$, and the resulting witness is fixed by the indicated stabilizer, since fixing those nodes fixes their displayed base data pointwise.

For each orbit of restrictions to $P\cup\{c\}$ choose such a witness, and extend the choice equivariantly along that orbit. Stabilizer invariance makes this well-defined. The singleton rows so obtained form an admitted property below $F$, uniquely instantiated at every arrow. This works at every argument type and proves necessary Intensional Choice.

## Boolean Completeness

Use the rowwise hull argument of the symmetric infinite classes construction. Let $E$ be the current extension of an admitted family at any relational type, with the family pinned by a closed $P$. Define
$$J_s=\bigcup\{a_u:a\in E,\ u|_P=s|_P\}.$$
This is symmetric by left multiplication, pinned by $P$, and an upper bound. If $Z$ is another upper bound, take a parent-closed pin $Q$ for it. For $a\in E$ with parent-closed pin $L$ and $u|_P=s|_P$, move $L\setminus P$ off $Q$ by $g\in G$ fixing $P$. Then $ga\in E$. Combine $s|_Q$ with $v(gl)=u(l)$ for $l\in L$ to obtain $v\in M$. Consequently
$$a_u=(ga)_v\subseteq Z_v=Z_s.$$
Thus $J$ is least. Applying this to the admitted family of complements and complementing the result gives the required greatest lower bound. This argument concerns admitted families, not arbitrary external subsets of a domain.

## Inextensible Comprehension

Let $E$ be the current extension of any relation with closed pin $P$. It is invariant under $G$ fixing $P$ pointwise. For a restriction $r=s|_P$ define a row $E_r$ as follows:

- If $r$ is not injective, put $E_r=\varnothing$.
- If $r=g|_P$ for some $g\in G$, put $E_r=g[E]$.
- Otherwise, for injective $r$, put $E_r=\bigcup_{u|_P=r}u[E]$.

The second clause is well-defined by invariance. These rows are equivariant and pinned by $P$, and hence define an admitted $Y$ with current extension $E$.

We verify inextensibility, including at arrows where the second clause does not apply. Fix $r=s|_P$, put $R=r[P]$, and take any $t\in M$. For every $b\in E_{tr}$ there exist $a\in E_r$ and $u\in M$ with
$$u|_R=t|_R,\qquad ua=b.\tag{1}$$
Indeed $tr$ and $r$ must be injective. Write $b=hv$ with $v\in E$ and $h|_P=tr$, as permitted by either nonempty clause. Extend $r$ to a unit $k$ of $M$, choosing $k\in G$ in the second clause. Then $a=kv\in E_r$ and $u=hk^{-1}$ work.

We need the stronger fact that in (1) one can arrange agreement with $t$ on any prescribed parent-closed pin $Q$, while allowing the witness $a$ to change. Take a parent-closed pin $L$ for $a$. In the second clause, $R$ is a closed pin and $E_r$ is invariant under its pointwise symmetry stabilizer. Choose a symmetry $j$ fixing $R$ and moving $L\setminus R$ off $Q$. In the third clause, $E_r$ is invariant under **all units of $M$ fixing $R$**, by its union definition. Such a unit $j$ moving $L\setminus R$ off $Q$ exists: prescribe it injectively on $R\cup L$, fixing $R$ and choosing fresh images outside $Q\cup R$ recursively in the infinite base sorts and node fibres, then extend to a unit. Here $R$ is parent-closed even when not a closed pin.

In either case $ja\in E_r$. Combine $t|_Q$ with $v(jl)=u(l)$ for $l\in L$. The prescriptions agree on overlaps by (1), giving $v\in M$ with $v(ja)=b$.

Now suppose at $s$ that every tuple in $E_r$ necessarily satisfies a test $X$ with parent-closed pin $Q$. The strengthened fact gives $b\in X_v=X_t$ for every $b\in E_{tr}$. Thus $sY\le X$. This proves precisely the boxed condition defining inextensibility. The argument also works for the empty tuple. Since the starting relation was arbitrary at the single object, necessary Inextensible Comprehension follows.

## No transversal

Parent-closed pins intersect: combine restrictions of two arrows agreeing on the intersection to see that the intersection of two such pins for an entity is again a pin.

Suppose $F$ selects representatives at type $e$, and take a closed pin $P=P(D)$ for $F$. Choose an individual class $C$ disjoint from $D$ and $a\in C$. The profile $X_s=[s(a)]_\sim$ is admitted and has current extension $C$. Let $Y$ be its unique selected representative, with parent-closed pin $L$.

Every symmetry fixing $P$ pointwise and preserving $C$ setwise fixes $Y$ as an entire entity, by selection and uniqueness. Within-class permutations and permutations of $T$ can move $L\setminus P$ off $L$ while meeting both requirements. For such a $g$, both $L$ and $g[L]$ pin $Y$. Their intersection is contained in $P$, so $P$ pins $Y$. But a symmetry fixing $P$ can exchange $C$ with another class disjoint from $D$. It must fix $Y$, contradicting its current extension. Both forms of Transversal therefore fail.

Plenitude also fails: the actual functional relation assigning $\top$ to one individual $a$ and $\bot$ to all others is definable with parameter $a$. A representing operation would retain these distinct outputs under transport identifying $a$ with another individual, which is impossible. Hence Functional Choice fails as well.

## The signature

We give the signature argument since unrestricted word coordinates would spoil the finite-orbit argument for choice. First take any finite collection of Logical Necessity instances. For each whose universal side is false choose a falsifying assignment to the distinct matching constants. Index these assignments by $j$ and reserve distinct tags $z_j\in T$.

Initially interpret individual names by distinct individuals, for the finitely many names involved. Choose $s_j\in M$ realizing the prescribed individual values and taking $z_j$ to $1$ and all other reserved tags to $0$. These maps can be chosen with right inverses $b_j\in M$: use surjections with sections on the base sorts, then recursively choose surjections with sections on the node fibres over the section's parent lists, filling the other fibres arbitrarily.

For each relational constant $c$, let $V_{j,c}$ be its desired value for assignment $j$, filling unused entries arbitrarily. Define its designated row at $m$ to be $(b_jV_{j,c})_m$ if the transported tags have the marker pattern for $j$, and empty otherwise. This is symmetric and finitely pinned. The markers are fixed under every continuation, so transport by $s_j$ yields exactly $V_{j,c}$, using $s_jb_j=1_M$. Thus each required falsification is possible. Conversely every transported assignment is an assignment at the same object, so universal truth of a pure matrix implies its necessity at the constants. Only the prescribed pure matrices and distinct matching lists are used.

Finally take an ultraproduct over finite collections of instances along an ultrafilter containing every inclusion cone. Use the many-sorted presentation with the arrow monoid, type domains, transports and current application. The action laws, separation of profiles by arrows and tuples, and each term-closure requirement are first-order in this presentation; equivalently the row of a product entity is read by current application after product transport. Separation identifies these entities with actual profiles, and induction translates necessity by quantification over arrows and higher quantifiers by their respective domain sorts. Łoś's theorem therefore preserves all the pure verdicts proved above and gives every signature instance at the designated interpretation. Unfolding into histories carrying the transported constants gives the corresponding rooted interpretation. The construction uses only ordinary ZFC.
