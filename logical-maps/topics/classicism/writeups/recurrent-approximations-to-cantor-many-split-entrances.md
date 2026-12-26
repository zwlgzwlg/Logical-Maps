# Approximating split entrances and separating self-atoms

## Table semantics

Use the action semantics of Classicism, with composition read right to left. An entity of relational type $\bar\sigma t$ at $w$ has an extension at each arrow $f:w\to b$, on the product of the argument domains **at $b$**. For propositions the extension is a bit. Transport is shift:
$$
(fX)_g=X_{gf}.
$$
The identity row is the current extension. Equality is equality of entire tables, and the relational order is rowwise inclusion. The individual domain is constantly a singleton. Interpret individual names by its member and relational names by top, coherently at all objects.

We use the approximation principle of *Two returns with a common image on all parameters from the entrance* (public atomic-two-returns), but change both the category and the admission conditions. In particular, the approximation conditions below apply also after an arbitrary path back to the evaluation point.

## A recurrent category

Put $A=2^{\mathbb N}$ with its usual Cantor topology. Take objects $Z,r,s$ and generators
$$
 u_a:Z\to s,\quad d:Z\to r,\quad h_a:r\to s,\quad
 j_0,j_1:s\to r,\quad L:s\to s,\quad v:r\to Z
$$
for $a\in A$, subject only to
$$
 j_i h_a=1_r,\qquad Lh_a=h_a,\qquad j_iL=j_i,
 \qquad j_i u_a=d.
$$
In particular, $v$ is free. The displayed reductions terminate and their only overlapping left sides occur in $j_iLh_a$, with common reduction $1_r$. Thus reduced paths are unique.

Between consecutive occurrences of $v$, the nonidentity paths are precisely the following, with the identity included in the $L^n$ family at $s$:

- from $Z$: $d,L^nu_a,h_a d$;
- from $r$: $h_a$;
- from $s$: $j_i,L^n,h_a j_i$.

Here $n\geq0$. In particular, every path ending at $r$ is $1_r$, some $j_i$, or $d g$ for a path $g$ ending at $Z$. Every path ending at $s$ other than an ordinary power or an approximating path $L^nu_a g$ has the form $h_a f$ with $f$ ending at $r$. These last factorizations have unique indices and prefixes in reduced form.

## Admission and closure

Recursively on types, admit all tables $X$ at $w$ satisfying the following conditions, with equality of extensions as sets on the entire target product:

1. For every $f:w\to r$, the map $a\mapsto X_{h_a f}$ is locally constant.
2. For every $g:w\to Z$ and $a\in A$, eventually in $n$,
$$
 X_{L^nu_a g}=X_{h_a d g}.
$$

All shifts preserve admission by precomposition. The conditions do not constrain the identity row, so every current extension is available, at every type and every object.

Crucially, the corresponding assertions hold for **whole transported entities**. For the first, every continuation from $s$ either is $L^k$ or factors through one of the $j_i$. Powers fix $h_a$ and the latter continuations erase its index. Thus the neighborhood witnessing local constancy of the displayed row already witnesses local constancy of $h_a fX$ as a whole entity. For the second, powers merely increase $n$, and continuations through either return agree on both sides since
$$
 j_iL^nu_a g=d g=j_i h_a d g.
$$
Consequently $L^nu_a gX=h_a d gX$ as entire entities for all sufficiently large $n$.

For a finite parameter tuple, intersect the neighborhoods or take the maximum of the thresholds. At the compared arrows the target is the same object and all transported parameters agree literally. An abstract therefore has equal extensions there, for arbitrary bound arguments in the target domains. This proves admission for abstracts, including those containing higher quantification and modal operators. Application is the usual table slicing with shifted arguments; the same whole-parameter argument proves its admission. Shift composition gives substitution and the conversions, and an H-equivalence gives identical abstract rows on all target arguments, as required for C. No restriction on quantified arguments to entrance images has been made.

## Atoms and recurrence

Call an arrow exceptional if it has form $h_a f$. A table supported on a single nonexceptional arrow, with a singleton tuple there, is admitted: the first condition is vacuous on its support and each approximation sequence has at most one occupied term. Such a table is an atom.

Every nonexceptional arrow $p$ satisfies
$$
 kp=p\quad\Longrightarrow\quad k=1_{\operatorname{cod}p}.
$$
Indeed the number of occurrences of $v$ is additive, so $k$ contains none. At $Z$ and $r$ there is then no nonidentity endomorphism. At $s$, a positive power of $L$ increases the ordinary exponent of a nonexceptional path, whereas $h_a j_i$ makes the result exceptional. Hence the indicated singleton atom transports at its only instantiation to a current-only singleton, itself an atom. It is a self-atom.

At $Z$, every exceptional path has form $h_a d g$. Occupancy there entails occupancy along sufficiently late $L^nu_a g$. Thus every nonzero table at $Z$, at every relational type, contains one of the singleton self-atoms just described. This proves both self-atomicity schemas and propositional atomicity there.

At any object a scalar atom containing a nonexceptional position must equal its singleton. A nonzero scalar supported entirely on exceptional positions cannot be an atom. Indeed its occupied position $h_a f$ cannot have $f=d g$, by approximation. Thus $f=1_r$ or $f=j_i$. Local constancy supplies a cylinder about $a$ on which the scalar is true. Split that cylinder into two nonempty clopen subcylinders. The scalar supported on the positions $h_b f$ for $b$ in just one subcylinder is admitted, nonzero and strictly smaller: these positions are not limits required by condition 2. This proves necessary Atoms are Self-atoms at type $t$.

The category is strongly connected. A closed sentence true at $Z$ is therefore possible from every object, since the interpretation of the signature is coherent and independent of the path of arrival. This gives Signature B and Pure B at $Z$.

Nevertheless no true proposition $P$ at $r$ is strong. For any $a$, the transport $h_aP$ is true on both $j_0$ and $j_1$. The admitted scalar singleton at $j_0$ separates them. Thus $h_aP$ entails neither that scalar nor its negation. Since $d$ reaches $r$, necessary Strong Actuality fails at $Z$.

## Infinity and represented powers

Write $\ell(f)$ for the number of occurrences of $v$ in a reduced path. It is additive, and from every object there are paths of every nonnegative degree, by traversing $v$ repeatedly with intervening paths through $d$.

At every relational type there are continuum many labels at $Z$ remaining pairwise distinct after every transport. For $B\subseteq\mathbb N$, use the table whose row at $f$ is full exactly when
$$
 \nu_2(\ell(f)+1)\in B,
$$
and empty otherwise, where $\nu_2$ is the exponent of 2. These tables satisfy both admission conditions because the compared arrows have equal degree. Every tail of the degree sequence realizes every value of $\nu_2(n+1)$, proving the asserted persistent distinctness. The argument products are nonempty, including the empty product for propositions.

In particular every propositional domain is infinite. Since arbitrary current extensions are admitted also at the higher property types, the ordinary finite-cardinality induction has its standard finite cut: the property of externally finite extensions is an available current inductive test, and empty extension and single-element adjunction generate every finite extension. The universal extension cannot have finite cardinality. This establishes necessary Infinity.

For clarity, the exact-image construction used for analysis in *A split root over partial-injection and multiset sites, two returns from one site* applies here with degree labels in place of site labels. Choose distinct labels for a standard number and real structure at any relational carrier type. For every relation on these labels prescribe at each $f$ exactly its direct image on the transported labels, with no other tuples. These prescriptions are admitted: the label transports as **whole entities** agree at arrows of equal degree with the same target. The same observation applies recursively to relations on the resulting relation labels. Transport of each diagram is its exact image along every continuation, and distinct labels stay distinct. These are rigid diagrams, not merely diagrams with the same current cardinalities.

In particular, take the standard structural relations and, for each requested arity, the exact-image family of all the diagram relations obtained from subsets of the appropriate product of numbers and reals. Different subsets remain different even in current extension at every target. Every target relation restricts on the diagram to one of these subsets, so the family necessarily represents it. The standard structure satisfies the real-structure conditions at each target, with full current higher-order tests. This gives the rigid structure and all the required represented powers simultaneously. At the individual carrier the antecedent is impossible. Thus Second-Order Analytic Necessitism holds at $Z$.

## A single return with branching ordinary paths

For the second model take the [base construction](finite-fork-over-unique-return.html) on the free monoid with two generators $K_0,K_1$. Its rules are precisely $jh=1_r$, $K_i h=h$, $jK_i=j$. The unique return gives Functional Choice, hence Plenitude. The same calculation there proves necessary Strong Actuality and exhibits the two generators as a self-atom which is no atom.
