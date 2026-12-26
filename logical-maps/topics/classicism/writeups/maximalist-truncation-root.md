# Inextensibility, maximality and weak rigidity

## Action-model conventions

Use the action semantics of *Classicism*, Definition 3.19, and the extension-table presentation of Appendix D. Write $E_h(Y)$ for the extension of a relational entity at an arrow $h$, on the entire target tuple domain. Equality is equality of whole entities, and entailment compares extensions throughout the cone.

Write $M(Y)$ for the unboxed inextensibility matrix and $U=E_1(Y)$. Expanding the inner box shows that $M(Y)$ holds precisely when $Y\le B$ for every admitted relation $B$ satisfying

$$hU\subseteq E_h(B)\quad\text{at every arrow }h.$$

Call such a $B$ a test for $U$. Weak persistence says that $Y$ itself is a test for $U$. Thus weak rigidity says that $Y$ is the least admitted test, whereas inextensibility requires $M$ at every successor. These descriptions include the empty argument tuple.

All the new evaluation sites below admit every current extension at every relational type. Consequently transversal choice holds there: choose representatives externally in ZFC and realize their set by an admitted current extension. In the one-object construction this also establishes necessary transversal choice.

## Two maximalist extensions

Use the signature-definable coalesced point, **public coalesced-definable-root-signature**, as cited in **public stone-terminal-cantor**, ‘Current Barcan and signature witnesses’, in a free signature enlarged by infinitely many fresh names of every type. The cited construction supplies signature Possibility+ at that point. Free expansion is conservative, by replacement of the finitely many additional constants in a derivation with fresh variables.

Write $D$ for its individual domain. There are distinct $d_0,d_1,\ldots$ in $D$ outside the interpretations of the original individual names. Indeed, inequalities between distinct fresh individual names and between fresh and original names are consistent, as witnessed by ordinary extensional models. The empty-tuple possibility schema makes each such inequality possible, and equality is preserved by transport.

In both extensions the new root has individual domain $D$ and an identity-individual entrance to the old point. Interpret original relational names with their prescribed old coordinates. Thus eligible tuples and all original interpretations are preserved by this entrance. Every old possibility witness for the original signature remains accessible by composition. This proves signature Possibility+ at the new root. A closed identity not provable in the original calculus has consistent negation, hence possible negation; preservation of equality therefore gives its actual negation. Conservativity gives the pure distinctness schema as well.

### Truncation loops

Put $g_n(d_j)=d_{\min(n,j)}$, fixing all remaining individuals, and put $g_\infty=1$. The root loops compose by minimum. Include entrances $i_n$ to the old point acting on individuals by $g_n$, with $i_ng_m=i_{\min(n,m)}$, and all their old continuations. No old arrow returns.

Recursively, a relational entity consists of a root extension table $U_n$ and a sequence $v_n$ of whole old entities of the same type. Each sequence is eventually equal to its value at $\infty$. Loop transport precomposes both indices by minimum; entrance transport selects $v_n$. Give original relational names constant loop tables and constant old coordinates.

These domains satisfy the composition equations literally. Each fixed parameter transported by $g_n$ is eventually its original entity, and its entrance values eventually equal its $i_\infty$ value. For abstraction a finite assignment therefore stabilizes before the bound arguments are supplied, giving one stabilization bound for the entire extension. At entrances use the old term on the transported assignment. Application slices the loop table at the transported argument and uses old application in the old coordinate. These operations commute with reindexing by the composition equations. This verifies typed closure, including partial applications and quantification over the full target domains.

Every true proposition $p$ contains a final segment of loop indices including $\infty$. Take $q$ supported just on this segment, with bottom old coordinates. Its possibility region is exactly that segment: composition can only decrease the index, and old exits cannot return. Thus $q\land\Box(\Diamond q\to p)$ holds. Every truth is ND-necessary.

Any coextension $Y$ of the universal individual property has $U_n=D$ at all sufficiently large finite indices. At one such $n$ take a test universal everywhere except for extension $g_nD$ at that loop. This is an admitted table containing every transported current individual. It omits $d_{n+1}$ there, so even $M(Y)$ fails.

### Converging sections

Instead take objects $W,V$, arrows $h_n:W\to V$ and $k:V\to W$ subject to $kh_n=1_W$. The other endomorphisms of $V$ are $h_nk$. Include the old entrance from $W$, its composite with $k$, and all old continuations.

Individuals are $D$ at $W$ and $D\times\{0,1\}$ at $V$. The map $k$ forgets the bit; $h_n$ gives bit zero except at $d_n$, where it gives bit one.

A relational $W$-entity comprises an arbitrary current extension, an eventually constant sequence of $V$-extensions, and a whole old coordinate. A $V$-entity comprises an arbitrary current extension and a whole $W$-entity. Transport by $k$ projects to the latter; $h_n$ pairs the $n$th extension with the original $W$-entity. The old entrance projects to the old coordinate. Form the domains in order of argument types, taking $W$ before $V$ at each new type.

Each fixed $W$-parameter has eventually identical $h_n$ images. The preceding uniform abstraction and slicing argument applies at $W$; at $V$ use the unrestricted current extension and the term on the $k$-transported assignment. The equations $kh_n=1_W$ verify reindexing, including the composites $h_nk$. Original relational names may have constant section tables; original individual names have bit zero on every section.

The proposition supported just on $1_W$ is a strongest truth. Suppose that $Y$ were an inextensible coextension of the universal individual property at $W$. A test universal except for extension $h_nD$ at section $n$ forces $U=E_{h_n}(Y)\subseteq h_nD$.

Now apply the successor matrix to $h_nY$ at $V$. Take a test with universal current extension and with $W$ coordinate universal except for current extension $kU$ at $W$. It contains every transport of $U$, including those along $h_mk$ and the old exits. The matrix forces $D\subseteq kU$. Since $k$ restricts to a bijection on $h_nD$, it follows that $U=h_nD$. These images do not eventually stabilize, a contradiction.

A weakly rigid coextension would likewise require these exact images, by weak persistence and the first test alone.

## Independent truncated shifts

Let $A=\mathbb N^{\mathbb N}$ act additively on individuals by

$$a(i,j)=(i,\max(0,j-a_i)).$$

A cap is a finitely supported vector $s\in A$. At every relational type admit all extension tables $E_a$ depending only on $a\wedge s$ for some cap $s$, with coordinatewise minimum. Transport translates the index. These are finite-pinning domains: the individual $(i,s_i)$ observes the capped coordinate. Each entity's translate depends on finitely many capped coordinates, so abstraction on transported parameters has a common cap for all bound tuples. Slicing uses the caps of both operands. Both operations commute with translation. Signature interpretations are designated assignments.

For a true proposition choose a true index maximizing the sum of its capped coordinates. Any subsequent change to falsity strictly increases that sum and precludes a return to truth. This proves Grz and, since there is one object, necessary Grz.

Every shift is surjective at every type. For a table $X$ a preimage under $a$ is given at $b$ by $E_{(b-a)^+}(X)$, still finitely capped. Individuals have evident preimages.

We also need the following disjoint-square property for disjointly supported $u,v$ with $u$ finitely supported:

$$vx=uy\quad\Longrightarrow\quad\exists z\,(uz=x\land vz=y).$$

For individuals work on their one active coordinate. For tables prescribe $E_{b-u}(x)$ when $b\ge u$ and $E_{(b-v)^+}(y)$ otherwise. The two upper-cone prescriptions agree on their overlap by hypothesis. The case distinction and values are finitely capped. The property extends componentwise to tuples.

### Weak rigidity under transport

Let $Y$ be weakly rigid, with cap $s$ and current extension $U$. First, its translates are weakly rigid. For persistence, at fixed $b$ the table with extension $\{x:bx\in E_{c+b}(Y)\}$ at $c$ is a test for $U$. Minimality gives $bE_c(Y)\subseteq E_{c+b}(Y)$.

For minimality after a finitely supported shift $a$, given a test $B$ for $aY$, use $E_{c-a}(B)$ on $c\ge a$ and the universal extension elsewhere. This is admitted and contains every $cU$ by persistence. Minimality gives $aY\le B$. For general $a$ the translate equals the translate by $a\wedge s$.

Conversely, let $u$ be finitely supported. Define a lift $L$ by

$$E_b(L)=(u-d)^{-1}E_{b-d}(Y),\qquad d=b\wedge u,$$

using inverse image on tuples. It is finitely capped, $uL=Y$, and its current extension is $u^{-1}U$. Persistence follows from $(u-d)+b=(b-d)+u$.

For any test $B$ containing every transport of $u^{-1}U$, form a test for $Y$ at index $c$ by requiring, for every $d\le u$ with $c\wedge(u-d)=0$, that every $(u-d)$-preimage of the tested tuple belong to $E_{d+c}(B)$. This finite conjunction is finitely capped.

It contains $cU$: given $x\in U$ and $(u-d)y=cx$, the disjoint square supplies $z$ with $(u-d)z=x$ and $cz=y$. Lift $z$ through $d$ to $w$ by surjectivity. Then $uw=x$ and $(d+c)w=y$, as required. Minimality of $Y$ now gives $L\le B$ by choosing $d=b\wedge u$ and $c=b-d$. Thus $L$ is weakly rigid.

For arbitrary $a$, take $u$ equal to $a$ on the support of $s$ and zero elsewhere. The residual $a-u$ fixes $Y$, so the lift satisfies $aL=Y$. Hence shifts map the weakly rigid entities onto precisely themselves. The property of weak rigidity has this same extension at every index, exactly the direct image of its current extension. It is therefore weakly rigid at every relational type, necessarily.

### Failure of comprehension

Take the admitted current individual extension $\{(i,1):i\in\mathbb N\}$. For any coextension choose $i$ outside its cap and shift by one on coordinate $i$ alone. Its extension there still contains $(i,1)$. The admitted test universal except for omitting $(i,1)$ whenever the $i$th shift is positive contains every direct image of the initial extension. This refutes even the unboxed matrix, and hence both inextensible comprehension and necessary weakly rigid comprehension.
