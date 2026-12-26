# Distinctness can persist while Rigid Power fails at a successor

At one point, things of every type that are distinct remain distinct, Actuality holds, and there is a transversal of coextension at every type. At a successor neither Rigid Power nor Weakly Rigid Power holds. The obstruction is a rigid binary-coordinate graph whose two projections cannot both be represented at the earlier point.

## The two-object model

There are objects $w,v$, an arrow $f:w\to v$, two arrows $j_0,j_1:v\to w$, and the equations $j_i f=1_w$. The other endomorphisms at $v$ are $fj_0,fj_1$ and there are no other arrows. The individuals at $w$ form $A=\mathbb N\times\{0,1\}$. The individuals at $v$ form $A^2$, with $f$ the diagonal and $j_i$ the two projections. Let $G$ independently exchange the two members of each pair in $A$; it acts diagonally on $A^2$. A set or entity is supported if fixing finitely many pair indices pointwise suffices to preserve it.

For a relational type with input tuple domains $D^w,D^v$, define

$$
D_\tau(w)=\{(S,U): S\subseteq D^w,\ U\subseteq D^v,\text{ and one finite pin supports both}\},
\qquad
D_\tau(v)=\mathcal P(D^v)\times D_\tau(w)\times D_\tau(w).
$$

The group acts on each coordinate by its action on lower types. At $v$ the first coordinate is an unrestricted subset. Application reads the first coordinate at either object. On these carriers set

$$f(S,U)=(U,(S,U),(S,U)),\qquad j_i(B,y_0,y_1)=y_i.$$

The maps are equivariant and satisfy the category equations. A root pair gives its actual extension at $1_w$ and the extension $U$ at $f$. A triple at $v$ supplies its actual extension and the extensions of each of its two $w$-coordinates, giving its values at all five arrows out of $v$. Thus distinct relational entities are distinguished at some continuation and tuple.

For a lambda at $w$ take the actual extension of its body at $w$ and the extension at $v$ on the $f$-images of the parameters. The ordinary group action commutes with evaluation: it preserves the arrow maps, equality, application, and permutes the entire domains of bound variables at each object. Hence the finite union of the parameters’ pins supports both complete extensions. For a lambda at $v$ take the actual extension of its body, and take the two whole $w$-lambdas on the parameter lists transported by $j_0,j_1$. The $f$-image of a $w$-lambda agrees with the corresponding $v$-lambda even in its two return coordinates because $j_i f=1_w$. These clauses give the term-and-transport induction at all types. No finite pin is imposed on the first extension at $v$. All original relational names may denote top and any individual names may use a fixed individual at $w$ and its diagonal at $v$.

Every map out of $w$ is either the identity or $f$, and $f$ has a left inverse at every type. This proves unboxed ND there. Its propositional algebra is $2\times2$, so the identity-only proposition is a true atom. At each relation type the pair $(S,\varnothing)$ represents the actual extension $S$. The current class of precisely those pairs is $G$-invariant, so using it as a first extension with empty extension at $v$ gives an admitted predicate selecting exactly one representative of each actual coextension class. This is Transversal as defined on the map.

## A rigid bound and its two projections

Let $E\subset A$ consist of both members of each even-indexed pair. It is $G$-invariant. Choose a bijection $b:A\to A$ sending $E$ onto $\mathbb N\times\{0\}$, which has no finite support. Write $\Delta S=\{(a,a):a\in S\}$. The individual property $U=(A,\Delta A)$ at $w$ has exactly the transported images of its current members at every arrow. The same holds of $Y=(E,\Delta E)$. A relation with this exact image property at every continuation is rigid: current members persist, and any tester holding necessarily of them must hold of all those images. The exact image property is hereditary by composition.

At $v$ take $F=(\mathrm{graph}(b),U,U)$. Its actual extension can be arbitrary. Its extensions at $j_i$ are the entire $A$, the projections of that graph, and its extensions at $fj_i$ are $\Delta A$. These are exactly the images under all the respective arrows. Hence $F$ is rigid. At $j_0$ the relation $Y$ is a rigid subrelation of $j_0F=U$.

If $Z\le F$ is weakly rigid at $v$, write $B'$ for its actual extension. For either projection $j_i$ we claim

$$(j_iZ)_{1_w}=j_i[B'].$$

Persistence gives inclusion from right to left. If $a\notin j_i[B']$, use the $v$-tester with full actual extension, with top in its other $w$-coordinate, and with $(A\setminus\{a\},A^2)$ in its $i$th coordinate. This is an admitted tester, since one pair index supports the deletion. Among the five arrows out of $v$ it excludes $a$ only in the current observation at $j_i$. Every member of $B'$ necessarily passes. Weak inextensibility therefore excludes $a$ from $(j_iZ)_{1_w}$, proving the equality.

If $j_0Z=Y$, this equality forces the first projection of $B'\subseteq\mathrm{graph}(b)$ to be exactly $E$. Hence its second projection is $b[E]$, which by the same equality is the actual extension of $j_1 Z$. Such an extension must be finitely supported at $w$, a contradiction. Thus no weakly rigid subrelation of $F$ transports to $Y$ along $j_0$.

Finally use a tester on individual properties which is full at $v$, top at $j_1$, and at $j_0$ excludes only $Y$ in the actual extension at $w$, with full extension at $f$. This is admitted since $Y$ is itself invariant. It holds necessarily of every current rigid or weakly rigid subrelation of $F$. At $j_0$, however, $Y$ is a rigid subrelation of the transported bound and the tester excludes it. Thus both power properties of $F$ fail weak inextensibility at $v$, giving the announced failures of the necessary principles at $w$.

## Both powers hold at the source

Apply the [inverse-image test](functional-choice-over-supported-stages.html#lifting-subrelations-by-their-current-extensions). Every current field $S$ admitted at $w$ has its direct-image profile $(S,f[S])$, since $f$ commutes with flips. Now let $Z$ at $v$ be weakly rigid below the transported bound, with current extension $B'\subseteq f[S]$. **One** return suffices. The test used above gives $(j_0 Z)_{1_w}=j_0[B']$ for tuples of any type. Deleting a single tuple at this return is allowed because its finitely many source components together have finite support. Since $j_0 f=1$, this extension is exactly $S\cap f^{-1}[B']$. It is therefore supported, even if a general extension at $v$ has no support. The test gives both powers, Rigid Comprehension and Tame Rigidity.

Boolean Completeness also holds at $w$. For any admitted family of source relations, its actual extension is invariant under the flips fixing a finite pin. Take the union of its members in each of their two extensions. Those same flips preserve the resulting pair, which is therefore a source entity. The order is inclusion in each extension, making this pair the least upper bound.


## Why unrestricted choice at the root matters

Every actual extension at $v$ is available, so in ZFC we can also pick one member of each coextension class there. Together with the empty second coordinates at $w$ this gives necessary Transversal. Yet the equivalence of individuals in the same pair has no supported transversal at $w$. The serial relation asking a nonempty individual property to choose one of its members, with arbitrary output at the empty property, has no supported selecting graph either. Apply it to the actual two-element pair with empty successor extension and flip that pair outside the graph's pin.

Even Intensional Choice fails at $w$. Use the property of individual predicates that accepts everything here and, at $f$, accepts exactly the predicates whose current extension contains exactly one member of each diagonal pair
$\{(a,a): a\in\{i\}\times\{0,1\}\}$.
This specification is invariant and necessarily inhabited since every current extension at $v$ is available. Each such predicate is moved by the flip of **every** pair. No finitely supported singleton extension at $f$ can select one. This is the [support obstruction for words](free-words-supported-pair-flips.html#intensional-choice-and-the-number-of-words) at just one arrow, where the target itself admits unsupported values.
