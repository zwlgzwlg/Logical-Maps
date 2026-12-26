# Delayed site copies and the rigidity of rigidity

## Represented powers

In the [shrinking-colour model](coloured-pair-labels-with-uniform-names.html#analytic-necessitism) only the non-nullary relational types need witnesses. At each such type let $C$ be the union of the number and real labels of the displayed structure. Every arrow fixes each label. For each $k\ge1$ and $A\subseteq C^k$, form the relation with extension $A$ on every arrow. This table is admitted with empty pin and is rigid. Its extension at each arrow is exactly the image of its current members. Now take the property listing precisely these tables for all $A\subseteq C^k$, again with the same extension at every arrow. Each listed table is itself fixed, so the property is admitted and rigid by the same argument. At any observation restrict the current extension of a proposed relation to $C^k$ to get its representative on the list. This gives every finite list of represented powers simultaneously. The assertions are pure sentences, so they also hold in the compactness construction with glued names.

This application to shrinking colours is by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 26 December 2026.

## An alternative with one individual

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026.

Here the labels can move. It suffices that every arrow acts injectively on them and that the images of each chosen subset of tuples can be prescribed by the grade alone. The example also separates necessary Rigid Rigidity from Tame Rigidity by allowing the copies used to lift rigid relations to appear after a delay.

The construction uses the pinned-profile semantics of *Graded maps collapsing a large part into a pair [one individual]*, but changes both the coefficient monoid and its observations. The important feature is a supply of delayed copies of **every** site sort. They allow lifting rigid relations without requiring lifts of arbitrary relations to be rigid.

## Delays on the auxiliary sites

Take disjoint countably infinite fibres $I_{A,r}$, for $A\in\{L,B,D\}$ and $r\in\mathbb N$, and let $I$ be their union. Write $I_A=I_{A,0}$. For a site in $I_{A,r}$ the permitted outputs of a grade $n$ map are as follows:

* If $n\le r$, the output lies in $I_{A,r-n}$.
* If $n>r$, put $k=n-r$. For $A=L$ the output lies in $I_B$ if $k=1$, and in $I_B\cup I_D$ otherwise. For $A=B,D$ the output lies in $I_D$.

Take all these maps, tagged with their grades. Compose functions and add grades. These rules are closed under composition: after exhausting the delay, a positive step from $B$ or $D$ leads to $D$, and two positive steps from $L$ lead to $D$, which is permitted at every excess grade at least two. The identity has grade zero.

The model has one object and a single fixed individual. Recursively, an entity of relational type is a profile $X$ assigning to each arrow $h$ a set $X_h$ of argument tuples from the already constructed domains. For propositions use the empty tuple. Require that some finite pin of site inputs determines the extension together with the grade: agreement on these observations implies equality of extensions. Transport is $(hX)_j=X_{jh}$. Interpret all relational constants by bottom and individual constants by the unique individual, for arbitrary fixed $\Sigma$.

Transport preserves admission: a site pin $P$ becomes $h(P)$, using the underlying map. If two arrows agree on the observations for a parameter, they give literally identical transported parameters, since agreement persists under common left composition. Thus a lambda abstraction has a pin given by the union of the pins of its finitely many parameters: at an arrow its extension is computed with those transported parameters and arbitrary current arguments. This applies also to matrices with identity, quantifiers over entire admitted domains, and modalities. The usual induction gives evaluation at an arrow by transport to the sole object; identity compares whole entities, not current extensions. These are consequently intensional action models of C. Every true closed pure sentence holds necessarily.

## A finite-pin test

Write $S=F_1$ and $hS=\{h\bar x:\bar x\in S\}$. Persistence says $hS\subseteq F_h$ also after every transport. The unboxed inextensibility test at the current point is equivalent to the following condition:

> For every $h$, every $z\in F_h$ and every finite choice of pins, there is an arrow $b$ agreeing with $h$ on those observations, including grade, with $z\in bS$.

Indeed, a test relation necessarily holding of every tuple in $S$ contains $bS$ at every $b$; use its pins. Conversely, if the condition fails, admit the test which excludes just $z$ on that observation class and includes everything elsewhere. It necessarily holds of all current instances but is not entailed by $F$. This uses an admitted profile, not a quantification over external sets. Inextensibility requires the test after every arrow. In particular, exact image profiles, when admitted, are rigid.

## Failure of tameness

Choose a two-colouring of $I$ taking both colours in each fibre. Let $p_i$ be the proposition testing whether the output of site $i$ has colour one. These propositions are distinct: even at grade one the outputs of different inputs can be chosen independently with opposite colours. Moreover $hp_i=p_{h(i)}$.

Define a property $F$ of propositions by taking the codes of all sites in $I_L$ at grade zero, in $I_B$ at grade one, and in $I_B\cup I_D$ at every larger grade. This profile needs no pins. The output rules give persistence at every arrow. It passes the current finite-pin test: at positive grade, choose an unpinned input in $I_L$ and send it to the desired site while respecting the tested observations. At grade zero the same argument works. Thus $F$ is weakly rigid.

After a grade-one arrow its current instances are exactly the $I_B$ codes. The test containing those codes at grade zero and just the $I_D$ codes at positive grades necessarily holds of all these instances. Yet at the next grade-one arrow the transported property includes $I_B$ codes as well. Hence it is not inextensible there. This refutes both forms of Tame Rigidity.

## Lifting rigid relations

For $d\ge0$ call a map $v:I\to I$ a delay-$d$ map if it sends each $I_{A,r}$ into $I_{A,r+d}$. No injectivity is required. For a relational entity $x$ define $E_{d,v}x$ by empty extensions below grade $d$ and, at an arrow $h$ of grade $m\ge d$, by

$$ (E_{d,v}x)_h=x_{(hv,m-d)}. $$

Here and below compositions in coefficient slots use the underlying functions. The output rules make $(hv,m-d)$ an arrow. The image under $v$ of a pin for $x$ suffices. For individuals let $E$ act identically, and extend it componentwise to tuples. Transport through $h$ gives $E_{d-m,hv}x$ if $m<d$, and $(hv,m-d)x$ otherwise. These are equalities of entities by evaluation at every subsequent arrow.

Fix a rigid relation $Y$, a finite pin $N$ for it, and $S=Y_1$. For $d>0$ and a delay-$d$ map $v$, construct $H(d,v)$ as follows, at grade $m$:

$$ H(d,v)_h=\begin{cases}
\{E_{d-m,w}x:x\in S,\ w\text{ a delay-}(d-m)\text{ map},\ w|_N=(hv)|_N\},&m<d,\\
Y_{(hv,m-d)},&m\ge d.
\end{cases} $$

It is admitted with pin $v(N)$. Transport through $h$ gives $H(d-m,hv)$ below the threshold, and $(hv,m-d)Y$ at or above it. In particular, once the threshold is reached the transported relation is rigid.

We verify persistence and the current inextensibility test uniformly for every $H(d,v)$. Its current instances are the $E_{d,w}x$ with $x\in S$ and $w|_N=v|_N$. Their images below threshold belong to the displayed extension. At or above threshold their images belong to $Y_{(hw,m-d)}$ by persistence of $Y$; this equals $Y_{(hv,m-d)}$ by the pin. Together with the transport description this proves persistence everywhere.

Fix $h$ of grade $m$ and an arbitrary finite tested pin $P$. Below threshold, a desired instance has the form $E_{d-m,u}x$ with $u|_N=(hv)|_N$. Choose a delay-$d$ map $w$ agreeing with $v$ on $N$ and injective off $N$ there taking fresh values outside $P\cup v(N)$. This is possible fibre by fibre. Choose a grade-$m$ map $b$ agreeing with $h$ on $P\cup v(N)$ and satisfying $bw=u$ elsewhere on the chosen fresh inputs. The output sorts permit precisely these assignments. Then $b(E_{d,w}x)=E_{d-m,u}x$.

At or above threshold, for $z\in Y_{(hv,m-d)}$, use the current inextensibility test for $Y$ with pin $N$. There are a grade-$(m-d)$ map $a$ agreeing with $hv$ on $N$ and $x\in S$ with $ax=z$. Choose $w$ as before and prescribe $bw=a$, keeping $b=h$ on $P\cup v(N)$. Again the delayed output rule permits every prescription, including when $m=d$ because arbitrary fibre-preserving maps are allowed at grade zero. Now $b(E_{d,w}x)=z$. This proves the test. The transport description proves it at every subsequent arrow, so $H(d,v)$ is rigid.

Finally let $h$ have grade $d$ and let $P$ be any finite tested pin. Choose an injective delay-$d$ map $v$ avoiding $P$ and a grade-$d$ map $s$ agreeing with $h$ on $P$ with $sv=\mathrm{id}$. For $d>0$, $sH(d,v)=Y$ literally. For $d=0$, $v$ is itself an arrow and $s(vY)=Y$, with $vY$ rigid. Thus every rigid relation is an image of a rigid relation through an arrow agreeing with any specified finite observations of $h$.

The property of rigidity is pure and persistent, with the same extension of rigid entities at every arrow. The preceding lifting statement is exactly its finite-pin test. It is therefore rigid, necessarily, at every required type.

## Analysis

At every relational type choose continuum many binary sequences whose tails remain pairwise distinct after every common finite shift (repeat each bit of a real code infinitely often). Use full or empty extensions according to the bit indexed by grade. Their transports depend only on grade and remain distinct. Label a standard real number structure with these entities. For each relation on its carrier use the profile of exact transported tuples. These profiles depend only on grade, are rigid, and supply the structure relations. At every finite arity take the exact image family of the profiles for **all** subsets of carrier tuples. This too depends only on grade and is rigid. At every arrow the transported labels are still distinct, so these profiles represent every subset of their tuples, in particular every admitted relation restricted to them. Full current extensions are available by constant profiles, so the standard real structure continues to satisfy the required higher-order conditions. At the singleton individual type the antecedent is impossible. This proves Second-Order Analytic Necessitism for every finite list of arities.
