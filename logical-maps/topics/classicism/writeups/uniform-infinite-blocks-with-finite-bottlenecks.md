# Equivariant block models for Boolean completeness and comprehension

We construct two pointed action models sharing their entire type structure. Both satisfy necessary Boolean completeness and necessary Barcan at every applicable type. Inextensible comprehension fails at both points, but the two-hat principle distinguishes them.

## 1. Objects, arrows and types

The construction works for any infinite regular cardinal $\kappa$. The recorded models take $\kappa=\aleph_0$.

Each of two partitioned sets $A,B$ has a distinguished singleton $\{c\}$ and $\kappa$ ordinary blocks of cardinality $\kappa$. Additionally, $B$ has $\kappa$ ordinary blocks of each nonzero cardinality below $\kappa$. There are no other blocks. Arrows are all maps fixing the distinguished point and sending each block into a block. These include the identities and are closed under composition. Write $G_D$ for the group of partition-preserving automorphisms of $D$ fixing $c$.

Individuals at $D$ are its points, transported by the arrows themselves. Recursively, an entity $R$ of relational type $\bar\sigma t$ at $D$ assigns to each arrow $h:D\to E$ a subset $R_h$ of the product of the argument domains at $E$. For propositions the product is a singleton. Admit exactly the profiles satisfying both conditions:

1. Some pin $S\subseteq D$ of cardinality below $\kappa$ determines the extensions: arrows with common target agreeing on $S$ give equal extensions.
2. For every $g\in G_E$, one has $R_{gh}=gR_h$, with the componentwise action on tuples.

Transport is defined by $(hR)_k=R_{kh}$. This profile is equivariant and pinned by $h[S]$. Transport respects identities and composition, so automorphisms act bijectively at every type. Moreover, arrows agreeing on a pin of $R$ give literally identical transported entities, since they continue to agree there after every postcomposition.

Application at an object uses membership in the identity extension. Quantifiers range over the entire admitted domain at that object. Necessity ranges over all outgoing arrows, transporting the parameters. Individual constants denote $c$ and relational constants denote the empty profiles, coherently at both objects.

For a lambda abstraction, its extension at $h$ consists of precisely the tuples satisfying its body with the free parameters transported along $h$. A pin is the union of the finitely many parameter pins, using singleton pins for individuals. Agreement on this union gives identical transported parameters.

Equivariance follows by simultaneous induction on terms and formulas. Application uses equivariance of the profiles; equality uses bijectivity; quantification uses the bijections of the entire typed domains; and necessity reindexes outgoing arrows by precomposition with an automorphism. Boolean operations preserve invariance. The abstraction clause commutes with transport by associativity. For relation-valued bodies one supplies the remaining arguments at the target. This verifies closure under abstraction even with higher quantifiers and modalities.

Equality is literal identity. The singleton tests with extensions $\{ha\}$ are admitted at every argument type and separate distinct entities. Necessary universal coextension is equality of relational profiles, whereas current coextension compares only identity extensions. In particular, the native order $R\le Z$ is inclusion $R_h\subseteq Z_h$ at every outgoing arrow. At propositional type equality to top is truth along every outgoing arrow. These clauses give the required action interpretation of C.

## 2. Boolean completeness at both objects

Fix either object $D$ and an admitted property $X$ of entities of a relational type. Put $\mathcal E=X_{1_D}$. Enlarge a pin $S$ of $X$ to contain $c$ and every block of size below $\kappa$ that it meets. Regularity keeps the enlarged pin below $\kappa$ in size.

Every source automorphism fixing $S$ pointwise preserves $\mathcal E$, by pinning and equivariance. Define a profile by
$$V_h=\bigcup_{f|_S=h|_S}\ \bigcup_{R\in\mathcal E}R_f,$$
where $f$ has the source and target of $h$. This is an admitted profile: it is pinned by $S$, and postcomposition by a target automorphism bijects the indexing arrows in the required way. Taking $f=h$ shows that $V$ is an upper bound.

Let $Z$ be any admitted upper bound, with pin $N\supseteq S$. Suppose $b\in R_f$ contributes to $V_h$, and take a pin $T\supseteq S$ of $R$. There is a source automorphism $u$ fixing $S$ and moving $T\setminus S$ off $N$. In blocks of size $\kappa$ meeting $S$, permute the remaining points. Move the other blocks meeting $T$ to fresh blocks of the same cardinality disjoint from the blocks meeting $N$. This is possible by the multiplicities of the blocks and the completion of the small blocks meeting $S$.

Choose $k$ agreeing with $h$ on $N$ and with $fu^{-1}$ on $u[T]$. The prescriptions agree on their intersection. Any block meeting both prescriptions meets $S$, so its prescribed images lie in a common target block. Extend blockwise to an arrow. Since $uR\in\mathcal E$, we obtain
$$b\in R_{ku}=(uR)_k\subseteq Z_k=Z_h.$$
Thus $V$ is the least upper bound. Applying this construction to the admitted property $\lambda R.X(\neg R)$ and complementing the resulting supremum gives the greatest lower bound of $X$.

This argument treats arbitrary admitted properties, not arbitrary external families. It applies at every relational type at both objects, proving necessary Boolean completeness.

## 3. Barcan at every type

Given $h:D\to E$ and a set $N\subseteq D$ of size below $\kappa$, there is an arrow $j:D\to E$ agreeing with $h$ on $N$ and admitting a section $s:E\to D$. Assign a distinct fresh source block of size $\kappa$ to every ordinary target block, map it onto that block and choose a section within it. Preserve the prescriptions on $N$, fix $c$ and complete the maps blockwise.

Suppose an admitted predicate $R$ necessarily holds of every current entity of its argument type. Take $N$ pinning $R$. For every entity $b$ of that type at $E$, transport functoriality gives
$$b=j(sb)\in R_j=R_h.$$
Hence $R$ holds universally at every continuation. The argument applies at either object and at every type, including propositions. It proves all the stated local and necessary Barcan schemas.

## 4. Failure of inextensible comprehension

At either object $D$, take $a$ in an ordinary block $L$ of size $\kappa$. Let $X_h$ be the block of $h(a)$. This is an admitted property pinned by $\{a\}$.

Suppose an inextensible $Y$ has $Y_{1_D}=L$, and choose a pin $S$ of $Y$ containing $a,c$. Choose $h:D\to B$ sending the ordinary blocks meeting $S$ into distinct ordinary blocks, injectively on $S$, with $L$ sent into a block of size below $\kappa$ large enough for $S\cap L$. There is a blockwise extension $k:B\to D$ of the prescribed inverse on $h[S]$.

Every member of $L$ necessarily satisfies $X$. The identity instance of inextensibility therefore gives $Y\le X$. Consequently $M=Y_h$ has size below $\kappa$.

At $B$ the profile $Z_j=j[M]$ is an admitted test: it is pinned by $M$ and target-equivariant. Every member of $M$ necessarily satisfies it. Inextensibility at $h$ now gives
$$L=Y_{1_D}=Y_{kh}\subseteq Z_k=k[M],$$
which is impossible by cardinality. Inextensible Comprehension therefore fails at each of the two points.

## 5. The two-hat principle at the uniform object

Let $q$ be true at $A$, with pin $S$ containing $c$. We claim that $\Diamond_{\ne}q$ holds at every $h:A\to D$ having a left inverse on $S$.

Such an $h$ is injective on $S$ and reflects block equivalence there. There is a split injection $k:D\to A$ with $kh$ the identity on $S$: embed the blocks meeting $h[S]$ into the corresponding original blocks, extending the prescribed inverse, and embed the remaining ordinary blocks into distinct fresh ordinary blocks. All ordinary blocks of $A$ have size $\kappa$. A blockwise retraction $l$ satisfies $lk=1_D$.

Thus $q_{kh}$ is true, and every proposition true at $D$ remains possible along $k$, witnessed by $l$. No currently true proposition can witness $\Box_{\ne}\neg q$ at $h$. This proves the claim.

Suppose $\hat{\hat\Box}p$ at $A$, witnessed by $q$. Define $r$ to be true precisely at arrows into $A$ agreeing on $S$ with some automorphism of $A$. This is an admitted proposition, pinned by $S$, equivariant and currently true. If $\Diamond r$ holds at $h$, a witnessing continuation followed by the inverse automorphism gives a left inverse of $h$ on $S$. The claim yields $\Diamond_{\ne}q$ there, hence $p$ by the choice of $q$. Thus $r$ witnesses $\Box_{\ne}p$.

## 6. Separation at the mixed object

At $B$ take $a$ in an ordinary singleton block. Let $q$ be true at $h$ exactly when $h(a)$ lies in an ordinary singleton block. This proposition is admitted and currently true.

We show that necessarily $\Diamond_{\ne}q\to q$. If $h(a)=c$, then $q$ is impossible along $h$. Otherwise, if $q_h$ is false, choose $b\ne h(a)$ in the same block. At the target of $h$ the admitted proposition $s$ expressing the distinctness of these two individuals is true. Whenever a continuation $k$ makes $q_{kh}$ true, it identifies the two individuals, rendering $s$ impossible thereafter. Thus $s$ witnesses $\Box_{\ne}\neg q$ at $h$. This proves the asserted implication, so $q$ itself witnesses $\hat{\hat\Box}q$ at $B$.

On the other hand, embed $B$ blockwise into distinct ordinary blocks of $A$, fixing $c$, by a split injection $h:B\to A$. Then $q_h$ is false. Every proposition currently true at $B$ is possible along $h$, using its left inverse. Hence no such proposition witnesses $\Box_{\ne}q$. The two-hat principle fails at $B$.

## 7. Failure of modalized relational choice

At either object, individual inequality is necessarily serial. Suppose a necessarily functional selector entails inequality. Evaluate it at the endomorphism collapsing every individual to $c$. Every target automorphism fixes this arrow under postcomposition, so equivariance makes the selector's extension invariant under every such automorphism. Its unique value at $c$ must therefore be fixed by every automorphism. The only such individual is $c$, since each ordinary block has other blocks of the same size. This contradicts selection from inequality and proves the failure of modalized relational choice.
