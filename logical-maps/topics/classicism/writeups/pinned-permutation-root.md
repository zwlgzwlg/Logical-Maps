# Pinned permutation models and a full root

Two constructions give counterexamples to four implications. The first uses invertible arrows to obstruct Transversal while retaining Vicinity, and further arrows to implement the signature schemata. The second places a full current extension space above the obstruction, with a restriction on transport that guarantees entailment of ND-necessity.

## 1. The permutation site

Partition a set $A$ into $\aleph_1$ classes of size $\aleph_1$, with equivalence relation $E$. Write $M=\operatorname{Sym}(A)$ and $G=\operatorname{Aut}(A,E)$, allowing permutations of the classes. Let $W$ be a free word monoid, possibly trivial. The site $s$ has loop monoid $M\times W$, with composition written with the later arrow on the left. Individuals form a singleton, with identity transport.

Recursively, a relation of type $\bar\sigma t$ is a table $R(f,w)$ of subsets of the product of the local argument domains, subject to two conditions:

1. $R(gf,w)=g[R(f,w)]$ for $g\in G$, acting on the arguments by transport along $(g,1)$.
2. There is a countable set $P\subseteq A$, called a pin, such that $R(f,w)$ depends only on $f|P$ and $w$.

Include every such table. The empty argument list gives propositions. Current extension is the entry at the identity, and transport is

$$(T_{h,v}R)(f,w)=R(fh,wv).$$

These definitions are recursive on types: the action on the argument domains is already defined when the table conditions are imposed. Transport preserves left equivariance and sends a pin $P$ to $h[P]$. The transport laws follow from associativity. In particular the transports by $G$ are bijections, and the first condition says that they preserve current application, including truth for propositions.

### Closure and identity

Here are the action-model checks, also applicable when the alphabet is infinite. Application to current arguments has the residual table obtained at each arrow by applying the transported relation to the transported arguments. It is left-equivariant and pinned by the union of the pins involved. The same description works for partial application. Boolean operations preserve these conditions. Quantification at a site uses its entire domain; left multiplication by $g\in G$ transports the quantified arguments bijectively over that domain. Necessity tests truth at all outgoing arrows, and right multiplication by $(g,1)$ permutes those arrows.

More generally the table of an abstract at an arrow is computed with its parameters transported along that arrow and its bound arguments ranging over the target domains. The preceding equivariance checks, by induction on terms, give left equivariance of this table. Agreement of two permutations on the union of the parameter pins, with the word unchanged, gives identical transported parameters: indeed their residual tables agree after every further left composition. Hence the abstract has that union as a pin. This proves closure also for higher-type bodies and arbitrary higher quantifiers. Interpretation commutes with transport by the composition law. Named entities are treated as transported parameters.

We will use the following current-extension observation. If a tuple set $U$ is invariant under the pointwise $G$-stabilizer of a countable $N$, put

$$R(f,w)=\begin{cases}g[U]&f|N=g|N\text{ for some }g\in G,\\ \varnothing&\text{otherwise}.\end{cases}$$

This is well-defined by the invariance hypothesis, left-equivariant, and pinned by $N$. Its current extension is $U$. In particular every entity has an admitted current singleton test, since fixing its pin pointwise fixes the entity. Thus Leibniz identity is literal identity. Distinct tables also differ in extension at some arrow and tuple, as required for intensional identity.

The proposition true exactly on the empty-word loops is admitted with empty pin. Every such loop has an inverse, so every current truth is possible after it. This proves Vicinity at the site, and hence Necessary Vicinity since there is only one site.

## 2. The obstruction to Transversal

Fix $b\in A$. For $a\ne b$ let $p_a$ be the proposition testing $E(f(a),f(b))$, independently of the word. These propositions are pairwise distinct, since arbitrary permutations can separate the tests. For $g\in G$ fixing $b$ we have $T_{g,1}p_a=p_{ga}$.

For any class $C$ not containing $b$, the set

$$U_C=\{p_a:a\in C\}$$

is an admitted current property extension: use the current-extension observation with $N$ consisting of $b$ and one member of $C$.

Suppose a transversal at type $t$ has pin $P$, enlarged to include $b$. Choose $C$ disjoint from $P$. Let $Y$ be its uniquely selected property with current extension $U_C$. Every member of $G$ fixing $P$ pointwise and $C$ setwise fixes the transversal and preserves this coextension class. Uniqueness therefore fixes $Y$ **as an entity**, not merely in current extension.

Take a countable pin $S$ of $Y$ containing $P$. By permutations within classes fixing $P$, move $S\setminus P$ off $S$. The preceding invariance gives a second pin $S'$ of the very same $Y$, with $S\cap S'=P$.

Choose another class $D$ disjoint from $P$ and different from $C$. Choose $f\in M$ fixing $S$ pointwise and sending $S'\setminus P$ outside $C\cup D$. This is possible by prescribing a countable partial injection and extending it to a permutation. Let $g\in G$ exchange $C,D$ and fix everything outside them. Now $f$ and $gf$ agree on $S'$, whereas

$$Y(f,1)=U_C,\qquad Y(gf,1)=g[U_C]=U_D.$$

The first equality uses the pin $S$ and the second uses left equivariance. This contradicts the pin $S'$. Consequently Transversal fails, for every choice of $W$.

Relational Choice also fails here. Admit the current serial relation on propositions whose outputs at $p_a$, for $a$ outside the class of $b$, are precisely the $p_z$ with $z\ne a$ in the class of $a$, and whose other inputs have sole output $\bot$. The observation applies with pin $\{b\}$. For a purported functional subrelation, choose a class avoiding its pin and $b$, and take an input $p_a$ from that class. A within-class permutation fixing $a$ and moving the selected index $z$ contradicts uniqueness. Functional Choice at these types would supply the functional graph by abstraction, so fails too.

Finally take $a\ne b$ in the class of $b$. Then $p_a$ is currently true but false after some invertible loop. Every currently true $q$ is possible after that loop by inversion. Thus no such $q$ witnesses $\Box_{\ne}p_a$, refuting universal entailment of ND-necessity.

## 3. Simultaneous signature witnessing

For the first model use one free generator $d$ for every instance specified by a pure formula, its finite variable tuple and a matching tuple of distinct constants of $\Sigma$. Construct the pure domains first. For each pure formula and variable tuple with true existential closure, choose one witnessing tuple at $s$. Up to renaming variables there are only countably many pure finite expressions and type tuples, so the entries chosen have a common countable pin.

For the generator of each true existential instance prescribe that transport along $(\mathrm{id},d)$ sends its constants to the corresponding chosen entries. Specifically, if $B$ is prescribed for the relational constant $c$ at $d$, set

$$c(f,wd)=B(f,w).$$

Use empty extensions on unprescribed coordinates, including the empty word. Distinctness of the constants prevents conflicts within an instance, and uniqueness of the last letter prevents conflicts between instances. These tables have the common pin and satisfy left equivariance. Individual prescriptions are automatic. In particular the transported names equal the prescribed entities in their entire residual profiles.

If $\Diamond\exists\bar x\,P$ holds for pure $P$, then $\exists\bar x\,P$ holds at $s$, since every arrow returns to that same pure site. The prescribed generator therefore witnesses $\Diamond P[\bar c/\bar x]$. This proves Possibly Witnessed Possibility. Moreover universal truth of $P$ at $s$ gives truth at every transported tuple of constants. Conversely, if universal truth fails, the generator for $\neg P$ refutes necessity at those constants. This proves Logical Necessity with the same interpretation and all the stipulated side conditions.

## 4. A full root with invariant successor coordinates

Take this permutation site with trivial $W$ in the [invariant entrance construction](dense-pivot-cuts-with-class-labels.html#an-invariant-entrance-without-return). Its common proof supplies the full root calculation. Section 2 above supplies the failure of Transversal at the successor.
