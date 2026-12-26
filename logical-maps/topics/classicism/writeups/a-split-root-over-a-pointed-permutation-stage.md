# Functional choice with strong actuality and inextensible comprehension does not ensure necessary transversals

## A split root over a pointed permutation stage

There is a model of Functional Choice, Necessary Strong Actuality and Necessary Inextensible Comprehension in which Necessary Transversal Choice fails. The same model therefore separates both combinations of Functional Choice with these necessary principles from Necessary Transversal Choice.

The construction uses the split-root convention of *A split root over bounded partial-injection and permutation stages, two returns from one stage* (`functional-choice-with-two-site-returns`), with just one stage and one return. The important change at the permutation stage is to distinguish its group of ordinary loops from its group of left symmetries.

### Objects and arrows

Write $G=\operatorname{Sym}(\mathbb N)$ and $K=\{g\in G:g(0)=0\}$. There are two objects $r,s$, an entrance $h:r\to s$ and a return $j:s\to r$. Composition is written right to left. The endomorphisms of $r$ consist of its identity alone; those of $s$ are the ordinary loops $g\in G$ and the reset $d=hj$, distinct from all ordinary loops. Impose

$$jh=1_r,\qquad gh=h,\qquad jg=j.$$

Thus $d$ is absorbing among the endomorphisms of $s$. These rules define an associative category. Evaluate at $r$.

### Domains and transport

Use the action semantics of Classicism, Appendix D. Individuals form a singleton at both objects, with the unique transports. Define the remaining domains by type induction, presenting a relational type as $\bar\sigma t$. Write $T_v$ for the product of its argument domains at $v$, including the singleton empty product for propositions. Arrows act componentwise on tuples.

A root entity of this type is a pair $(A,B)$ with

* $A\subseteq T_r$ arbitrary;
* $B\subseteq T_s$ invariant under $K$.

A stage entity is a pair $(P,a)$, where $a$ is a whole root entity of this type and $P:G\to\mathcal P(T_s)$ satisfies

$$P(kg)=kP(g)\quad(k\in K),$$

and has finite right support: for some finite $D\subseteq\mathbb N$,

$$P(gu)=P(g)\quad(g\in G,\ u\in G_{(D)}),$$

where $G_{(D)}$ fixes $D$ pointwise. These are restrictions on admitted entities, not on the external subsets under consideration in the metatheory.

The current extensions are $A$ and $P(1)$, respectively. Define

$$g(P,a)=(P_g,a),\qquad P_g(l)=P(lg),$$
$$j(P,a)=a,\qquad h(A,B)=(\operatorname{const}_B,(A,B)).$$

The reset acts by $hj$. The constant profile is admitted by invariance of $B$. Right translation preserves left equivariance and carries a support $D$ to $gD$. The displayed transports satisfy every composition rule, including the rules for the reset. In particular, every entrance is injective and every entity in its image is fixed by all ordinary loops.

Interpret each relational constant as top and any individual constant as the unique individual. These interpretations commute with transport.

### Verification of the action model

At the root the extensions along $1_r,h$ are precisely $A,B$. At the stage the extensions along the ordinary arrows are the profile values; those along $j,d$ are the two extensions of the return coordinate. Consequently equality of extensions along **all** outgoing arrows is literal equality of the specified entities. Equality of current extensions alone is not used as identity.

Application is slicing. For a root argument $x$, slice $A$ at $x$ and $B$ at $hx$. For a stage argument $x$, slice $P(g)$ at $gx$ and apply the return coordinate to $jx$. These prescriptions commute with every arrow. The root slice is invariant since $hx$ is fixed. The ordinary profile of the stage slice is left equivariant and is supported by the union of supports of the function and argument. Every stage entity has finite support under ordinary transport, by its defining profile condition (and trivially for individuals).

Here are the closure checks for abstraction, including higher quantification. At the stage each $k\in K$ preserves satisfaction under simultaneous transport of the parameters. Indeed, current application is equivariant by $P(k)=kP(1)$, identity is preserved by the bijection $k$, and quantification ranges over domains on which $k$ is a bijection. For modal evaluation, precomposing the outgoing arrows with $k$ permutes the ordinary arrows and fixes $j,d$. This proves invariance by induction on formulas, with the usual simultaneous induction for terms. The logical Boolean operations and quantifiers thus have their ordinary action interpretations; in particular a quantified variable ranges over the specified domain, not a full external powerset.

More explicitly, flatten an abstraction to a formula with a tuple of arguments, adding fresh arguments for any remaining relational output. At $r$ take its actual extension and its extension at $s$ with the parameters transported by $h$. The latter is $K$-invariant by the preceding observation. At $s$ with parameters $\bar b$, take at $g$ the extension of the formula with parameters $g\bar b$, and for its return coordinate take the root abstraction with parameters $j\bar b$. The profile is left equivariant by invariance of satisfaction and has right support the union of the finitely many parameter supports. The return coordinate supplies exactly the required extensions along $j$ and $d$. These prescriptions commute with transport: for ordinary loops this is right translation, for the return it is projection, and for the entrance it follows from $gh=h$ and $jh=1_r$. They verify abstraction and its application law at every arrow. Together with the separation by outgoing extensions this gives the required action model of C.

### Functional Choice at the root

Fix a serial root relation and choose in ZFC a witnessing entity $f(x)$ for each root input $x$. Suppose the output type is $\bar\tau t$, as required by Functional Choice. Write $f(x)=(A_x,B_x)$. Define the root operation whose actual extension has slice $A_x$ at $x$ and whose stage extension has slice $B_x$ at $hx$, with empty slices elsewhere.

The latter prescription is unambiguous by injectivity of $h$, and invariant under $K$ because the $hx$ are fixed and the $B_x$ invariant. Application at the root gives literally $f(x)$, including its second coordinate. This proves the entire schema, not merely selection of coextensive outputs.

### Necessary Strong Actuality

At $r$ take the proposition true at $1_r$ and false at $h$. Its transport along $h$ is true precisely at the single arrow $j$ out of $s$. Both truth sets decide every admitted proposition by inclusion or disjointness.

At $s$ take the proposition with ordinary truth set $K$ and bottom return coordinate. It is true at the identity. Its transport along $g$ has ordinary truth set $Kg^{-1}$ and bottom return coordinate. Every stage proposition has ordinary truth set a union of left $K$-orbits, so each such transported proposition entails any given proposition or its negation. The transports along $j,d$ are bottom and hence also decide every proposition. These are true strong atoms at both objects, establishing the necessary assertion.

### Necessary Inextensible Comprehension

A sufficient condition for an entity $Y$ at $v$ to be inextensible is that, for every $a:v\to w$ and $b:w\to u$,

$$\operatorname{ext}(baY)\subseteq b[\operatorname{ext}(aY)].$$

Indeed, any $X$ at $w$ necessarily holding of the current instances of $aY$ then holds of every instance of $baY$ at every such $b$. This is exactly the entailment required inside the outer box.

For a root extension $A$ take $Y=(A,h[A])$. Its stage extension is fixed pointwise by ordinary loops, and the return carries it back onto $A$. Thus the condition holds with equality throughout.

For a stage extension $E=P(1)$ take the entity with bottom return coordinate and ordinary profile

$$Q(g)=g[E].$$

If $D$ supports $P$, then $E$ is invariant under $G_{(D\cup\{0\})}$, by left equivariance and right support of $P$. This finite set therefore supports $Q$, which is left equivariant by construction. Along ordinary loops its extension is transported exactly; after a return or reset the extension is empty and remains empty. The sufficient condition follows for every composable pair. The argument includes empty tuples, so proves the necessary schema also for propositions.

### Failure of transversal choice at the stage

For each $n\in\mathbb N$ let $p_n$ be the stage proposition with bottom return coordinate and ordinary truth set

$$\{g:g^{-1}(0)=n\}.$$

This is one left $K$-orbit, with right support $\{n\}$. The propositions are distinct and $gp_n=p_{g(n)}$. For distinct $a,b$ let $p_{ab}$ have the union of the two corresponding truth sets and bottom return coordinate. Define $z_{ab}$ of type $tt$ by the profile $g\mapsto g[\{p_a,p_{ab}\}]$ and bottom return coordinate. These profiles are admitted, the ordered pairs are encoded injectively, and $gz_{ab}=z_{g(a)g(b)}$.

On the stage domain of type $tt$ form the equivalence relation with two-element cells $\{z_{ab},z_{ba}\}$ for distinct positive $a,b$, and singleton cells elsewhere. Its extension is $K$-invariant, so the constant ordinary profile with this extension and bottom return coordinate is an admitted relation. Were a stage property a transversal, let $D$ support its profile. Its current extension is invariant under $K\cap G_{(D)}$. Choose distinct positive $a,b$ outside $D$. Their transposition belongs to this subgroup and exchanges the two members of the indicated cell. The property therefore contains both or neither, a contradiction. Necessary Transversal Choice fails at $r$.

For completeness, the stage also lacks Relational Choice. Use the propositions $p_{ab}$ for distinct positive $a,b$ as inputs requiring output $p_a$ or $p_b$, and allow only bottom on other inputs. The resulting serial extension is $K$-invariant and admitted by a constant profile. The same transposition fixes its input and exchanges the allowed outputs, ruling out any finitely supported functional subrelation.

Finally, take a root property of propositions with actual extension consisting of bottom and stage extension $\{p_n:n>0\}$. It is necessarily instantiated. Any necessarily uniquely instantiated subproperty entailing it would at the entrance select a $K$-invariant singleton from this stage extension, which is impossible. This refutes Intensional Choice and its necessary form. Making this property the output requirement independently of a dummy individual input gives a necessarily serial root relation with no necessarily functional subrelation entailing it, refuting Modalized Relational Choice as well.
