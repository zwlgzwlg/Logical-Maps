# Arithmetic disagreement with necessary well-ordering

At the positive point the two B schemas for closed sentences, ND, Gallin Extensional Comprehension, necessary Well-Ordering, necessary Relational Choice and necessary Transversal Choice all hold. Necessity of Arithmetic fails. The construction is in ordinary ZFC.

Use the arithmetic excursion of [Arithmetic can change between recurrent worlds](recurrent-worlds-with-disagreeing-arithmetic.html). The change concerns which predicates one can use on the negative side. Give that side **all** its internal subsets as current extensions. At the positive point one must still describe what an abstraction will do there, even on an argument involving an arbitrary new subset. The device below makes two high parameters interchangeable by a permutation fixing **every** argument at the specified lower types. It thereby bounds the number of different readings we must provide for, in terms of the argument types alone.

## The diagram

Write $D=V_{\omega^2}$. Start with a positive universe $A$ having standard numbers and the actual $D$. It presents a negative set universe $B$ which presents $T$. There is an elementary embedding $e:A\to T$ whose graph on $D$ is in $A$. On numbers $e=ji$, where $i,j$ are the respective numeral embeddings from $A$ into $B$ and from $B$ into $T$. A fixed arithmetic sentence $\theta$ holds in $A$ and fails in $B$.

Here is the extra requirement on the presentation in $B$. Put $D'=D^T$. For each ordinary positive integer $a$ use the cut $\alpha=\omega\cdot a$. In $B$, call two finite tuples from $D'$ matching if they give the same answers to all formulas of the membership structure $D'$ with additional parameters in $V^T_{\alpha+j(n)}$ for every $n\in\omega^B$. The formulas here are those of $B$. Require that any matching pair be interchanged in the directed sense of taking the first tuple to the second by a $B$-automorphism of $D'$ fixing $V^T_\alpha$ pointwise.

**Why this requirement is available.** Work inside the presenting universe $B$, first with a countably saturated set model $T_*$ of a prescribed finite theory including enough set theory for the indicated ranks and separation. For a matching pair $u,v$ and one more element $z$ of its $D'$ reduct seek $z'$ making $(u,z),(v,z')$ match. For a fixed formula and bound $n$, require agreement for *all* the additional parameters up to that rank, a single first-order condition. Any finitely many conditions can be met. For each, the truth table of the formula at $u,z$ on tuples at the given rank is itself an element of some $V^{T_*}_{\alpha+j(m)}$ for a larger finite $m$. Thus $u$ satisfies the formula asserting existence of one element giving those tables, with the tables used as additional parameters. So does $v$. Saturation realizes the countable collection.

There is a uniform finite background for the truth-table step. Require the existence of satisfaction for the set structure $D'$ and separation on bounded tuple domains using this satisfaction predicate. These are single assertions in the set language. In $B$, induction on formula construction shows that satisfaction in the presented reduct agrees with satisfaction computed in $T_*$ for the translated formula and tuple. The induction uses the fact that the domain quantified over in both calculations is the set of elements of the same $D'$. This permits all the formulas used in the matching test even when the prescribed theory for $T_*$ is finite.

Take a countable elementary substructure of $T_*$ and enlarge it elementarily countably often to include answers to all such requests on the preceding substructure, in both directions, for all the cuts under consideration. Use the union as $T$. Matching in this union is equivalent to matching in $T_*$ on the same tuples. For each formula and bound the agreement test quantifies over the whole bounded parameter field and hence transfers by elementarity. Countable back-and-forth now gives the requested automorphism in $B$. Every parameter in the fixed ranks is fixed because its equality test is among the comparisons. This construction uses ordinary countable saturation and countable elementary submodels in $B$, with no saturation requirement on its final countable $T$.

### Fitting this into the arithmetic excursion

Use the [choice of opposite signs](recurrent-opposite-continua.html#choosing-the-two-signs) with a recursive base $S$ enlarged to include $D$, the few further power sets needed for its satisfaction relation, finite sequence coding and the countable model constructions above. These hold in all sufficiently large regular $H_\lambda$. Let $\chi$ oppose the CH verdict of $H_\lambda$. Use the same true $\Pi^0_2$ sentence
$$
 \theta=\operatorname{Con}(S+\chi+\text{all true universal arithmetic sentences with recursive tests}).
$$
Accordingly $B$ satisfies the theory in parentheses and denies $\theta$. Require its presented $T$ to be countable in $B$, to satisfy each sentence of $\mathrm{Th}(H_\lambda)$ and to have the stated relative homogeneity. For each finite fragment, add the fixed finite background for the truth tables. Consistency of this finite list is a true universal arithmetic fact, so $B$ can carry out the construction above for the list. Compactness gives the diagram.

Let $\mu=|D|$ and choose regular $\lambda>2^\mu$ sufficiently large. Take the presenting structure with its distinguished model externally $\mu^+$-saturated of size at most $2^\mu$. This gives the required external saturation on the interpreted $T$ by translation of types. In $H_\lambda$ start with an elementary substructure of size $\mu$ containing the presentations, their codes and every element of $D$. Embed it elementarily into $T$. At the next step include the graph of this embedding on $D$ and representatives for all images so far in an elementary substructure of the same size. Extend the embedding by saturation and repeat countably often. Use the union as $A$.

From now on use the presentations **as seen by $A$**. Their restrictions to representatives in $A$ are elementary in the original presentations, since any existential witness can be found in $A$ by elementarity applied to satisfaction for a set structure. All values of the union embedding have representatives there. Thus $e$ is elementary into the restricted $T$, and $A$ has its graph on $D$, the only part needed as a set. The graph on $D$ need not itself have low rank. The numbers of $A$ are standard, so $e=ji$ on them. Countability inside $B$ was compatible with the external saturation used before taking these restrictions.

## Bounding the possible incoming rows

Use raw representatives. Individuals are the local numbers, and their tag in $T$ at negative is $j(b)$. A relation at negative is a pair $(Y,z)$ where $Y$ is any $B$-subset of the product of the raw negative argument domains, and $z$ is a raw positive representative of this same type in $T$. Its current evaluation uses $Y$ alone. A relation at positive is $(X,l)$ where $X$ is any $A$-subset of the product of the raw positive argument domains and $l$ is a label for an incoming negative row. Its current evaluation uses $X$. Include the empty tuple for propositions. The move $J$ sends positive $(X,l)=p$ to $(Y_l,e(p))$ and sends an individual $n$ to $i(n)$. Write $z$ also for the projection on tags. Thus $zJ=e$.

Here are explicit rank bounds and the choice of labels. Give individuals depth zero, and a relation depth one above the maximum argument depth, taking zero for the empty maximum. At depth $m\ge1$ put
$$
       \alpha=\omega\cdot(2m+1),\qquad
       L_m=V_{\alpha+\omega+10}.
$$
Use the whole of $L_m$ as the label shape. The positive raw domain at depth $m$ is obtained by a product and power set over the lower raw domains together with these labels. It belongs to $V_{\omega\cdot(2m+3)}$, by the finite margin above $\alpha+\omega$. In particular all raw **argument** domains at this step belong to $V_\alpha$. The positive raw shapes are defined without any label decoding. Every fixed finite product, subset, relation or operation graph on them belongs to $D$.

An automorphism of $D'$ in $B$ acts on the raw negative domains. Act on tags by the automorphism and on current extensions by direct image under the induced action on the argument product, keeping individual numbers of $B$ fixed. This respects individual tags by induction in $B$ on the definition of $j$. The positive raw shapes in $T$ are parameter-free definable in $D'$. In particular an automorphism fixing $V_\alpha^T$ pointwise fixes every raw negative argument of this relation type. Even an arbitrary new subset in an argument is fixed, since its entire underlying product is fixed pointwise.

Consider all ordinary formulas defining a row on these negative arguments in $B$, with the presented structure $D'$ available, and a finite tuple of additional $D'$ parameters. Retain those templates whose rows transform equivariantly as that tuple varies under the automorphisms of $D'$ in $B$. This is a set test in $A$ using satisfaction in $B$. One can always impose an equivariant domain condition with empty default. Take as incoming rows the values of these templates at tuples $e(u)$ for $u$ a finite tuple from $D^A$. The diagram and its low graph suffice to form this collection in $A$.

For a fixed template, code $u$ by the set of pairs consisting of a formula code and a finite tuple of parameters from $V_{\alpha+\omega}$ for which the formula holds at $u$ in $D^A$. This is a subset of a set of rank at most $\alpha+\omega$ up to a fixed finite margin, since finite tuples of elements of this limit rank remain below it. Use satisfaction in the **set** $D^A$, also for unboundedly many different formulas and parameters. If two codes agree, elementarity gives agreement over the whole $V_{\alpha+\omega}^T$ for the internally computed satisfaction relation of $D'$ in $T$. This implies matching as computed in $B$. Indeed $j(n)$ for every $B$-number $n$ lies below $\omega^T$, and satisfaction on $B$-formula codes in the presented reduct agrees with the internal satisfaction on their $j$-translations by syntax induction in $B$. Finite tuples are translated entry by entry, using the corresponding finite sequence operations in $T$.

Relative homogeneity therefore carries one parameter tuple to the other fixing all arguments. Equivariance makes the resulting rows literally the same. Tagging the code with the formula template and arity still fits $L_m$. Choose in $A$ a surjection from $L_m$ onto the collection of incoming rows, using the empty row as default. This is the decoding $l\mapsto Y_l$. Its graph need not be low or belong to $B$. **Only the individual decoded rows** will be used as parameters at negative. Whenever one such row is needed, it has its equivariant template and finite tuple of parameters as above.

## Whole identity and the calculus

As in the recurrent construction, compare current rows at either sign on all related valid lower tuples. Comparing a row with itself imposes congruence. Write $C_+,C_-$ for these comparisons. Form the positive and then the negative comparisons by
$$
  E_+(p,q)=C_+(p,q)\land C_-(Jp,Jq),\qquad
  E_-(y,y')=C_-(y,y')\land e(E_+)(zy,zy').
$$
Individuals use ordinary equality. This is recursion on types. Take self-related representatives modulo the resulting partial equivalence relations. Both moves respect comparison by $zJ=e$ and elementarity. Positive comparison and validity are low sets, since the formulas above use the diagram only to define subsets of the positive raw domains. Negative comparison is equivariantly definable in $B$ with parameters from $e[D]$. Indeed the row comparison uses only the induced action on the argument domains, their comparisons and quantification over their full fields. For the last conjunct take $e(E_+)$ as an additional variable parameter, testing membership of the two tags. The same convention of treating fixed graphs as variable parameters will be used throughout.

Here is the term construction in detail. Represent an operation on parameters by a positive low raw function $f$ and a negative raw function $g$ given by an equivariant definition with parameters from $e[D]$. Require congruence and the two equations
$$
     Jf(p)\sim g(Jp),\qquad z g(y)\sim e(f)(zy)
$$
on valid inputs. An operation of this kind is determined up to comparison by its two current readings. Indeed equality of the readings at positive and at negative, applied in particular at $Jp$, gives $E_+$ on its two positive outputs. Transferring this assertion gives the tag comparison at negative, hence $E_-$ there. Projections are operations and operations compose.

Prescribe a relation-valued operation's current reading on the parameters and remaining argument tuple by an $A$-set definition at positive and an equivariant $B$-formula with $e[D]$ parameters at negative. Suppose these respect comparison on valid tuples. At each valid positive parameter tuple $p$, the negative prescription on $Jp$ has a label. To see this, substitute the individual incoming templates for the parameter rows, take the tags $e(p)$ as further parameters, and use ordinary fixed numerals for the transported individuals. These numerals are standard at this construction stage. The substituted template is still equivariant, including when quantifiers range over arbitrary new subsets. A permutation transports the *whole* quantified domain bijectively. Choose labels simultaneously in $A$ on the positive parameter tuples. Give $f(p)$ the prescribed positive extension and this label. Use defaults off the valid tuples. This map has a low graph regardless of the ranks of the auxiliary sets used to choose it.

At negative take the prescribed current row and tag $e(f)(zy)$. This gives $g$ by an equivariant definition with the additional graph parameter $e(f)$. If variables in place of the graph parameters fail shape or functionality requirements use invariant tests and empty defaults, or express the template relationally with existential witnesses for applications of the graphs. The resulting definitions at the intended parameters are unchanged. Positive outputs are valid and congruent by the two prescribed row tests. This transfers to the tags at negative, proving validity and congruence there too. The two equations hold by construction.

Apply this to a section by using the current evaluation on the supplied argument and the remaining tuple. For abstraction prescribe the current reading of the body, adjoining the bound argument to the parameter tuple. Use the ordinary local clauses for connectives, quantifiers and identity, with quantification restricted to self-related codes and identity given by the comparisons. The negative clauses are equivariant with graph parameters by the preceding induction. For individuals take variables and a fixed individual zero for any required constant. Relation constants of the fixed signature can be constant truth. Current singleton tests at both signs are available, so Leibniz identity has precisely the indicated local comparisons. Composition and uniqueness give substitution, beta and eta, including for nested abstractions. The two local Henkin interpretations thus validate H. Matrices equivalent in H agree under every assignment at both signs, so uniqueness gives identity of their abstractions. This is Logical Equivalence, yielding C.

For a proposition-valued formula $P$, identity with truth and the two equations give the exact tests
$$
  (\Box P)_+(p)\iff P_+(p)\land P_-(Jp),\qquad
  (\Box P)_-(y)\iff P_-(y)\land e((\Box P)_+)(zy).
$$
The transferred formula here denotes membership in the transferred positive truth set on parameters. In particular a closed sentence true at both signs holds necessarily at both, and a closed sentence true at either sign is possible at both. This verifies both closed B schemas. No fold of the presentation is needed.

## Local orders and persistent extensions

At each sign use choice in its own set universe to well-order the quotient of any fixed type. Pull the comparison back to the raw representatives. This current row is admitted, taking the empty incoming row at positive or a fixed valid empty positive tag at negative. Every admitted property at this point cuts out an internal subset of the quotient, so a nonempty one has a least member. Similarly the graph choosing the first member of each inhabited fibre, and the subset selecting the first member of each equivalence class, are available current extensions. Accordingly Well-Ordering, Relational Choice and Transversal Choice hold at both signs, hence necessarily. These are separate local choices. Below we show that a common order can in fact be impossible.

At positive, equality at $J$ would imply equality of the transferred positive tags, hence equality at the origin. The positive box test gives ND. For Gallin Extensional Comprehension retain the positive extension $X$ and give the relation incoming reading $e(X)(z\bar y)$ on each tuple $\bar y$. This template is equivariant with $e(X)$ a graph parameter. Its values at $J$ on old arguments agree with the original current extension. On arbitrary negative arguments its values agree with the positive reading on the tags. To check persistence explicitly, the positive box test gives both signed persistence implications on all positive arguments. At negative the same implications follow on every argument by transferring the positive boxed truth test to the tags and using the defining incoming reading. Thus the universal pointwise implications hold at both readings of this relation, which proves both persistences at positive.

Finally the individual numbers at each point have the ordinary local Peano presentation. Its graphs have available current extensions. Every admitted property of the individuals is an internal subset in the relevant universe, so the full local induction test holds even with higher parameters. The [local Frege comparison](recurrent-worlds-with-disagreeing-arithmetic.html#comparing-the-peano-presentation-with-frege-arithmetic) gives $I_e$ at both signs, with opposite verdicts on $\theta$. Neither verdict is necessary at either point. The [real presentations](recurrent-opposite-continua.html#current-real-structures) are available directly, since every internal subset of either local quotient occurs. Thus CH changes as well.

## Why the local well-orders cannot be chosen together

Let $q$ be the arithmetic sentence true at positive and false at negative. Say a relation $x$ is supported on $q$ if $x=qx$, where the product masks pointwise. At negative any such relation has empty current extension, so its class is determined by its return tag. There are only countably many such classes in $B$. In the [stack version](recurrent-arithmetic-with-a-negative-stack.html#a-stack-at-the-negative-point) the entered $q$ is false on every stack row, so the whole array is empty modulo comparison and the same conclusion holds.

### Intensional Choice

The same argument works in C without any set-theoretic presentation. **Under Necessary Distinctness and Intensional Choice, for every true $q$ the $q$-supported predicates on $It$ cannot be enumerated by $I$ at any possible point.** Here $I$ is any type, and an enumeration need only be a partial function whose range covers the indicated field.

Put $U=(It)t$. For a graph $G$ on $I$ and $U$, let
$$
 A(G)\ \longleftrightarrow\
 \forall x^U\,(x=qx\to\exists n\,G(n,x))\ \land\
 \forall nxy\,((G(n,x)\land G(n,y))\to x=y).
$$
Suppose $\Diamond\exists G\,A(G)$. The property $(\exists H\,A(H))\to A(G)$ is necessarily instantiated. Intensional Choice therefore gives a property $S$ necessarily selecting a unique graph, which is an enumeration wherever one exists. Form
$$
 f(u)=\lambda n.\exists G\,(S(G)\land G(n,qu)).
$$
If $u,v$ differ in current extension, $qu,qv$ are distinct now, hence necessarily distinct. Wherever there is an enumeration, these two supported elements have disjoint nonempty sets of indices under the one selected graph. Hence $f(u)$ and $f(v)$ differ. Now take
$$
 D(a)\ \longleftrightarrow\ \neg\exists u\,(f(u)=a\land u(a)),\qquad a:et.
$$
At $a=f(D)$ the existential is equivalent to $D(a)$, a contradiction.

In our construction take $I=e$. The negative universe can enumerate the supported field by its numbers and use any internal graph. By the positive box test the enumeration is possible. Since positive has Necessary Distinctness, it fails Intensional Choice. Modal Well-Ordering also fails, since a single order necessarily well-ordering the graph type would let us select its least witness.

### Plenitude

Here the same bound on tags obstructs representing an ordinary function. Let $U$ now be the type of predicates of binary relations of individuals. Plenitude at positive would give an operation $F$ such that
$$
 F(q[=Y])=Y\qquad\text{for every positive }Y:U.
$$
Indeed these masked singletons distinguish their arguments at the current point. Complete the partial graph with the empty predicate elsewhere. The displayed identities are literal and pass through the entrance.

At negative consider well-orders on subsets of the individuals, with the field on the diagonal. For each order type ask whether some $q$-supported $x$ has $F(x)$ currently true of exactly the orders of that type. In $B$ there are uncountably many countable order types and only countably many such $x$. Take as $Y$ the **positive abstraction** on order codes saying that the given order has the least missed type, using just $F$ and $q$ as parameters. This test compares orders by isomorphism and proper initial segment, so it needs no names for ordinals. It is evaluated afresh on all negative arguments, with all local subsets available. Its negative extension is exactly the class of that first missed type. But $q[=Y]$ is itself supported on $q$, and its image under $F$ is $Y$ by the transferred identity. This contradicts the definition of the class.

GPT-6.3 Astra (OpenAI) in New R-to-T and API Caller, prompted by Daniel Kodsi, 26 December 2026.
