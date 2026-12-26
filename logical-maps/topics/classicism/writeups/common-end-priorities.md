# Profile priorities with a common finite end

At the designated point, Modalized Relational Choice, Finite Weak Inextensibility, .2 and McKinsey all hold necessarily. Arithmetic Necessitism and Necessity of Second-Order Analysis hold as well. Transversal Choice and Transversal fail there.

We first construct the priority tables without a terminal, then add one terminal tag to each table. The last step fixes the analytical sentences by restricting the auxiliary models before taking a compactness limit. The method uses Fitelson's [two stacks](realizability-two-stack-bottoms.html) and [ordinal priorities](ordinal-priority.html). The columns of a row request protection for finitely many possible *profiles* of argument tuples. A profile is a sequence of raw truth tests, independent of argument type. It protects one actual tuple throughout changes of the auxiliary model, even if that tuple can become equal to different members of a chosen list in different continuations.

## Auxiliary language and bookkeeping

Use the machine and auxiliary models of Fitelson’s two-stack construction, §§1–6. Unless otherwise indicated, section numbers below refer to that construction. All formulas below use ordinary first-order definability, with parameters, in that language. Products and function sorts are as in §2. Write $D(S)$ for a ground sort as interpreted in such a model. Raw truth tests are elements of $D(P)$ with $P=\mathcal P(\Pi)$, read by $\mathbf T$. A formula on a tuple of raw sorts is nameable by a ground function of its parameters into the corresponding space of test tables, by §2. This includes all its instances at once. Quantification over definable subsets and relations is therefore available. Each formula uses only finitely many parameters.

At every auxiliary model take a parameter $a$ which is an atom of the four-element auxiliary Boolean algebra, with other atom its complement. Use
$$
 [*]A=\Box_0((a\ne0\land a\ne1)\to A)
$$
where $\Box_0$ is §6 necessity. The same parameter $a$ stays in all occurrences. At these guarded points this is reflexive, transitive and normal. A fact valid at all guarded points for all parameters can be placed under $[*]$ by §2 completeness and §6 necessitation. The same rule holds with extra hypotheses which persist under $[*]$. In particular equations of raw objects persist by substitution. Ground comparisons at a specified atom in §3 are equations or disjunctions of equations in the four-element algebra, with values among $0,1,a,\bar a$. Their truth and falsity persist. We use no claim that arbitrary current predicates persist.

Let $I=D(\omega_2)$, linearly ordered by the lexicographic comparison at $a$ then $\bar a$ of the ground ordinal order. The comparisons persist in both directions. There is no assumption that this is a well-order. Any definably chosen sequence of priorities indexed by a subset of $D(\omega)$ has a strict upper bound at both atoms. Apply Listing (§5) to its graph. For ground parameters take the supremum of the successors of all candidate values as the numerical input and the listing index range over $\omega$ and $W=\omega_1+1$. This ground function is $\omega_2$-valued. Its upper bound transfers at both coordinates by §3. Add any prescribed finite collection of bounds in the same way.

Use the Peano system $J$ of [the two-stack Frege argument, §1](two-stack-frege-numbers.html), a definable field of $D(\omega)$ with induction for every definable test. Its current definition is used separately at each auxiliary point. Each coordinate copy of $D(\omega)$, normalized to zero at the other coordinate, is also a Peano system. The least-member property follows by §4 on $D(W)$, embedding the normalized copy with its ordinary comparison. Zero, successor and predecessor laws transfer by ground functions at that coordinate. Thus least counterexample gives induction for arbitrary definable predicates. Initial segments there are internally finite, also when counted using $J$, by induction adding one element. Equivalently the least relation closed under paired successor and containing paired zeros gives the isomorphism by induction.

Put $T=P^\omega$ in the ground. A profile is an element of $D(T)$. A column $L$ is a raw finite list of profiles in the sense of $D(\omega\times T^\omega)$, using the length and ignoring the padding. Say it contains $z$ if $[z\text{ occurs in }L]=1$ by the ground characteristic function. Each column contains an internally finite set of profiles. Indeed at each atom the coordinate of $z$ occurs at some earlier position, by projecting a ground witnessing index. Each coordinate therefore ranges over a finite set by the preceding paragraph, and two coordinates determine $z$. Only a finite upper bound is needed. Write $L\succeq B$ if $[\text{all entries of }B\text{ occur in }L]=1$. Ground concatenation gives common upper bounds, and these comparisons and containment persist. A singleton list can request any specified profile. A property of columns holds *eventually* when some such $B$ suffices for all $L\succeq B$.

## Quotient and shifts

Individuals have sort $D(\mathcal C)$ of §10 with literal equality and are fixed by shifts. At type $\sigma_1\ldots\sigma_r t$ use raw ground tables on the corresponding raw argument sorts with values in $P$, one current table and one at each priority and column. This includes zero arguments. All these sorts are defined by the corresponding ground products and full functions. Read entries by $\mathbf T$. On lower sorts write $x\sim y$ for componentwise equivalence of valid tuples. Write $C(F_u,G_v)$ for
$$
 \forall x,y\ (x\sim y\to (F_u[x]\leftrightarrow G_v[y])),
$$
where $u,v$ are row addresses or the current address $*$ and brackets mean truth of the raw entries.

Require validity $V(F)$ as follows.

* Under $[*]$, every row including the current one respects equivalent tuples, with no exceptional columns.
* For some cutoff $b\in I$, under $[*]$ at every $j>b$ and every $L$, $C(F_{j,L},F_*)$ holds.

Both requirements persist, the bound in the second serving again. On valid tables put
$$
 F\sim G\quad\Longleftrightarrow\quad
 [*]\big(C(F_*,G_*)\land
 \forall j\ \exists B\ \forall L\succeq B\ [*]C(F_{j,L},G_{j,L})\big).
 \tag{1}
$$
Require both validities as part of the relation even on raw inputs. By persistence and reflexivity this whole partial equivalence, including validity, has the form of **one** $\Box_0 A$ on guarded points. Indeed put the validities inside the outer $[*]$. Symmetry and transitivity use the lower equivalences, and for transitivity take a common column bound at each row. All quantifications are auxiliary formulas. The domain consists of the valid tables modulo (1). A constant universal table is always available.

For $u=(j,L)$ let $T_uF$ read row $u$ currently and at every priority $\ge j$, keeping earlier rows unchanged. $T_*$ is identity. Implement the auxiliary conditional by a ground test function. The two coordinates need not select the same minimum. It preserves validity with the same cutoff. Shifting by an address above a cutoff gives an equivalent table, in fact agreement throughout every row under $[*]$. Writing $uv$ for the first address of least priority (identity $*$), we have $T_vT_uF$ agreeing with $T_{uv}F$ at all rows under $[*]$, by persistence of the comparisons. These laws do not assert literal equality of raw codes. Every use of the laws inside a current operation is on quotient classes.

If $F\sim G$, then under $[*]$, for every $j$, eventually in $L$ we have $T_{j,L}F\sim T_{j,L}G$. Indeed the inner $[*]$ in (1) gives the current and all later row comparisons at such a column. At earlier rows (1) itself still holds, even inside the outer box used in comparing the shifts. Use common bounds for finite tuples. Individual columns need not act on the quotient.

## Terms, C, and choice

All term operations are definable on raw inputs. For application use the current slice and the row slice at the corresponding shifted argument. For abstraction use at row $u$ the current extension of the body on parameters shifted by $T_u$, with the bound arguments ranging over all local valid inputs, and the remaining arguments of its output supplied locally as well. At $*$ do the same unshifted. The tables are supplied by §2. Logical constants have constant profiles for the ordinary current predicates of truth operations, identity of classes and universal quantification over valid objects. Signature constants may be a fixed individual and top relations.

Here are the checks in the term induction. Every row respects its bound inputs by validity or the body induction. The maximum of finitely many parameter cutoffs suffices, since above it all shifted parameters equal the originals as classes. Equivalent inputs give equivalent outputs. For application compare the whole operator rows using (1) and the preceding shift assertion for the argument, intersecting the eventual column tests. For abstraction compare the shifted parameter tuples as classes, so that the **whole** extensions over all bound arguments agree. For both arguments the class comparisons at the chosen column persist under the inner $[*]$. Evaluation commutes with shifts on raw assignments up to equivalence, by the law for $T_vT_u$, rowwise for application and by the body induction for abstraction. This also proves substitution under a binder and the two conversions, checking the extensions at each row. In particular logical equality is equality of classes even at higher types. A current singleton is available for every actual argument. Current truth and quantifiers have the Henkin clauses. If two formulas agree under every assignment in every such guarded model, in particular if H proves their equivalence, their abstract rows agree at every shifted assignment with all bound arguments. This holds throughout the guarded class so the box rule proves their equality in (1). This gives C with the theoremhood restriction.

A formula has native necessity when its scalar equals top, namely (1) against top. Every closed pure law true throughout the class holds necessarily, since shifting changes no free parameter and the guarded box rule applies.

Each partial equivalence (1) is a single auxiliary box as observed above, with $a$ a parameter. Thus §8 supplies the least raw representative of every class. The ground ranking there is still countable, since witnesses are standard programs witnessing the **whole** box. There is no need to rank the column bounds. By §§2,4,5 every invariant definable current graph has a name by saturation on equivalent inputs, repeated at every row. For each output type take one such constant profile for the graph selecting a member of an inhabited predicate, by applying Listing at its least raw representative, picking the least successful index and saturating. Use a fixed valid default where empty. The selector law holds at every guarded point and the constant profile is fixed as a class under every shift. Hence the law holds necessarily. Apply the selector to each row of a necessarily serial binary relation and intersect with the relation. This proves Modalized Relational Choice at all types, and its necessity, as in the [word construction](two-stack-words.html). It includes relations referring to the selectors.

The equivalence of §10 on $D(\mathcal C)$ has a constant profile by the same naming argument. A transversal would give an auxiliary definable transversal with parameters, contrary to §10. The failure holds throughout and therefore necessarily. No choice of a spelling of an arbitrary extension is used.

## Omission of an arbitrary infinite extension

Suppose $F$ of any nonempty arity has infinite current extension, in the sense that the native finiteness test fails. There is an auxiliary definable sequence $(x_n)_{n\in J}$ of valid raw tuples in that extension, pairwise inequivalent. The following implements that recursion without assuming any coding of an arbitrary finite sequence by ground lists. By §5 on canonical representatives take a graph of an operation on *literal predicates* $U$ choosing a point of $F$ outside the current extension of $U$ when one exists. Use the state $(n,U)$ of a $J$-index and one actual predicate on tuples. Start with the empty predicate. The next state uses the successor and the literal Boolean union of the predicate with the haecceity of the chosen tuple. This union is the term operation and is functional on actual objects, regardless of the fact that it may depend on the spelling. Stop if $F$ is exhausted, selecting only from the extension of $F$ outside $U$ while possible. The least graph closed under this rule exists by §2, quantifying over definable invariant graphs on the quotients. It consists of the seed and the successors of its members (that latter field is itself closed), so induction on $J$ gives a unique state at each step, using a stationary default on exhaustion. To see why exhaustion would make $F$ finite in C, observe that at zero and each successor the accumulated extension is counted by the initial Frege cardinal or its successor by addition of a fresh tuple. More explicitly the auxiliary induction property is that some member of the native inductive field of finite cardinals counts **every spelling** of the current accumulated extension. This field contains zero and is successor closed by definition. The successor counts every spelling at the next stage because deleting the added tuple from any of those spellings gives the preceding extension. Thus exhaustion is impossible. Induction also shows that all earlier chosen points are in $U$. Choose the raw representative of each selected point by §8. This construction is definable with parameters, and supplies the sequence as a current graph. Functionality at later evaluations is unnecessary.

Fix $k<j$ in $I$ above cutoffs of $F$ and all these representatives, using the earlier bound from Listing for the definably selected cutoffs (§5). Let $B(n,x)$ describe the chosen graph on raw tuples. In formulas below always allow the **local re-evaluation** of $B$ and $J$, with the same auxiliary parameters. Let $H$ assert that on the current $J$ the graph gives exactly one valid raw tuple $x_n$ per index, distinct modulo equivalence, with every component having cutoff $k$. These conditions hold here (enlarging a cutoff is allowed). No persistence of $H$ is required.

For every fixed raw argument tuple $y$ take one profile $z_y\in D(P^\omega)$ whose $n$-test reads
$$
 H\land n\in J\land V(y)\land
 \exists L'\ (T_{j,L'}y\sim x_n).
 \tag{2}
$$
This is the ground test function of the formula with $y$ and the other parameters supplied before varying the column. It reads (2) throughout $[*]$, by §2 and necessitation with free variables. At any guarded point, this profile has at most one positive index. In fact if two such hits occur, follow both equalities by the shift at $k$ with a column sufficiently large for both. It fixes both target tuples by the cutoff requirement. Both shifted inputs are the same class by the priority law $j>k$, so the two indices are equal.

Define a new tester $X$ full currently and everywhere except at priority $j$. At $(j,L)$, if $H$ fails it is full. Otherwise consider the profiles contained in $L$ whose current tests pick out exactly one index in $J$. Collect these single indices. There are only internally finitely many of them, so there is a least $n$ in $J$ outside this set. Omit exactly the class of $x_n$ in this column. All of this is definable, so §2 gives a valid raw table with cutoff $j$, using the local equivalence to omit the class. The column rule respects related inputs throughout the guard.

For each fixed valid tuple $y$ the scalar $X(y)$ is top. Indeed the singleton request for $z_y$ suffices in (1). In any guarded continuation and for any extending column, a hit of $T_{j,L}y$ at the omitted $x_n$ would make (2) true at $n$. It would therefore be the uniquely positive index of that listed profile, which cannot have been omitted. The same reasoning holds under the inner $[*]$, since column containment, priority comparisons and the test-function identity persist. All other rows are full. In particular every current member of $F$ necessarily passes $X$.

Yet $F$ does not entail $X$. At the original point $H$ holds. Every column of row $j$ omits a current member of $F$, and $T_{j,L}F$ has the same current extension as $F$ since $j$ is above its cutoff. Thus even the unboxed row comparison fails in every column there. This violates (1) for the proposition of universal inclusion. Hence no such infinite $F$ is weakly inextensible. The empty tuple case is already finite by the zero and singleton counts. The result holds throughout the guarded class, so it holds necessarily.

The singleton request protects the argument under the inner guarded box. Controlling the number of hits at the original auxiliary point alone would leave open the possibility of new hits later.

## A finite tag

Take the full extensional hierarchy E on one individual as an additional evaluation. Each raw relation has a further coordinate, a tag from E of the same type. Include this factor in the ground raw sort, retaining on the auxiliary side only tags equal to one of the finitely many named tags. This finite disjunction of equations persists. The entire auxiliary interpretation of a ground finite set can be larger. At e keep the original sort with unique implicit tag.

Build tables on these tagged lower sorts, include equality of tags in the partial equivalence and keep tags fixed by shifts. Any table satisfying the remaining requirements can carry any tag. The whole partial equivalence is still a single auxiliary box on guarded points, so §8 continues to give canonical representatives.

Use the priority term operations with additional tag given by evaluation on the tags in E. Application uses terminal application for the tag and shifted slices for the other entries. Abstraction uses finite case distinctions in E and the shifted-parameter rule in the remaining rows. Give logical constants their ordinary E tags. The term induction for validity, substitution and congruence goes through since shifts keep tags. Equality tests the whole partial equivalence locally and just equality of tags at E. For Logical Equivalence check the theorem throughout the guarded class and also in E. This gives table agreement and equality of tags. Necessity requires comparison (1) with top and truth of the tag. Closed laws true throughout and at E hold necessarily.

## Choice and the omission test

The constant-profile membership selector uses the full tagged equivalence on the auxiliary side. Give it a tag choosing a member of every inhabited E-input, with a default. Its law holds necessarily since shifts fix this selector as a class and it works throughout and at E. Intersect its choice on each section with the given necessarily serial relation. This yields Modalized Relational Choice and its necessity. At e the old bad equivalence is still available with arbitrary tag. Any local transversal would define a forbidden auxiliary transversal. Local Relational Choice would combine with Transversal to give Transversal Choice, so Transversal fails too. The terminal itself has Transversal Choice.

Run the omission proof on tagged tuples with the new equivalence in the sequence and its profiles. Section 2 codes tests on these sorts exactly as before. The column format does not depend on the argument sorts. Give the tester terminal tag top. Every old tuple still necessarily passes, and inclusion still fails in the designated original row at every column. Hence every weakly inextensible relation is finite. The same holds trivially at E, giving the boxed form.

## Modal and analytical tests

Every proposition decides permanently at E. For a proposition with true tag its necessity has true tag, so its necessity is possible. With false tag the same applies to the negation. This implies McKinsey. If necessary p is possible then p has true tag, since with false tag its necessity is false throughout the guarded class, on every shift and in E. A true tag gives possibility throughout, including E, hence necessary possibility. Both modal laws hold necessarily.

At the terminal, each fixed type has some finite cardinality d. Its Frege numerals d+1 and d+2 both have empty extension and hence coincide there, whereas d still has an instance. Successor is therefore not injective there. The boxed guard of Arithmetic Necessitism fails at every type, so the principle holds vacuously.

## Restricting the guard

Use the analytical language of [Cardinality, arithmetic and analysis](../index.html#background/arithmetic). The tagged ground raw sorts are fixed before the auxiliary guard is chosen. In the definition of $[*]$ conjoin a closed auxiliary sentence G to the test on the atom a. Use all models of the validity theory satisfying G with a fixed choice of atom at each evaluation. This gives the restricted guarded box
$$
 [*]_G A=\Box_0((G\land a\ne0\land a\ne1)\to A).
$$

If an implication from persistent hypotheses holds throughout that class, the implication with the guard included is valid by auxiliary completeness. Necessitation and distribution then give the guarded box rule. The tag equalities, the order and containment comparisons, the persistence of validities and the inner box protecting each singleton request still work. The partial equivalence including the tagged condition is still a single auxiliary box. Thus §8 gives canonical representatives. Every invariant definable current relation is named by taking the ground test of the assertion that some related tuple satisfies its definition. This saturation gives congruence even on fresh arguments. Consequently the selector construction, the omission test including its top terminal tag, and the §10 obstruction apply with this restricted guard.

## Analytical tests chosen before the guard

Fix an analytical sentence A and a type σ. Use the tagged ground raw sort Sσ, **independent of G**. Form the following closed first-order auxiliary sentence B(A,σ).

> Every real number structure on subsets of D(Sσ), with all auxiliary definable relations as its tests, satisfies A.

Expand the single given A and the five structure components in the arithmetic background. Quantify over the zero element and the raw relation codes of the required finite arities. By §2 precisely the relations definable with parameters are represented by those codes. In particular the quantifiers for induction, fullness, sums, products and the extra relation variables are all first-order quantifiers over fixed raw sorts. Two such structures in one M agree on A. The least paired-successor correspondence on numbers is definable by quantifying over those relation codes. Induction makes it a bijection, and fullness and extensionality then give the definable bijection on reals. Relations on either structure pull back and push forward definably, using the separate maps for number and real places. This works even if the two fields overlap since the argument does not require a single permutation of their union. This is the argument of the background lemma on isomorphism of real structures. It also covers CH, using restrictions of relations to the indicated fields.

At a G-point, a real structure in the restricted priority model yields exactly such an auxiliary real structure on subsets of the field of canonical representatives in D(Sσ). Every auxiliary definable relation on those representatives is available in C by pulling it back via the canonical map and naming it. Conversely every C relation defines one there. Restriction of auxiliary relations from the whole raw sort loses nothing, since a definable relation on the subfield can be extended by false elsewhere. The analytical language only tests a quantified relation on tuples, without testing the identity of relation names. Thus the structure conditions and the reading of A agree in the two interpretations.

In particular **either sign** of B(A,σ) fixes a uniform answer for all C structures of that type. Its negation gives an auxiliary counterexample, so every auxiliary structure on the sort, including a structure coming from C, fails A by the preceding isomorphism. No converse transfer of an arbitrary auxiliary structure into C is needed.

## Compactness

Fix one auxiliary model and an atom there. For a finite list of analytical instances use as G the conjunction of the signs of the corresponding B(A,σ) in that model. Either sign gives a fixed answer for every real structure of the indicated type throughout the restricted class. There are no real structures at the finite terminal. Thus the universal answer holds necessarily by the guarded box rule and the terminal test. All the preceding conclusions hold at the same time, including the fixed failed Transversal Choice instance at e.

Take a many-sorted ultraproduct of these Henkin structures over the finite lists, using an ultrafilter containing the cone above each finite list, as in the [finite-action construction](finite-actions-with-retractions.html). The typing and abstraction equations, the H theorems and the C Logical Equivalence instances are each preserved. This gives one model for every required instance, without an infinite conjunction in a guard.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.
