# Paired cuts with hidden real coordinates

The construction combines the paired-cut calculation of *Delayed labels on a line of priorities* with a symmetric Boolean-valued interpretation of the rows. The important feature of the latter is that names for subsets of the numbers are available without a family of distinct objects representing all their current extensions.

## The Boolean algebra

Take disjoint sets $A,J$ of cardinality $\aleph_1$. Use the complete Boolean algebra $B$ of the forcing whose conditions consist of a countable partial function $u:A\to J$ and a finite partial function $v:J\times\omega\to 2$, ordered by extension. Write $\pi$ for the generic assignment and $c_j$ for the generic bit sequence at $j$. These are just notation for Boolean values; no generic extension is required.

The groups of permutations of $A$ and of $J$ act on conditions in the evident way. We use countable supports in $A$: fixing the support pointwise must fix the object. We require invariance under **all** permutations of $J$, not merely those fixing some support. On the domains constructed below the latter action is consequently trivial. In particular the bits of $c_{\pi(i)}$ are allowed Boolean values with support $\{i\}$.

Two facts will be useful. A Boolean value invariant under both full groups is zero or one: any two conditions can be made compatible by moving their countable label and coordinate sets apart. Also, if a condition assigns identical coordinates to the two members of each of a countable collection of disjoint pairs of labels, the permutation interchanging those pairs acts trivially on the Boolean algebra below that condition. Indeed every stronger condition is fixed.

## Arrows and domains

Use sites $W,V$ with ordinary auxiliary pairs indexed by $\xi<\omega_1$, and an additional auxiliary point $*$ at $V$. There are identities and the inclusion $W\to V$. At every index there is a plain rank followed by a tagged rank with columns in $\omega$. For either rank use every source and target among the two sites and every output point at or above the index, including $*$ when available. The auxiliary function fixes the ordinary points strictly below the index and sends everything else to the output.

Compose auxiliary functions, taking the lesser rank and the first column attaining the minimum when tagged. Identities and inclusion have infinite rank. These rules are associative: the composite collapses precisely the tail at the least index, and column selection is first attainment of a minimum.

Add a site $T$ with identity and the same plain and tagged ranks, but no auxiliary data, using the same minimum rule. There is a unique exit from each core site to $T$; composition through an exit gives the appropriate unique exit. Fix a free ultrafilter on the columns.

Use one individual throughout. Recursively, a raw relational object assigns to each outgoing arrow a $B$-valued relation on the actual lower domains at its target, or a bit in $B$ at type $t$. Require countable support of the entire table and invariance under the hidden-coordinate group. Permutations act on the Boolean values and arguments, not on arrows.

At a core source require a finite pin of auxiliary points and an ordinal bound, with the pair at the bound pinned. Core rows depend only on the target, images of the pin, and the descriptor: the rank and column, if applicable, through the bound, and blank above it. At $T$ require eventual equality to the identity row. At a core exit require the row to be invariant under the whole label group too.

Identify tables agreeing exactly at identities, inclusion, plain arrows and exits, and at each tagged index on an ultrafilter-large set of columns simultaneously for all targets and outputs. Agreement here is equality of whole Boolean-valued extensions, not equality at a chosen Boolean point.

At every site every countably supported, hidden-coordinate-invariant current relation has a name. At the core repeat it on rows targeting the source and use zero elsewhere; at $T$ use a constant table. In particular current singletons and all the supported tests used below exist. Interpret individual names by the unique individual and relational names by top tables.

## Verification of the interpretation

Transport along core arrows and along the line is raw precomposition. Transport through an exit gives the constant table with the specified exit extension. Thus further transport agrees with composition, including on the exit. A transported core pin consists of the images of the original pin together with the pair at its bound. The suffix data determine the composite pin images and visible descriptor by the minimum rule. In fact identical target, pin images and descriptor for two initial arrows give identical whole shifts. Eventual constancy on the line is preserved as well.

Equivalence descends through compulsory arrows and through a large set of initial columns at every tagged index, uniformly in the other arrow data. A tagged composite either keeps a good initial column, becomes plain, or uses the suffix column, in which case use the original large set at that suffix index. This also proves the assertion for the line.

Use ordinary Boolean operations and arbitrary Boolean meets and joins for current quantification over the local domains. Application reads the current extension. Equality is literal equality of domain objects, with values zero and one; the singleton tests verify Leibniz separation. For an abstract take at each arrow the current Boolean extension of its matrix on the shifted parameters, over **all** local bound tuples. These operations are equivariant. The finite union of parameter supports suffices, and the combined pins and enlarged bound suffice by the whole-shift observation. At the exit the shifted parameters are invariant constant tables, so the abstract has invariant extension and constant subsequent rows. This includes abstracts with fresh higher-type arguments, whose extensions need not be two-valued. Variables retain their own tables.

Induction on terms, using simultaneous column comparison for the finitely many parameters, gives independence of representatives and the shift law. Consequently substitution, beta and eta hold. Current Boolean semantics validates classical higher-order reasoning; logical equivalences on abstracts hold by evaluating at every shifted assignment and bound tuple. This is the table verification of C, with complete Boolean semantics in place of two-valued current semantics. In particular $\Box p$ has value one exactly for the top scalar table, and zero otherwise. Thus its test uses Boolean value one on compulsory rows and uniformly on large sets of columns at each tagged index. Possibility dually tests nonzero values.

Equivalently one can obtain ordinary two-valued Henkin evaluations of these assertions: close a countable collection of parameters and formulas under term formation and witnesses for Boolean existential values on dense sets of conditions, using a countable elementary substructure of a sufficiently large set-theoretic structure containing the interpretation. Meet its countably many dense sets by a descending sequence of conditions. The resulting Boolean truth evaluation on the restricted domains satisfies the truth lemma by induction, with existential witnesses supplied by those dense sets. All C instances and the signs proved with value one are retained.

## Absence of real structures

Work at any site and any proposed real structure. Denote its number and real fields by $N,X$. Let $S$ be a common countable support of its parameters. Suppose a condition forces the real-structure axioms.

We first show that every literal object $x$ having nonzero membership in either field together with these axioms is supported by $S$. Strengthen a witnessing condition to assign coordinates to a countable support $L$ of $x$ and to $S$. Interchange $L\setminus S$ with fresh labels outside the condition's domain and $S\cup L$, using a permutation $g$ of disjoint pairs. The condition and its transform are compatible; their union assigns identical coordinates on the pairs. Below this union $g$ acts trivially on Boolean values.

The current predicate of objects fixed literally by $g$ is admitted, since the moved labels form a countable support. Below the union condition this predicate contains zero and is successor-closed on the numbers, by equivariance and uniqueness. Induction therefore puts every number in it. Extensionality of the reals then puts every real in it as well: a real and its transform have precisely the same number members. In particular $gx=x$.

Thus $x$ has supports $L\cup S$ and $gL\cup S$, whose intersection is $S$. Here the intersection rule follows directly from the full symmetric group: for disjoint countable sets $D,E$ outside $S$, the pointwise stabilizers of $S\cup D$ and $S\cup E$ generate the stabilizer of $S$. Indeed move the image of $D$ off $E$ by a permutation fixing $D$ pointwise, then match that image of $D$ by a permutation fixing $E$ pointwise; the remainder fixes $D$. There are uncountably many spare points. This proves the claim.

Now choose a condition forcing the structure, assigning all of $S$, and choose a fresh label $i$ assigned a coordinate $j$ outside the range on $S$ and outside the previously specified coordinates. Form the current property of numbers whose Boolean extension is the join, over ordinary $n<\omega$, of the condition that the argument is the $n$th successor of zero and the bit $c_{\pi(i)}(n)$ is one. This is an admitted extension with support $S\cup\{i\}$. No assumption that the number field is externally standard is needed.

By the real-structure representation axiom, strengthen to a condition $d$ with a particular real $r$ representing this property. By the claim, $r$ is supported by $S$. Move all labels of $d$ outside $S$ to fresh labels, and simultaneously interchange $j$ with a fresh coordinate $k$ outside the range and bit data of $d$. The transformed condition is compatible with $d$: assignments on $S$ are unchanged and the two sets of bit specifications agree wherever they overlap. It fixes the structure and $r$ as objects. The common extension consequently forces the same real to encode both $c_j$ and $c_k$ on every standard numeral. Specify opposite bits at a previously unspecified natural position to obtain a contradiction.

This proves Boolean impossibility of real structures at every site and type. The argument used the actual admission of a property of numbers, not an external power-set assumption. Both analytic necessitism schemas, including every represented-power bound, now hold by false antecedents.

## Finiteness and McKinsey

In fact every weakly inextensible relation is finite at every site. For a fixed $F$, consider the set of literal tuples with nonzero current membership. If finite, its Boolean extension is Frege finite, by finite deletion and successor, partitioning on the finitely many membership bits.

Otherwise choose distinct such tuples $x_n$. Take indices $k<j$ above all bounds and ordinary pin indices of their representatives and of $F$. Use plain self-cut $k$ and tagged self-cuts $j$ with fixed allowed outputs, using $*$ at both indices at $V$. On the line no output is needed. These cuts preserve the specified objects. For any raw tuple the $j$-shift in column $n$ can equal $x_n$ for at most one $n$: postcomposition by the compulsory $k$-cut fixes the $x_n$ and makes the composite independent of $n$.

Take the tester full except for omitting $x_n$ on the specified $j$-arrow in column $n$. It is admitted by countable support, with the pair at $j$ detecting the output at core sites. Every current tuple necessarily passes it, whereas $F$ does not entail it, since the omitted membership has nonzero Boolean value in every column. This is exactly the weak-inextensibility obstruction of *Delayed labels on a line of priorities*. The tester has full exit row. Necessary inclusion is crisp, so a nonzero violation in every column of the chosen cut refutes it with value one. The argument applies to every relation in the full local domain at each of $W,V,T$, including arity zero. The closed implication from weak inextensibility to finiteness consequently has value one on every compulsory row and in every column. This gives necessary Finite Weak Inextensibility, hence also necessary Finite Inextensibility and necessary Finite Weak Rigidity.

Every old scalar settles at the compulsory exit: its invariant exit bit is zero or one by the first symmetry fact, and its subsequent table is constant. Thus at $W$, necessarily possible implies possibly necessary.

## The two-hat obstruction

Use the paired-site argument of *Delayed labels on a line of priorities*. Let $Y$ accept at $V$ precisely the scalar objects admitting a pin without $*$, and accept everything at $W$ and at exit. These invariant extensions give an admitted table. The test that $*$ maps to $*$ witnesses properness at $V$, by comparison with arbitrarily high ordinary-output cuts. Hence $P=\forall z^t\,Yz$ holds exactly outside $V$.

At $W$, for each scalar $z$ use the true guard requiring an endomorphism fixing its pin completed to ordinary pairs, including the bound pair. Write $Dq=\Diamond_{\ne}q$. Wherever $D$ of this guard holds, recovery of the guard is possible. The initial arrow must therefore preserve the pinned pairs injectively and have blank descriptor. Its transported scalar has no star pin. Consequently every original $Yz$ is two-hat necessary. By the C results that two hats imply 5-necessity and that 5-necessity has Barcan at $t$, $\Box_5P$ holds.

At the inclusion, take any source scalar $q$ of nonzero current value and any target scalar $r$ of nonzero current value. Cut back to $W$ with ordinary output and return to $V$ with output $*$ at a common plain index above both bounds and all ordinary pins. The first composite restores the current value of $q$, and the return restores that of $r$. Thus $\Diamond(\Diamond r\land q)$ holds there for every such $r$, giving $Dq$ at the inclusion. Since $P$ fails there, no currently true guard witnesses two-hat necessity of $P$. This refutes the local implication, and reflexivity refutes its necessitation as well.
