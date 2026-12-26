# A partition-valued stationary floor

We modify the stationary-floor stack by changing its extensions, not its paths. The modification makes real number structures impossible, without making the individual field finite. It also removes the propositional atoms.

## The Boolean algebra

Fix an uncountable set $I$. A condition consists of a partition of a countable subset of $I$, together with finite binary strings on finitely many of its blocks. Extension enlarges the domain, preserves the partition on the old domain exactly, and extends the strings. Unmarked blocks have empty string. Use the regular open completion $B$ of this forcing. Permutations of $I$ act on the entire construction. Support means pointwise stabilizer support, with countable supports allowed.

Write $b_{in}$ for the Boolean value that bit $n$ of the real on the block of $i$ is one. We use generic-filter language for Boolean-value arguments; all domains, tables and permutations below are ground sets. No existence of a generic over the universe is required. In particular, a claim that holds generically means its Boolean value is one.

Two observations will be useful. First, for any ground countable $T$ and any countable set of forbidden indices, densely one can arrange fresh, pairwise different duplicates of every member of $T$, outside both sets, in its own block. Indeed first include $T$ in the condition and then enlarge its blocks. The resulting simultaneous transposition of originals and duplicates fixes the generic partition and its strings, and hence the generic filter. More precisely, below this condition it preserves membership in the generic filter for every ground condition: compatibility and satisfaction are determined by the partition and strings. The generic filter is recovered from these data, since a condition satisfied by the data is compatible with every condition in the filter.

Second, a condition and a copy of it moved disjointly off a countable fixed set $S$ can be amalgamated if the permutation fixes $S$. Identify just the blocks meeting the common domain, retaining their strings. Blocks disjoint from the common domain can receive independent further bits.

## Tables and interpretation

Use depths $d\geq0$, with a fixed countably infinite individual set $D$ on which all permutations and all transports act trivially. Induct on types, simultaneously at all depths. For a relational type let $A_d$ be the product of its argument domains at $d$, a singleton for propositions. An extension is any countably supported map $A_d\to B$, with the induced action on maps. At the floor a table is a sequence of extensions $E_i$ at depths $i$. At positive depth it is
$$
(E,[G],z),
$$
where $E$ is current, $z$ a table one depth lower, and $G(s)$ an extension at $d+|s|$ for each nonempty finite word of naturals. Forecasts agree if equal as maps on every nonempty node of some prefix-closed tree containing the root and cofinitely many children of each retained node. Call such trees broad. All tables have countable support, by taking unions over raw rows and predecessors. Equality of tables is literal equality with precisely this forecast quotient, not equality at the generic filter.

Return $j$ takes the predecessor. An entrance $h_n$ takes a positive table to $(G(n),[s\mapsto G(ns)],x)$, where $x$ is the original table. From the floor it takes $x$ to $(E_1,[s\mapsto E_{1+|s|}],x)$. Iterate with coherent representatives. The floor lifts $u_i$ are independent of the word of length $i$. Return undoes an entrance exactly. Changing representatives preserves the lifted classes on a broad tree, since the subtree above each retained node is broad. Finite intersections suffice for tuples. Interpret individual constants by a fixed individual and relational constants by full tables.

Here are details of closure, particularly important with Boolean-valued rows. Current truth uses Boolean operations and joins over the entire indicated ground domain for existential quantifiers; identity has values zero and one according to literal equality. Current application reads the extension, with partial application slicing it. For abstraction use the Boolean truth map of the body on the whole argument domain. Assemble the output of each such current rule at every predecessor of the parameters, at all forecast lifts of positive predecessors, and at all uniform lifts of their floor predecessor. This includes the ordinary logical constants with their corresponding current rules. Equivariance gives countable support for the resulting maps; arbitrary joins commute with the permutation action. The construction is independent of representatives: agreement of a finite parameter tuple on a broad tree gives agreement of the **whole** resulting maps there, not merely agreement separately for each bound argument.

Return of an assembled table is assembly at the returned tuple. Entrance transport commutes with assembly on a broad tree by restriction of forecasts and the exact predecessor equation; at uniform floor lifts it commutes exactly. Induction therefore gives substitution, beta and eta, including under binders. Singleton current tests with Boolean values zero and one separate unequal objects. Classical higher-order reasoning is sound by Boolean evaluation with the stated domains and full abstraction; in particular existential elimination uses the join over those very domains. An H-equivalence gives equal Boolean truth maps at every shifted tuple, hence equal abstracts, validating Logical Equivalence and C.

In particular necessity, identity with the top proposition, has a crisp value. At a positive depth it requires truth value one at every predecessor including the current site, on a broad tree of further entrances from each positive predecessor, and at every uniform lift from the floor predecessor. At the floor just the last test is needed. Necessary inclusion uses the same test with pointwise Boolean inclusion. These tests follow directly from table equality, and also apply to formulas containing quantifiers or further modalities. They are transitive by restriction to subtrees and the return equations.

## The bound on inextensible extensions

In fact necessary Finite Inextensibility holds. For a current extension $E$ put $S(E)=\{a:E(a)\ne0\}$. At positive depth suppose $F$ is inextensible, with current row $E$ and forecast $G$. Weak inextensibility holds currently and for cofinitely many immediate entrances, with Boolean value one.

For each of these entrances we have
$$
S(E)\subseteq j[S(G(n))].
$$
Otherwise use at the entrance a tester full except at its immediate predecessor's current row, where it omits the missing tuple. Every possible current member of the entrance extension is necessarily accepted, since its return avoids the omission. But necessary inclusion fails at the returned row. The tester is supported, and the argument uses nonzero Boolean value, not actual truth of the missing tuple.

If $S(E)$ is infinite choose, for cofinitely many $n$, distinct $a_n$ in it and $c_n\in S(G(n))$ returning to $a_n$. At the original site use a tester full except that its single-letter rows omit $c_n$. Countable support admits it. Each fixed tuple is necessarily accepted: its lifted value can hit an omission for at most one first letter, by exact return. Yet no broad tree gives inclusion. This contradicts weak inextensibility. At the floor the first uniform lift is inextensible by transitivity; the same one-omission return test bounds the possible support of the floor row by the image of the finite possible support at that lift.

Thus every such extension is generically finite. Ordinary finite extensions satisfy the internal Frege finiteness predicate: start with the empty extension and add the finitely many tuples, using abstraction and the successor clause. Equivalently one can split the Boolean value into the finitely many membership patterns on the finite possible support. The argument works at every depth and arity, giving in particular both finite rigidity schemes.

At the floor the full individual field is weakly rigid. Persistence is immediate; a tester necessarily accepting each individual has full Boolean rows at every uniform lift, since individual transport is identity. But its first lift is not weakly inextensible: omit different individuals in the successive single-letter rows of a tester, as above. Thus Tame Rigidity fails.

## No real number structure

We give the obstruction at an arbitrary depth and carrier type. Suppose a condition $p$ forces a particular ground tuple of tables to be a real number structure. This suffices to consider, since existential truth is a join. Let $S$ include its supports and the domain of $p$. The standard successor sequence of its zero consists generically of distinct numbers, by the number axioms. Its $n$th term is specified by a finite iteration, so the Boolean values of these specifications are equivariant in the structure parameters.

Choose $i\notin S$. There is an admitted current property of numbers marking exactly the standard terms whose corresponding bits $b_{in}$ hold: take at each argument the join over $n$ of its term-specification value intersected with $b_{in}$. This map has support $S\cup\{i\}$ and may be placed in a current row with other rows empty. Comprehension and extensionality give a unique real coding this property on the numbers. Strengthen $p$ to $q$ deciding a ground representative $y$ for it. Let $T$ be a countable support of $y$, enlarged to include $S$ and the domain of $q$ and $i$.

We claim that $y$ is fixed by a simultaneous swap of $T\setminus S$ with **any** disjoint fresh copy outside $T$. Indeed, strengthen $q$ to supply duplicates for $T\setminus S$ outside $T$. The swap with these duplicates fixes the generic data and fixes the structure. It fixes the specified property in extension, since the swapped index has exactly the same bits. By uniqueness of the real it fixes $y$ literally. This last equality is between ground objects. Conjugating by permutations fixing $T$ pointwise proves the claim for any choice of fresh copy.

Take such a swap $\pi$. Then $\pi q$ forces the same $y$ to code the bits of $\pi i$. If the block of $i$ in $q$ meets $S$, the two bits cannot be separated by amalgamation. To avoid this issue one must choose the index outside the blocks of the support, not just outside the support as a set. This can be ensured before applying comprehension: first enlarge $p$ to include all of $S$ in its domain, then include $i$ in a new separate block. Use this strengthened condition throughout the choice of $q$. Extension preserves separation. Consequently $q$ and $\pi q$ amalgamate with the two distinguished blocks separate, and a further bit can be prescribed differently on them. The same real would have opposite membership answers at the same standard number, a contradiction.

Thus real number structures have Boolean value zero at every depth. The modal test makes every antecedent of Analytic Necessitism false.

## Atomlessness and vicinity

For atomlessness, take a nonbottom propositional table. Choose a countable support for all of its raw rows. A fresh bit $b_{i0}$ need not split an arbitrary supported Boolean value merely by freshness of its index: a condition may already constrain that index. Instead use the following uniform splitting. For each nonzero raw row value choose two disjoint nonzero parts below it, by extending a condition below it with opposite bits on a new block. Replace the row by one part. The chosen parts can be taken to be conditions, hence countably supported; there are only countably many rows. Both the resulting table and its difference from the original have exactly the original pattern of nonzero rows. By the broad-tree test both are nonbottom. This proves the required strict refinement at every site.

Finally at each site take the proposition with value one just at its current row and zero elsewhere. It is true. Any proposition currently true has nonzero current Boolean value and so is possible, with Boolean value one. The current-only proposition therefore necessarily entails its possibility: all other rows of the antecedent vanish. This establishes Vicinity at every site, and hence necessary Vicinity by the modal test. All arguments use only ZFC and apply simultaneously in the single interpretation described above.
