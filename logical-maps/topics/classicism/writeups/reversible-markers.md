# Reversible markers and cancellable entrances

There is a single-site model of C with Logical Necessity, necessary Finite Weak Rigidity and necessary Vicinity, but without Transversal. The construction works for every permitted set-sized signature.

The distinction between two groups is important. A large group supplies reversible moves, whereas its subgroup supplies symmetries of current evaluation. Supports for the large group constrain the possible representatives of a current extension.

## 1. Moves and tables

Take an uncountable set $I$ and an uncountable abelian group $K$, for example the additive group of the reals. Put $D=I\times K$, and let $G$ consist of the permutations

$$ (b,k)\longmapsto(\pi b,k+z_b) $$

with $\pi$ a permutation of $I$ and $z_b\in K$. Let $A=D^{\mathbb N}$, with the coordinatewise action of $G$, and put $W=\operatorname{Sym}(A)$. Regard $G$ as a subgroup of $W$.

Use the following letters:

* every permutation in $W$;
* entrances $H_n$ for $n\in\mathbb N$ and a return $R$;
* a reset $J_B$ for each closed sentence $B$ of the signature.

Words are written in execution order. Impose the group laws for permutation letters, commutation of permutations with entrances and returns, and

$$ H_nR=1. $$

There are no equations across resets. In particular a segment without resets has a permutation component and a stack component, the latter reduced by deleting adjacent entrance-return pairs. Its unique reduced stack word consists of some unmatched returns followed by some entrances.

A broad tree of unreduced words is prefix closed, contains the empty word, and retains at each node all permutation, return and reset children and cofinitely many entrance children. Finite intersections and continuations of broad trees are broad.

Construct the domains by type. Outputs are auxiliary bits at $e$, truth bits at $t$, and sets of tuples of already constructed argument classes at positive relational arities. A raw table $P$ assigns outputs to words, respecting the word equations. Write $P_u(v)=P(uv)$. Require at every word $u$:

1. $P(ug)=gP(u)$ for $g\in G$, acting on output tuples by the already constructed actions and trivially on bits.
2. There is a countable $E_u\subseteq A$ such that $P_{uw}=P_u$ whenever $w\in W$ fixes $E_u$ pointwise.

Identify tables agreeing in whole outputs throughout a broad tree. Restarting at any word preserves admission. At retained nodes of a comparison tree the restarted classes agree by continuation. In particular mandatory letters induce maps on classes, and the permutation letters give a genuine left action of $W$ by prefix shifts. This explains the actions used recursively in clause 1. An individual entrance need not induce a map on classes.

Every class has a countable $W$-support. Consequently it has a countable support in $D$ for the action of $G$, obtained by collecting entries of the supporting markers.

## 2. Current evaluation and C

Every current extension $U$ supported by countably many points of $D$ under $G$ is available. Choose a marker listing those points, or use the empty support if none are needed, and denote the resulting set of markers by $E$. Before a reset, at permutation component $w$, display $gU$ if $w|E=g|E$ for some $g\in G$, and the empty extension otherwise. After a reset display the empty extension permanently. The rule is well defined by support, satisfies clause 1, and before a reset has suffix support $wE$. Invariant extensions also have constant tables.

Use the current interpretation of the logical operations, including literal class equality and quantification over the whole appropriate domain. For each term use its current evaluation at the shifted raw parameters as its row at a word. Application slices the operator's current extension at the argument class; abstraction takes the extension of the body over all bound values.

Here are the closure checks. Current evaluation is $G$-equivariant by induction, using the bijections of whole domains for binders. Thus the resulting tables satisfy clause 1. The union of the finitely many parameter supports at a word suffices for clause 2, since a permutation fixing that union preserves the entire suffix tables of the parameters. The word equations hold for the same reason. Changing parameter representatives gives agreement on one common broad tree: at each retained word the parameter classes agree, which suffices for the entire extension of an abstraction, not merely each of its instances separately.

Restarting term evaluation therefore agrees with evaluation on restarted parameters. This gives substitution, including under binders, and beta and eta conversion rowwise. Singleton predicates exist by the supported-extension construction and separate distinct classes. As in the term-model argument of **public ordinal-resets**, these facts validate H; an H-equivalence holds at every shifted assignment and every bound tuple, giving equality of the abstract tables and hence Logical Equivalence and C. The auxiliary individual bits are not used as logical truth tests.

A box requires truth on a broad tree, and relational inclusion requires inclusion of whole rows on such a tree. Pure closed sentences have constant tables. Frege finiteness is ordinary current finiteness: the standard numerals count finite extensions by deletion and successor, and their invariant field is admitted, inductive and contained in every inductive predicate.

## 3. Vicinity

Let $p$ be true precisely before any reset and when the reduced stack word contains no unmatched returns. This is an admitted bit table with empty permutation support.

At every word where $p$ holds, a string of compulsory returns cancels all remaining entrances. Following this by the inverse permutation restores the empty word by the equations. Thus every initially true proposition is possible there, using a mandatory continuation. In particular $p$ is true and $p\le\Diamond q$ for every true $q$. The existential sentence is pure, so Vicinity is necessary.

## 4. Finite Weak Rigidity

Use the two requirements of weak rigidity: actual members are necessarily members, and weak inextensibility excludes a relation necessarily accepting each original tuple separately but failing to include the given relation. The latter is the weak-inextensibility test used in **public ordinal-resets**, §5. Here the member-preservation requirement allows a single entrance priority.

Suppose $F$ is weakly rigid with infinite current extension. Choose distinct current member tuples $b_i$, with raw representatives, and a representative of $F$. Since $\Box F b_i$, choose pairwise distinct indices $n_i$ such that at the direct entrance $H_{n_i}$ the shifted $F$ contains the shifted tuple

$$ c_i=[(b_i)_{H_{n_i}}]. $$

There are cofinitely many eligible indices for each $i$. The compulsory return sends $c_i$ to $b_i$.

Choose a countable set $E$ of markers supporting all the $c_i$ under $W$. Construct a tester $T$ displaying the full extension except in the following circumstances. Before any reset, with reduced stack word exactly $H_{n_i}$ and permutation component $w$ agreeing on $E$ with some $g\in G$, omit just $gc_i$.

Agreement on $E$ makes the omitted tuple unambiguous. The rule satisfies current equivariance, and $wE$ supports the entire suffix before a reset; afterwards the table is constantly full. Thus this is an admitted relation.

Fix any raw tuple $a$. If it encounters an omission, the word equations and the permutation action give

$$ w[a_{H_{n_i}}]=gc_i. $$

Since $g^{-1}w$ fixes $E$, this implies $[a_{H_{n_i}}]=c_i$. Applying the compulsory return gives $[a]=b_i$. There is at most one such $i$. Prune that one entrance index, if any, everywhere on the tree. No reduced word on the retained tree can expose the offending entrance. Consequently $\Box Ta$ holds for every original tuple separately.

Nevertheless at every direct $H_{n_i}$ the shifted $F$ contains $c_i$ and the tester omits it. Infinitely many direct children witness failure, so $F\not\le T$. This contradicts weak inextensibility.

The argument applies at every positive arity; propositions already have finite extensions. The schemas are pure, giving necessary Finite Weak Rigidity and hence also local Finite Weak Rigidity and Finite Rigidity.

## 5. Failure of Transversal

For $a\in A$ let $q_a$ test, before any reset, whether the permutation component sends $a$ to a constant sequence. After a reset it is false. These tables satisfy both laws, and $gq_a=q_{ga}$. Distinct markers give distinct classes, since a mandatory permutation can send one to a constant sequence and the other to a nonconstant sequence.

Write $a_{b,k}$ for the constant marker with value $(b,k)$. The current extension

$$ U_b=\{q_{a_{b,k}}:k\in K\} $$

is supported under $G$ by the single point $(b,0)$, so has a name.

We use an elementary support fact for $W$: the intersection of two countable supports is a support. Indeed, the pointwise stabilizers of $E$ and $E'$ generate the stabilizer of their intersection. For a permutation fixing the intersection, first postcompose by a permutation fixing $E$ to move the images of $E\setminus E'$ outside $E'$. The resulting restriction to $E$ extends to a permutation fixing $E'$, leaving a factor fixing $E$. These extensions exist because the sets being prescribed are countable and $A$ is uncountable.

No name $Z$ of $U_b$ can be fixed by all translations on block $b$. Otherwise take a countable $W$-support $E$ of $Z$. Choose a translation $g$ on that block such that $E\cap gE$ contains no marker mentioning $b$: each pair of markers involving that block excludes at most one translation, and $K$ is uncountable. Both $E$ and $gE$ support $Z$. Their intersection therefore supports it. A swap of $b$ with a fresh block fixes this intersection but changes $U_b$, contradicting current equivariance.

A transversal at argument type $t$ would have countable $G$-support in $D$. Choose a block $b$ outside that support. All its translations preserve the transversal and $U_b$, so uniqueness forces the selected name of $U_b$ to be fixed by them all. This is impossible. Thus Transversal fails, as does its necessary version.

## 6. Simultaneous interpretation of the signature

Finally interpret the names using the sentence resets. There are only countably many pure patterns obtained from closed sentences by replacing distinct names with typed slots in first-occurrence order. Choose a witnessing tuple of raw tables for each realizable pattern. Let $E$ be a common countable $W$-support of their initial raw tables. Use constant zero bits and empty extensions as defaults.

Before the first reset each name displays its default output. On the first $J_B$, if the preceding permutation component agrees on $E$ with some $g\in G$, enter the chosen raw table for that name's slot of $B$, prefixed by $g$. Use defaults for missing slots, unrealized patterns or failed agreement. Thereafter follow the entered table.

The choice of $g$ is immaterial by raw support. Before a reset the suffix support is $wE$, and current outputs are invariant; after a reset both laws follow from the entered system. No equations cross a reset. These are therefore simultaneous legitimate interpretations of all names.

The mandatory direct $J_B$ realizes the entire chosen assignment whenever the pattern of $B$ is realizable. Conversely, possibility of a named sentence implies truth at some word, whose shifted denotations supply actual witnesses at this same site. Applying this observation also to negated matrices gives Logical Necessity with the distinct matching constants and free-variable restrictions of Witnessed Possibility. All earlier conclusions are pure and remain unchanged.
