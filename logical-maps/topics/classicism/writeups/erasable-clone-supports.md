# Boolean completeness and analytical agreement without arithmetical agreement

The construction uses two independent features of a support condition. Permuting fresh copies of a coordinate makes joins of admitted families of propositions particularly simple. Deleting copies makes it impossible to represent all the locally available sets of numbers by unique entities. The latter condition is imposed on whole transported entities, not just on their current extensions.

## The terminal and the site

Let $T$ be Zermelo set theory with Choice, with Separation as a schema. ZFC proves its consistency, using $V_{\omega+\omega}$. By the second incompleteness theorem and completeness, take a countable model of $T+\neg\operatorname{Con}(T)$. Use its internal full finite-type hierarchy on its naturals as a classical one-object terminal $h$. Write $E$ for its individual set and $H_\tau$ for its domains. All these are ground sets. At $h$ the Frege arithmetic at $e$ is internally standard, hence satisfies $\neg\operatorname{Con}(T)$.

For the construction of the other object, work temporarily in a forcing extension by a sequence $c=(c_i:i\in\omega)$ of Cohen subsets of $\omega$, using finite conditions. The descent to ZFC is given below.

Put $P=\omega\times\omega$. The first coordinate of a pin is its label; the second distinguishes clones. Let $M$ consist of the ground injections $m:P\to P$ preserving labels and having finite complement of their image. Use ordinary composition, writing $mn=m\circ n$. The loops at the other object $o$ form $M^{\mathrm{op}}$ under categorical composition. Travelling first along $m$ and then along $n$ has coefficient $mn$. There is one arrow $d:o\to h$, with $d$ absorbing after any endomorphism. There are no arrows back. Evaluate at $o$. Individuals at $o$ are $E$, with all transports the identity.

## Admitted tables

Write a relational type in uncurried form $\bar\tau t$, allowing the empty tuple. Inductively, a candidate at $o$ consists of a terminal value in $H_{\bar\tau t}$ and a table $F(m)$ of subsets of the product of the source argument domains, one for each $m\in M$. Its transport $F|m$ has table $n\mapsto F(mn)$ and the same terminal value. Transport along $d$ takes the terminal value. Equality is equality of these entire data.

We specify the domains using forcing names. All requirements on names below are forced by the top condition. A permutation $\pi$ of the labels acts on the generic sequence by reindexing, on pins by $(i,j)\mapsto(\pi i,j)$, and on $M$ by conjugation. Write $\rho_\pi$ for the corresponding renaming of tables and their arguments, recursively, leaving individuals and terminal values alone. Thus renaming a table at $m$ puts its renamed extension at $\pi m\pi^{-1}$. Use ground permutations throughout.

Admit the values of names $F$ for candidates having a finite ground support $S\subset P$ with the following properties:

1. For each unit $u$ of $M$, $F(mu)(\bar x|u)=F(m)(\bar x)$, in truth-value notation.
2. If $m^{-1}$ and $n^{-1}$ agree as partial maps on $S$, then $F|m=F|n$.
3. For every $m$, the name $G=F|m$ satisfies
   $$G^{\pi c}=\rho_\pi G^c$$
   for every $\pi$ fixing the labels of $m^{-1}S$ pointwise. Superscripts denote evaluation with the indicated generic sequence.

The third condition applies even when the deleted pins had labels not fixed by $\pi$. This is essential. These definitions are set-sized: at each type the candidate tables form a name for a set, and one can take names for its elements modulo forced equality, using Boolean-valued names of bounded rank. The requirements are invariant under forced equality. Equivalently one takes a set of representatives for the forced-total names for members of the candidate set and retains those satisfying the conditions.

Renaming carries the domains for $c$ onto those for $\pi c$, by induction: conjugate the indices, rename the support, and apply the three conditions to the conjugated maps and permutations. Transport by $m$ preserves admission with support $m^{-1}S$, by composition of partial inverses. Units consequently act bijectively on every domain. In particular a unit fixing $S$ pointwise fixes $F$.

## Closure and interpretation

Application fixes an initial argument of a table, transporting that argument at every index, and applies the terminal component to its terminal argument. This satisfies the three conditions with the union of the supports. For example, equality of partial inverses on the union gives equality of both transported operands, and the renaming requirement holds for both operands after each transport. The table condition for units follows by transporting the fixed argument as well. The same verification gives the usual currying interpretation.

For clarity, the comprehension verification can be made directly with the truth tables of formulas. At $m$ take the extension of the formula with its parameters transported by $m$ and its displayed argument variables ranging over the source domains. At $d$ take the terminal interpretation with transported parameters. The terminal table exists by internal comprehension there. These prescriptions commute with further transport. Units preserve truth with all arguments transported: they act bijectively on quantifier domains, preserve atomic application by condition 1 and preserve literal equality; for the modal clause left multiplication by a unit permutes the outgoing endomorphisms and leaves the exit unchanged. Thus the new table satisfies condition 1. Equal transports of all parameters give identical residual tables, giving condition 2 with the union of their supports. The interpretation commutes with renaming of the whole site and domains, including quantification over all admitted entities and the modal clause over all arrows. Applied after each $m$, this gives condition 3 for that same union. This argument, together with application, is the structural induction for lambda abstraction, including partially applied relations. Logical constants use empty support. Interpret every relational signature constant by its top, with top terminal value.

The resulting tables therefore give an action model in the sense of the action semantics of *Classicism*, Appendix D. In particular equality of current extensions has not been used as equality of relations. Nor is arbitrary external comprehension being assumed at $o$.

## Completeness of the propositions

The source propositions are exactly a finite-coordinate Boolean cylinder on the deleted set $P\setminus m[P]$, together with an independent terminal bit. Indeed, condition 2 reduces the table to the partial inverse on a finite support, and condition 1 removes dependence on the positions of surviving preimages: two such finite lists of preimages are related by a label-preserving unit. Conversely each such cylinder, with either terminal bit, has a ground name satisfying the conditions, including after deletion. Every finite deletion pattern is attainable. Entailment is coordinatewise inclusion, including the terminal bit.

Let $X$ be an admitted property of propositions with support $S$, and let $A$ be its current extension. This set is invariant under every clone permutation fixing $S$. For each $b\in A$ project its cylinder onto $S$ by existentially forgetting all other bits. Take the union of these projections, and take the disjunction of their terminal bits. The result $a$ is admitted: there are only finitely many patterns on $S$, regardless of the size or definability of $A$.

It bounds $A$. If $q$ is any upper bound with support $L$, move the support of each $b$ outside $S$ off $L\cup S$ by a clone permutation fixing $S$. The moved proposition still belongs to $A$. Its free bits outside $S$ can now be assigned independently of the bits in $L$, so its projection onto $S$ entails $q$ on the cylinder coordinate. The terminal comparison is immediate. Thus $a\le q$. This proves the join assertion for every admitted property, not for every external subset. Complementation gives the stated meet assertion. At $h$ completeness is classical, and these are the only two objects. Hence Boolean completeness and its countable versions hold necessarily, for every counting type.

## Erasure rules out real structures at the source

Suppose a real structure $R$ exists at $o$, at any type. Choose names for its finitely many parameters and let $S$ be their combined support. Choose a label $i$ absent from $S$, and a pin $p$ of label $i$.

There is an admitted property of the numbers of $R$ picking out precisely the standard numerals whose indices belong to $c_i$. Explicitly, at $m$ use the empty extension if $p$ is deleted. Otherwise use the standard finite successor iterations of zero in $R|m$ with indices in $c_i$. This prescription can be made total even on malformed structures by using the finite successor-path definition of each numeral. Use empty terminal extension. The table has support $S\cup\{p\}$: unit covariance follows from transport of finite paths, locality from equality of transported parameters and the survival test, and after deletion of $p$ the residual table is altogether empty. While $p$ survives its label is fixed in condition 3. Thus the prescription is an admitted test without any assumption that the numbers of $R$ are externally standard.

Let $r$ be its unique representing real. Each clone permutation fixing $S$ fixes $R$, fixes each of its standard numerals, and preserves this particular current subset of its numbers. By uniqueness it fixes $r$ literally. Choose an admitted name for $r$ with support $B$. Choose a unit $u$ fixing $S$ that moves the extra pins of $B$ to fresh positions, so that $u^{-1}B$ and $B$ intersect only in $S$. In the actual extension $r|u=r$. Choose a cofinite injection $m$ deleting $B\setminus S$ and fixing $S\cup u^{-1}B$ pointwise. Such maps are obtained by shifting unused clones within each affected label. By locality applied to $r|u$,
$$r|m=(r|u)|m=r|u=r.$$
But the name for $r|m$ now has support $m^{-1}B\subseteq S$.

Read off from this last name and the names for $R$ the set of standard indices whose numerals belong to the represented real, using a fixed total convention off well-formed structures. This is a name for a subset of $\omega$ invariant under every label permutation fixing the labels of $S$: the reading is equivariant and its output has no pins. In the actual extension it is $c_i$. This is impossible. If a finite condition forces that equality, swap $i$ with a label outside the condition and the support. The condition and its image are compatible, and together would force two distinct Cohen coordinates to be equal.

There are consequently no source real structures at any type. At the sole remaining object $h$, all real structures of a given type agree on every analytical sentence, including those with unrestricted higher relation quantifiers, by internal categoricity and transport of relations along the internal isomorphism. This is the classical full hierarchy internally, not a claim of external fullness. Both analytical necessity schemas follow.

## Arithmetic and operations

At $o$ the individual set is externally infinite. All ground finite subsets and finite bijection graphs are available by constant source tables, with arbitrary fixed terminal components. In fact every current finite subset of $E$ is ground. The test on individual properties that their current extension is externally finite is admitted: use this same test at every index and any fixed terminal component. It has empty support, since finiteness is invariant under units and renaming. Equivalently one can test cardinalities by whether they are the cardinality of a property with such an extension. This gives the inductive standard cut in the Frege construction; conversely every standard finite cardinality is reached by finite successor iteration. Equinumerosity and the finite addition and multiplication graphs have their ordinary meanings by the available finite graphs. Thus $I_e$ holds and this arithmetic satisfies $\operatorname{Con}(T)$. At $h$, $I_e$ also holds and the opposite sentence holds. This refutes necessity of arithmetic.

Finally the source relation on propositions prescribing top for a currently true input and bottom otherwise is total and single-valued, by comprehension using literal equality. Two inputs can have opposite current truth but identical terminal bit. An operation representing the prescription would have to give them identical terminal outputs, whereas top and bottom have distinct terminal outputs. Thus even plenitude fails, and so does functional choice.

## Removing the generic extension

The construction requires no transitive-model assumption. The forcing argument over the universe proves existence in the extension. The assertion needed here can be expressed by a ground, countable many-sorted first-order theory of action tables: sorts for objects, arrows and typed fibers, transport, application and truth, the action and extensionality axioms, and the comprehension instances. Formula satisfaction at an object translates recursively, with the box quantifying over outgoing arrows. Add the stated signed instances, using the particular arithmetic witness above. The extension supplies a model, so no finite formal contradiction from this ground theory exists in ZFC, since any such proof would persist under forcing. First-order completeness supplies a model already in ZFC. The pure countable language suffices; arbitrary relational signature constants can subsequently be assigned tops. This preserves all the asserted pure verdicts.
