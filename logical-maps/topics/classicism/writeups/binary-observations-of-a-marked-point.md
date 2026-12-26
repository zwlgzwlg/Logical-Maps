# One marked point observed by propositions

In ZFC the following hold together at a point of a C model.

* Mathematical Possibilism, with the power-closed smallness test.
* Necessary Boolean Completeness and necessary Weak Rigid Comprehension at all relational types.
* Failure of Inextensible Comprehension at type $tt$, hence also of its necessitation.

Use the action of [One new individual at the upper point](one-new-individual-upper-point.html). We keep its moving points as indices, with a single actual individual throughout. A binary observation at a terminal object makes each index visible as a proposition. Countable pins suffice for the smallness argument.

## The model

The main objects are $E,O$ with index sets $A_E=A=\omega_1$ and $A_O=A\sqcup\{*\}$. Call $A$ the old part. The arrows between them are all injections into the old part of their target, and also all permutations of $A_O$ fixing $*$. Use all permutations of $A$ as symmetries at $E$ and all permutations fixing $*$ at $O$.

Add distinct terminal objects $D,D_0,D_1,\ldots$ with only the identity out of each. From either main object $W$ the arrows to $D$ are all functions $\lambda:A_W\to 2$, with composition by precomposition. There is a unique arrow from either main object to each $D_n$. These rules give a category. Evaluate at $E$.

Every object has just one individual. Take full typed domains at the terminal objects. At a main object admit, recursively, all relational tables $F$ with a row $F_f$ of target tuples for each outgoing arrow $f$ satisfying both conditions below. The empty tuple gives propositions.

1. $F_{gf}=g[F_f]$ for each target symmetry $g$.
2. There is a countable pin $S\subseteq A_W$ such that arrows to the same target agreeing on $S$ have identical rows. This applies to injections and binary observations. At $O$ always include $*$ in $S$.

Transport precomposes the rows. A pin transports to its image under any main arrow. Agreement of arrows on a pin gives equality of the **entire transported tables**, since every further arrow preserves this agreement. These observations give the usual action-model closure check. Symmetries act invertibly on the typed domains and preserve truth and quantification. An abstraction reads its body on transported parameters and arbitrary local arguments. Its rows are equivariant under target symmetries, and the union of parameter pins pins those rows by the whole-table observation. Application and the logical constants obey the same conditions, with identity testing actual equality at the target. This gives C by the action semantics, with entailment exactly rowwise inclusion. Use the unique individual and top relations for signature constants.

## Joins at every type

At a main object $W$ take an admitted family with current members $\mathcal F$ and pin $N$. Every source symmetry fixing $N$ pointwise permutes $\mathcal F$, by the two table conditions at the identity.

For the main rows, use representative arrows $b$ as follows. At $E$ take the identity and the inclusion into $O$. At $O$ take the identity, a bijection onto $E$, and a bijection onto the old part of $O$. These represent the kinds distinguished by the target and, at $O\to O$, by whether $*$ is fixed. For any countable pin $S$ each arrow $f$ of that kind agrees on $S$ with $gb$ for some target symmetry $g$. Indeed the partial matching extends to a permutation since the unused old parts both have cardinality $\aleph_1$. An assigned representative row invariant under the stabilizer of $bS$ therefore determines an admissible row at $f$ by applying $g$. Comparison on representative rows suffices for comparison on all main rows, by interpolating at the union of the two pins.

Set $J_b=\bigcup_{F\in\mathcal F} F_b$. Each target symmetry $g$ fixing $bN$ satisfies $gb=b\gamma$ for a source symmetry $\gamma$ fixing $N$, by restriction to the range and conjugation along $b$. When $W=O$, this fixes $*$ since $*\in N$. Hence $gF_b=F_{b\gamma}=(\gamma F)_b$. The unions are invariant as required, giving the least upper bound on main rows, pinned by $N$.

At the unique exits to $D_n$ take ordinary unions. At the binary observations take
$$
 J_\lambda=\bigcup\{F_\mu:F\in\mathcal F,\quad \mu|_N=\lambda|_N\}.
$$
This is pinned by $N$ and is an upper bound. Let $H$ be any upper bound with countable pin $S\supseteq N$. If $u\in F_\mu$ contributes to $J_\lambda$, choose a pin $P$ for $F$ and a source permutation $\gamma$ fixing $N$ and moving $P\setminus N$ off $S$. There is an observation $\nu$ agreeing with $\lambda$ on $S$ and satisfying $\nu\gamma=\mu$ on $P$, as the prescriptions agree on their overlap. Since $\gamma F\in\mathcal F$,
$$
 u\in F_\mu=F_{\nu\gamma}=(\gamma F)_\nu\subseteq H_\nu=H_\lambda .
$$
This proves leastness including at the new exits. All the rows together form a single admitted join. Complements give meets. Terminal objects have full domains, so Boolean Completeness holds necessarily.

The join just constructed has actual row exactly the union of the actual rows, since identity is a representative. For a given $X$ take the join $Y$ of the haecceities of its present tuples. This admitted family is defined by comprehension. Its join is coextensive with $X$, and every present tuple of $X$ belongs necessarily to $Y$. Any tester necessarily accepting each such tuple bounds every haecceity, so bounds $Y$. Thus $Y$ is weakly rigid. The proof works at every object.

## The failure at the root

For $a\in A_W$ let $p_a$ at $W$ be true just at the observations $\lambda$ with $\lambda(a)=1$. Its pin is $\{a\}$, enlarged by $*$ at $O$ if needed. Distinct indices give distinct propositions and every main arrow $f$ carries $p_a$ to $p_{f(a)}$.

At $E$ take the property whose main rows consist of all the $p_a$ for old indices in the target, and whose terminal rows are full. It is equivariant and empty-pinned. This property necessarily accepts every member of its current extension. Hence any inextensible coextension $Y$ is below it. In particular the row at the inclusion $i:E\to O$ contains only old $p_a$.

At $O$ use the tester with main row at $f$ excluding just $p_{f(*)}$, and full terminal rows. It is pinned by $*$ and necessarily accepts each old $p_a$ by injectivity. Weak inextensibility of the transport of $Y$ along $i$ therefore excludes $p_{m(*)}$ from $Y_{mi}$ for any injection $m:O\to E$. But $mi$ agrees on a countable pin of $Y$ with a permutation of $A$. That permutation preserves the actual extension of $Y$, so $Y_{mi}$ contains every $p_a$ at $E$. This contradiction proves the failure.

## Mathematical Possibilism

Every external countable set of tuples at $E$ is an admitted actual extension. Use the countable union of their pins, so the stabilizer fixes each tuple. Prescribe the set at the identity representative by the interpolation above, and empty rows on the other kinds and exits. In particular every countable graph on current entities is available.

The inexact ordinal benchmark $H$ contains at most three elements by the [singleton calculation](countable-bases-and-mathematical-possibilism.html). Indeed the three thresholds for well-ordered fields of size at least zero, one and two exhaust the successor iteration, since the third is impossible everywhere. Their finite list is closed under the limit clause too. A rigid family whose present members lie in the list necessarily agrees with the finite union of the corresponding haecceities by persistence and weak inextensibility. Its limit is therefore the strongest listed threshold present, or the zero threshold for the empty family.

An externally infinite carrier of an admitted Boolean algebra contains a countably infinite subset $Y$ in ZFC. That set is admitted and $H<Y$. Every admitted $Z\subseteq Y$ strictly smaller than $Y$ is externally finite, since an external bijection from $Y$ onto an infinite such $Z$ would be an admitted graph. For finite $Z$ take a finite subset of $Y$ coding all its subsets by their incidence table. This gives the power condition by current extensions, including every spelling of each subset. Thus $Y$ is power-closed. Any revised-small algebra is consequently finite, and every subset of its carrier is admitted.

For each $k$ the event of ending at one of $D_0,\ldots,D_{k-1}$ is an admitted scalar. It has exactly the $2^k$ subevents obtained by choosing subfamilies of those exits, since the arrow to each is unique. This interval represents every finite Boolean algebra with $k$ atoms, by a finite admitted isomorphism graph. The empty choice handles the trivial algebra. This proves Mathematical Possibilism at $E$.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 26 December 2026.
