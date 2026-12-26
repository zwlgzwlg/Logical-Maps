# Choosing representatives without changing the reals

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 26 December 2026.

**Necessary propositional Boolean Completeness and necessary distinctness at all types do not imply Necessity of Second-Order Analysis.** Both Analytic Necessitism and its second-order version also fail in the same model. The analytical sentence is simple. Does eventual equality of binary sequences have a transversal?

The Boolean-valued interpretation is Bacon's with an actual atom, as in [[boolean-valued-collapse-without-new-reals]]. The ground in which we take its full type hierarchy is a symmetric model of ZF. The key point is that adjoining a simultaneous choice of representatives preserves the **whole regular open algebra**, even for families available only after adjoining that choice.

## Two collections of names

Start over a ZFC ground. Add a countable family of mutually Cohen generic binary sequences $x_i$ by finite conditions on $\omega\times\omega$. Use two symmetric submodels of the same extension.

* In $V$ use permutations of the indices and finite supports.
* In $W$ allow in addition independent finite bit flips within each index. The stabilizer of a finite support fixes its indices and does not flip bits on them.

Use hereditarily symmetric names throughout. Thus $W\subseteq V$. For $i\in\omega$ let $C_i$ be the eventual-equality class of $x_i$. The classes are pairwise disjoint by density. Their unordered family $C$ belongs to $W$, as does every $x_i$ individually. A simultaneous list of the $x_i$ is not required.

Both models have exactly the reals from the finite-coordinate extensions. For a real name supported by $S$, two conditions deciding a bit oppositely cannot agree on their common coordinates in $S$. Otherwise a permutation fixing $S$ places the other coordinates of one condition away from the other, making them compatible. Thus the generic on $S$ suffices. Conversely every finite tuple is available even in $W$, with every ground name on those coordinates.

There is no transversal for eventual equality in $W$. Take a supported name for one and a condition forcing the assertion on the classes in $C$. Choose $i$ off the support and the condition. Strengthen to decide the representative of $C_i$ as a specified finite flip of $x_i$. Flipping one still unmentioned bit of $x_i$ fixes the stronger condition, the name of the transversal and the class, but changes the forced representative. These are actions on **names and conditions**. No permutation of an already evaluated transitive universe is being used.

## The forcing and its completion

In $W$ take $P$ to consist of finite partial sections of the family $C$, ordered by extension. The section $C_i\mapsto x_i$ gives a $P$-generic filter $H$ over $W$ in $V$. Indeed if a Cohen condition forced that a supported dense subset of $P$ missed this filter, include the condition's indices in the support $S$. Start with the canonical choices on $S$ and strengthen the Cohen condition to specify a finite extension in the dense set, listing indices and finite flips. Undo the specified flips off $S$. This fixes the dense-set name and the original condition, and the transformed stronger condition now witnesses a hit. All assertions of density here are bounded over the same $P$.

Every $p\in P$ lies in a generic giving this same extension $W[H]$: modify the section by the finitely many bit flips requested by $p$. These are automorphisms of $P$ in $W$. In particular $W\subseteq W[H]\subseteq V$, with no change of reals.

We claim
$$
\mathrm{RO}(P)^W=\mathrm{RO}(P)^V.
$$
Use regular downsets. In particular this algebra is atomless. Extend any finite section at an unassigned class, where two different representatives give incompatible extensions. Such a class exists since there are infinitely many classes. Regularity is absolute since it says that $p$ belongs exactly when the downset is dense below $p$. Let $b$ be such a downset in $V$ and take a finite permutation support $S$ of its name. For $p\in b$, let $p|S$ keep just the classes indexed by $S$. If $p|S\notin b$, some $q$ extending $p|S$ has no extension in $b$.

Name these two finite conditions by their indices and finite flips. Take a single Cohen condition forcing both assertions. Move its indices and those of $q$ off the indices of the original condition and of $p$, outside $S$, by a permutation fixing $S$. The two Cohen conditions are compatible. Together they force $p\in b$ and the moved $q$ to have no extension in $b$, though the two partial sections are compatible. This is impossible. Consequently membership in $b$ depends only on restriction to $S$.

The partial sections on $S$ have an enumeration in $W$ using finitely many $x_i$ and the finite flips. The restriction of $b$ to them is coded by a real, hence belongs to $W$. The restriction test recovers $b$ in $W$, proving the claim. Thus for any family in $W[H]$ of elements of the ground algebra, regularize its union in $V$. The result is in $W$ and is the required join. This step does not assume that arbitrary forcing preserves ground completeness.

## A transversal in the extension

Fix once in the ground well-ordered lists of all nice names for reals on each finite number of Cohen coordinates. In $W[H]$ we can evaluate them on any finite stock of chosen generators, sorted lexicographically. Every real has a unique least such stock. In fact stocks can be intersected. Over the common coordinates, the two remaining finite families are mutually generic. Below a rectangle forcing the two names equal, neither side can leave a bit undecided, since two opposite decisions would both be compatible with one decision on the other side. The common real therefore belongs to the extension on the intersection. Minimal finite size gives the least stock.

Finite bit changes leave this stock unchanged. For each real take, on that stock, the value of the first ground name whose evaluation is eventually equal to it. This yields one transversal in $W[H]$. Only the finite stocks are sorted, never the entire family of generators.

## Reading the two analytical sentences

Apply the [preservation argument for full Boolean-valued models](preserving-regular-opens.html).
The ground reals cannot be well-ordered, since least elements would give a transversal.

At type $t$ there are enough fixed labels for numbers and reals. Fix one $x_i$ in $W$. Specifying different choices on $C_i$ gives countably many disjoint nonzero cylinders. Subjoins, with separate tags, label all reals and numbers. The shared argument now applies at $t$.

The sentence asserting that there is a unary relation on the reals meeting each eventual-equality class exactly once is a second-order analytical sentence. Eventual equality uses only agreement of membership above a number. Its opposite readings on this same structure refute Necessity of Second-Order Analysis.

The continuum hypothesis does not distinguish these readings. In both, the union of the classes in $C$ is an uncountable set of reals strictly smaller than the reals. Even in $V$, no well-ordered list of its elements can meet infinitely many classes. Indeed, a name for the list has a finite support. If a condition forces the entry at a specified ordinal to lie in a class off that support, interchange its index with a fresh one. The transformed condition is compatible and forces the same entry to lie in the disjoint fresh class. Thus the union cannot inject into the natural numbers, by listing in index order. Nor can it contain a copy of the reals, since the ground already supplies a well-ordered uncountable subfamily of reals, whereas finitely many classes are countable. These obstructions also apply in $W$ and $W[H]$.

## A choice of individuals giving both further failures

Let $\kappa$ be a ground ordinal indexing the lists of nice names, with arities distinguished. Use
$$
D_e=\omega\sqcup([C]^{<\omega}\times\kappa).
$$
In $W[H]$ the least stock and the first name **for the real itself** inject the reals into the second summand, recording the stock by its classes. With the first summand for numbers this gives a real structure at $e$, realized by Boolean membership values as above.

In $W$ there is no injection of the reals into $D_e$. Off the finite support of a proposed injection and of an initial condition choose $i$. Strengthen to specify the output on $x_i$ by a number or by a finite list of classes and a ground ordinal. Flipping an unused bit at $i$ fixes that output, the condition and the injection name, but changes the input. This contradicts injectivity. A ground real structure would give such an injection, since all current subsets are available, induction makes its numbers standard and every subset of them has a unique real. Thus a real structure is possible but none exists at the atom, refuting both analytical necessitism schemas.

All the symmetric-model calculations can be made in a Cohen forcing interpretation over ZFC. The atom gives a set-coded typed Henkin countermodel there. Equivalently, take a countable collapse of a sufficiently large reflected ground fragment containing the finite-type constructions and name lists, with generics over that collapse. Power sets, names, and regular open completions throughout are internal to the indicated models. No transitive model of all ZFC or large cardinal is assumed.
