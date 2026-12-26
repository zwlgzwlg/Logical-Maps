# Finite propositional entrances with unrestricted current extensions

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 26 December 2026.

In ZFC, **Mathematical Possibilism, Gallin Extensional Comprehension and ND** hold at a root where **necessary Axiom of Infinity at $t$ fails**. Any set-sized signature works. This changes the finite-label construction in [finite entrances and returns](finite-entrances-and-returns.html). Restrict only how an array depends on the label **at one fixed site**. No permutation support is required of a current extension. This allows the countable subfields needed by Mathematical Possibilism.

## Data and term check

Use a singleton individual everywhere, top relational names and a free ultrafilter $U$ on the positive integers. There is a root $R$ and one site $S_n$ per positive integer. The labels at $S_n$ are $0,\ldots,n-1$. At each relation type first form the root domain and then the site domains. Let $B,B_n$ be the products of the lower argument domains at $R,S_n$, with a singleton product at type $t$.

A root entity has an arbitrary current extension $X\subseteq B$ and an array $Y_{a,n}\subseteq B_n$ for $0\le a<n$. For some $k$ and every $n$ the entries for $k\le a<n$ must all be equal, as **entire extensions**. There is no uniformity in $n$. Identify records with the same $X$ and, for each fixed $a$, equal entries for $U$-almost all $n>a$. Say an entity has bound $k$ if some representative works with that $k$.

At $S_n$ take an arbitrary extension on $B_n$ and a whole root entity of bound $n$ as return. Write $J_n$ for return. Given a representative of $x$ with bound $k$, its entrance image at $(a,n)$, for $n\ge k$ and $a<n$, is
$$
 H_{a,n}x=(Y_{a,n},x).
$$
For every fixed label, changing representatives preserves images on a large set of $n$. Return recovers $x$ exactly where defined. Every formula uses only finitely many parameters, so the common bound and the finitely many required intersections are available.

For clarity, compute an abstract at $R$ by its current extension and, at $(a,n)$, its extension at $S_n$ on the entrance images of the parameters with all fresh arguments allowed. Below the common bound use empty rows. For fixed $n$ the parameter images are **identical** for all labels at or above the bound, including their return coordinates. Hence the resulting rows are identical there. This proves in particular that evaluation on parameters of bound $k$ has bound $k$, by choosing representatives with that bound. At $S_n$ compute the local extension and the root abstract on returned parameters. That return is allowed by the bound just proved. The induction computes the root case first from local evaluations of subterms. Application uses sections at corresponding images of the supplied arguments. Local Boolean operations, identity of whole entities and quantifiers have the ordinary current clauses.

Return commutes with every term by the projection clause. For each label the entrance does so on a large set of $n$, by equality of the local rows and recovery of the parameters on return. The agreement for an abstract is uniform in its bound variables because equality of the parameters holds before testing any fresh argument. These facts give substitution and the section calculations for beta and eta. Current singleton tests are available at every sort. H-equivalent matrices have identical rows at every assignment, including the returned root computation, so their abstracts agree. This is C by the direct term argument of [the one-ultrafilter retraction](ultrafilter-stack.html). Necessity tests current truth and, for each label, truth at almost all entrances there. At $S_n$ it tests current truth and root necessity on return.

## Verdicts

ND follows by recovery. For Gallin keep a current extension $X$ and use $J_n^{-1}X$ at every entrance of size $n$. This array has bound zero. Each fixed root tuple keeps its membership bit at every sufficiently large entrance, and each arbitrary site tuple has the bit of its return, which in turn persists at the root. This applies to both signs, giving persistence of the relation and its pointwise complement.

A root scalar consists exactly of a bit and a finite or cofinite set of labels, ordered coordinatewise. Indeed each label has a single ultrafilter bit and all labels at or above a bound have the same bit. Conversely every such choice is realized by rows constant in $n$ where defined. A return scalar of bound $n$ is determined by its root bit, $n$ label bits and one remaining bit. Thus $S_n$ has only finitely many propositions. Its current extensions are unrestricted, so a standard numeral counts its propositions. This refutes necessary Axiom of Infinity at $t$.

For Mathematical Possibilism use the [bounded individual calculation](priority-exits.html). The three thresholds for well-orderhood, nonempty well-orderhood and impossibility contain the inexact ordinal benchmark. Successor preserves that list on the singleton individual. A rigid family taken from the list is the finite disjunction of the haecceities of its current members, by persistence for the lower bound and weak inextensibility for the upper, so its limit stays on the list too. The list is admitted as an inductive field. Every infinite carrier at the root has a countably infinite subfield exceeding this finite benchmark and power-closed on strictly smaller subsets. All current subsets and coding graphs are available, and powers of finite subsets fit into finite subsets. Hence every small complete Boolean algebra is finite. With $d$ atoms use the interval below the scalar with root bit zero and precisely the first $d$ labels. This interval is the full $d$-atom algebra, also covering the trivial case. Its isomorphism graph is admitted.

This setting fails Plenitude. Write $p_i$ for the scalar marking just label $i$. As inputs $x_i$ take the properties with root extension $\{p_i\}$ and empty entrance arrays. Representing the current function sending these inputs to $p_i$, defaulting to bottom, would require an operation of some bound $k$. For $i\ge k$, the images of the single input $x_i$ are the same at labels $i$ and $i+1$ for all $n>i+1$, as are the entire operation rows. The output cannot have different ultrafilter bits at the two labels.


## Atoms at every relation type

Put D equal to the ultraproduct of the full power sets of the tuple domains at the sites. At the root the order at any relation type is the product of the full power set on the current tuples and the eventually constant sequences in D. Each label gives one coordinate in D, since the finitely many missing sites can be ignored. Conversely, for an eventually constant sequence use representatives for the finitely many exceptional entries and repeat one representative for the tail. Comparison is coordinatewise by the necessity clause. The bound-n part of this order is the product of the current power set and n+1 copies of D, the last copy standing for the entire common tail.

D is atomic. In a nonzero entry choose one tuple at each site with nonempty extension and the empty set elsewhere, using singletons at the chosen sites. A subentry is equal to this one or to zero by the ultrafilter. At the root any nonzero entry has a current atom or one such atom on a single label, empty elsewhere. At a site of size n take the product of its full current power set with the bound-n part of the root order, so it too is atomic. This gives necessary Atomicity at all relation types in the very model refuting Plenitude.
