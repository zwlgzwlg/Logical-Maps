# A single tree with exact entrances and a return

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

**Claim.** In C, Weak Rigid Comprehension, necessary Finite Inextensibility, necessary Actuality and necessary Infinity at both $e,t$ permit either of the following.

1. Every atom is strong, at all relational types, yet scalar Atomicity fails.
2. Scalar Atomicity holds necessarily, yet relational Atomicity fails.

Use the public [exact forest](return-forest.html) with **one** tree. Every entrance returns by projection to the original root value. This makes direct images available at the root. At the first child a different feature matters. Its own subsequent entrances are compared only on large sets, so no infinite current field there can be inextensible. The root must respect this bound on return.

## One construction

Force over ZFC with countable partial binary functions on $\omega_1\times\omega_1$, ordered by extension. This is atomless and countably closed. Fix a free ground ultrafilter $U$ on the naturals. It remains an ultrafilter since there are no new reals. In case 1 use the trivial symmetry group. In case 2 permute the first coordinate arbitrarily. Only **root names** are required to be invariant, up to forced equality. At positive stages use the full forcing extension. As usual, work with bounded names for each set-sized domain.

Individuals are $\omega_1$ everywhere, unchanged. Use zero and top for the respective constants. At a relation type a row is a set of argument tuples at the indicated site. All rows refer only to types already built.

* At the ground root $R$ take one arbitrary current row and an invariant name for the whole sequence of rows at all finite numerical words $w$, including the empty word. These are **exact** rows in the extension, at heights $1+|w|$. Identify names by forced equality. A proposition thus has a current bit and one Boolean value per word.
* In the extension, a positive-height value consists of a current row, a parent value and a forecast. At height one the parent is a member of the **checked ground root domain**. At larger heights it is a value of the preceding height. A forecast gives a row at every nonempty numerical word at the corresponding additional height. Identify forecasts agreeing as whole rows on a broad tree. Such a tree contains the empty word, is prefix closed and retains $U$-many children of each node.

At each type this defines the ground root domain first, and then the extension domains in order of height. For $x$ at the root its entrance $h_w x$ has the row at $w$ and the class of the forecast supplied by all strict descendants of $w$. Its parent is $h_v x$ for the immediate prefix $v$, or $x$ itself when $w$ is empty. Write $j$ for the parent projection. At a positive point read the parent and all its observations, and descend by the chosen forecast, adding one layer per letter, always keeping the preceding value as parent. Descended values agree on a broad tree under any change of representatives, since the subtree at a retained node is broad. In particular returning from any immediate child restores its parent exactly.

## Why C holds

Use the exact-forest computation on this one tree. The parent coordinate at height one uses the ground term on the projected ground arguments, with the whole ground domain in a ground quantifier. In particular ground term functions are held fixed as check parameters in the extension. At positive heights use all extension tuples in current clauses, also when computing a root name.

Explicitly, a root term has its ordinary ground current row and, for each $w$, the name for the current clause on the parameters $h_w x$ in the extension. At a positive site use the current clause, the term on the parents for the parent component, and current clauses at the descendants for the forecast. These rules recurse on terms and, for the same term's parent, on height. For an abstraction use each local bound tuple in the current clause, and for application take the corresponding slice. The output names are invariant by equivariance of forcing, since the free parameter names are invariant, the ground term functions are checked and the extension domains use all local values. Changing representatives preserves whole forecast rows on a common broad tree for the finitely many parameters, independently of the bound tuple.

Commutation with $j$ follows by construction. Commutation with each exact $h_w$ holds by induction on word length for the parent component, and by using the actual descendant rows as forecast representatives for the other components. Further descent commutes on broad trees by the subtree rule. This gives substitution and beta, with eta by taking all slices. Current singleton tests exist everywhere. Classical current clauses validate H, and H-equivalent bodies agree at all local tuples, thus also in all exact and quotient data. This yields Logical Equivalence and C. In particular a root box tests the current bit and forced truth at every exact word. At positive height test the current bit, the parent box and the forecast on a broad tree. These tests are simply equality with top.

## Common bounds

Given an arbitrary current root field $D$, give its copy the exact rows $h_w[D]$ in the extension. The image of the ground set has an invariant name since each individual entrance has one. Each member persists by the definition of these rows. Any tester necessarily accepting each member covers them. Indeed the individual forced memberships for all ground members imply forced coverage of the entire image, even for a name whose preimage varies by condition. This is Weak Rigid Comprehension. A current-only bit witnesses Actuality at every height, including zero.

At any positive height an inextensible field is weakly inextensible at $U$-many immediate children. Each such child row projects onto at least the current field. Otherwise a tester full except for omitting a missed tuple at the parent's current row necessarily accepts each child member but fails inclusion. If the current field is infinite, select at these children tuples with pairwise distinct projections. The parent tester full except for omitting those tuples at their respective immediate children necessarily accepts each fixed tuple, since at most one first letter must be discarded. Yet inclusion fails on a large set. Thus the field is finite. A root inextensible field is inextensible at the empty-word entrance by persistence. Its finite row must project onto the current root field by the same omitted-tuple test, now with a ground root tester full except for one current omission. Thus the root field too is finite. This proves necessary Finite Inextensibility.

There are infinitely many propositions by the individual exact word bits and by keeping them as parents. Current powersets are unrestricted, so the Frege counts agree with ordinary finiteness throughout, by induction on the set of ordinary successor iterates.

## Atoms

In case 1 any nonzero part of an exact word row can be split by cutting a condition forcing an occurrence into two incompatible nonzero parts. Thus only current singletons with empty word data are atoms. At any exact observation such a value has just this singleton in its bottom parent component. It is still an atom by the product order. Hence each root atom is strong. A single occupied word bit with empty current bit refutes scalar Atomicity.

In case 2 every invariant bit at a word is decided by homogeneity, since two countable conditions can be moved apart. Thus the root scalar algebra is a full powerset. At positive heights the additional scalar layer is atomic by [the ultrafilter stack](ultrafilter-stack.html#atomicity). Indeed if a layer had no atom below it, the current bit would be empty and $U$-many child layers would have no atom below them, since atoms on a large set assemble into an atom by ultrafilter dichotomy. Recursion would give an empty broad tree of rows, hence zero. The checked root factor stays atomic, so finite products give necessary scalar Atomicity.

Let $X_i$ be the generic subsets of $\omega_1$. At the root occupy just the empty word with the field of unary individual predicates whose current extension is one of the $X_i$. The field has an invariant name and is forced nonempty. Every nonzero admitted part has invariant forced nonemptiness there. If no membership test at a ground ordinal splits this part, then at every ordinal it uniformly decides the corresponding bit of every member. Those decisions prescribe one ground subset of $\omega_1$. But each coordinate is forced different from every given ground subset by deciding a fresh bit. Thus each nonzero part splits, refuting relational Atomicity.
