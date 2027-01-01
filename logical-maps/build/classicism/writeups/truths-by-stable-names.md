# Two joins recover Actuality

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

**Theorem.** Scalar Atomicity, Intensional Choice for properties of propositions, and necessary Boolean Completeness at relational types imply necessary Actuality, hence necessary Weak Rigid Comprehension. For Actuality we use just two joins, the first on properties of scalar predicates, the second on binary relations between scalar predicates and scalars. Choice is local. No atom is assumed to stay an atom.

Suppose failure of Actuality is possible. Fix a scalar atom h entailing that failure. A name A has type tt. Use as original names all A empty off h and necessarily selecting exactly one **true** proposition whenever h holds, with no other instances. Distinct original names have to give different answers throughout h. If they agreed anywhere there, the atom h would entail their coextension, which holds off h anyway. They would be identical.

### The first join, at the source

Let D be the join of the haecceities of the original names. D is persistent. Indeed the property λA.□D(A) is an upper bound of those haecceities by 4 and necessary identity. Moreover every D-member necessarily is a name in the sense of the preceding paragraph, since that defining condition is boxed and so gives another upper bound.

Throughout h, distinct D-members stay distinct on h. In detail, put
```
L(A,B) = (A=B) ∨ □(h → A≠B).
```
For any two original names L holds necessarily, by the disjointness just proved. For each original A, the predicate L(A,–) bounds every contributing haecceity and hence D. Thus λA.∀B(D(B)→L(A,B)) bounds every contributing haecceity and hence D again. This proves the claim even for new members. This use of leastness is related to [the transversal argument](scalar-atom-joins-intensional-transversal.html).

At every h-visit every true proposition y has some name A in D with A(y). Otherwise, by atomhood at the source, h entails that some truth lacks such a name. Apply Intensional Choice to the request for a missed truth on h, unrestricted elsewhere. Intersect the resulting selector with h. This is an original name, so necessarily belongs to D, contradicting the request on h.

### The second join, at a visit where h holds

Take the local join E of the pair haecceities of **current** (A,y) such that D(A) and A(y). Fix such a pair. The relation
```
(B,z) ↦ (h ∧ B=A → z=y)
```
bounds every contributor. Indeed if the contributing name is A its current answer is y and that identity persists. Otherwise its name remains distinct from A on h by L. By leastness the bound applies to E. Thus at this visit E has no additional answers at any current D-member. It need not be a graph on other inputs.

Consequently the proposition
```
w = h ∧ ∀A y (D(A) ∧ E(A,y) → y)
```
is true. For any present truth y take its current name A given by coverage. Both D(A) and E(A,y) are necessary, the first by persistence and the second because the pair haecceity is below E. Thus w entails y. This is Actuality where h holds, a contradiction.

The distinction between the joins matters. A may select different truths at different visits. E necessarily records the particular answer it gave at the visit where the second join was formed.

Finally, at any site with Actuality and Boolean Completeness, join the haecceities of the current members of a relation. This join is weakly rigid by upper-boundedness and leastness. It adds no current member x, since for each current outsider x the test excluding x on the true atom is an upper bound. Applying this throughout gives the second conclusion.
