# Linearly ordered possibilities with and without scalar atoms

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

Use the [least-priority tables](homogeneous-priority-tables.html) with singleton individuals. The following three settings give a direct way of separating .3, scalar Atomicity and the implication from two-hat necessity to ND-necessity, including under Finite Weak Inextensibility. Words are chronological. Use top for relational constants.

## Arrows

Let H consist of an identity 1 and letters h(i,n), i a countable ordinal and n a natural number. In any nonempty product keep a letter of least i. Keep the last at a tie for the cofinite version and the first at a tie for the ultrafilter version.

1. Use cofinite H alone.
2. Use the full action on the bicyclic monoid, the later site of [An absorbing entrance](an-absorbing-entrance-to-the-bicyclic-monoid.html), now with fixed names.
3. Insert ultrafilter H into the bicyclic monoid. The relations are
$$
             pq=1,\qquad ph=p,\qquad hq=q \quad(h\in H).
$$
The normal forms are q^r h p^s with r,s nonnegative and h in H. These reductions are confluent. The H products associate and the only additional overlaps phh', hh'q and phq give the same reductions on both sides. The other settings are the special cases with no outer letters or with H trivial.

## Profile check

Take arbitrary current tuple sets in a raw extension table on these normal forms. For some countable ordinal bound, at every higher priority the entire row q^r h(i,n) p^s equals the row q^r p^s, uniformly in r,s,n. Tables agree if they agree on all bare words q^r p^s and, for each r,i, on a large set of columns **simultaneously for every s** at q^r h(i,n) p^s. Large means cofinite in 1 and a member of one fixed free ultrafilter in 3. No support group is needed. The types are formed recursively on the lower domains of classes. At a raw word take the residual by prefixing.

Here are the details ensuring the quotient works under binders.

* Prefixing preserves the cutoff, raised past the prefix priority if present. At any sufficiently high priority inserted in a suffix, cancellation either removes that letter, leaves it at the same priority or lets the old smaller priority win. In particular prefixing by h(i,n) above a table's cutoff leaves the raw table unchanged.
* Two equivalent representatives have equivalent residuals at each bare word. At each fixed r,i they have equivalent residuals at q^r h(i,n) p^s for a large set of n simultaneously for all s. Indeed on appending q^u k p^v, if u exceeds s the first H letter disappears and only the suffix one can matter. If u is smaller, only the original letter matters. For u=s use the H multiplication rule. When the prefix letter survives, the one original large set at r,i suffices for **all** final exponents. Otherwise the suffix comparison is already part of equivalence. This argument uses no countable intersection.
* For an abstraction at a raw word evaluate the body on the residual parameter classes and **all** arguments of the local domain. Use the corresponding section for application. The previous two facts give admission and independence of representatives by term induction. The raw residual identity for a composite term follows by concatenation, as in the reference proof. The formulas of C therefore hold with equality of classes, current extension at 1 and necessity as equality to top. Current singletons separate objects. Agreement on every assignment gives equality of the abstracts even on fresh arguments at every residual. These are quotient models, so no individual shift at a specified column is assumed well-defined on classes. Every pure sentence and every closed sentence with the fixed names has constant verdict.

## The common calculations

**.3.** In setting 1 every position at priority i reaches every position of priority at most i by appending that letter. Thus one witness to □P at i forces P on a large set at each such priority. There cannot be possible witnesses both to □P ∧ ¬Q and to □Q ∧ ¬P, by comparing priorities. Include the identity above all priorities.

In 2 and 3 order positions by the leading exponent r, with larger exponents later. For equal r put bare positions first and smaller priorities later. A □P witness forces P at all later levels. Indeed cancel its trailing p's with q's and then increase r, or at the same r append the desired lower priority. Trailing p's can then be prescribed arbitrarily. On the same priority the first letter wins, so P holds there at the witness column for every trailing exponent. Two positive witness sets at that level intersect by the ultrafilter, so the same comparison excludes opposite failures there as well. For bare positions with the same r the trailing exponent can be changed freely. This proves .3 throughout.

**Finite Weak Inextensibility in 1 and 3.** For an infinite current field pick distinct b_n in it. Choose k above the cutoffs of their representatives and of the field, and j above k. The test full except for omitting b_n on the words h(j,n) is necessary on every fixed tuple. A given representative can hit at most one omission. Equality of a residual with b_n forces equality after shifting again at h(k,m) for almost all m, and the lower k wins, while b_n is unchanged. Two hits would identify two distinct b_n. But the test does not bound the field at j. Standard Frege iterates exhaust the internal numbers by the available current inductive predicate, so external finite size is sufficient. This argument works for every tuple type throughout.

**Atoms.** In 1 every nonzero row has infinitely many occupied columns, with a nonzero current bit repeated high. Splitting these columns gives Atomlessness. In 3 a nonzero bare entry repeats at high priorities. Fix r,i with a large set of occupied columns. In each such column n keep one tuple at one occupied trailing exponent s(n) and set all other entries to zero. The exponent may depend on n. A subpart keeps the selected cells on a large set or omits them on a large set. Since comparison in each column is simultaneous over every exponent, the subpart equals the selection or zero. Setting 2 has singleton atoms directly.

## The two hat tests

In 1 every current truth holds on all columns above its cutoff. A current truth restricted to just that final segment, including the identity, can no longer be reached from below it. So every truth is ND-necessary.

In 2 and 3 let u say r=s=0, regardless of the H letter. Let T be false just at r=0, s=1. Then T is not ND-necessary. The bare move p violates it and q returns exactly to the identity, so every current truth is still possible there.

Nevertheless u witnesses two-hat necessity of T. At any offending move h p, including h=1, use u again as a fresh current truth in the test for ND-possibility. Any suffix reaching the original u must have leading exponent exactly 1 and trailing exponent 0. From such a suffix the new u cannot be reached, since the leading q cannot be removed. Thus the original u is not ND-possible there. The calculation holds for every column and therefore passes to the quotient.

In the full setting 2 Rigid Comprehension follows by exact images, and the identity singleton is a strong atom since every element has at most one right inverse. The one-individual benchmark and free current fields give Mathematical Possibilism and choice as usual.
