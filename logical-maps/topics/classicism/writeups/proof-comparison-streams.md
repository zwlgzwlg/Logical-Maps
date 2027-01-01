# Protecting Strong Atomicity at every height

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

**Theorem.** Even with Barcan at all types and necessary Strong Atomicity, Rigid Power does not imply necessary Rigid Power.

Use the [comparison tower](proof-linked-ultra.html). Its problem for this purpose is precise. Inside level two, the row reached by qp and qq is isolated and its singleton splits under q. We make every row subject to such a merger the limit of a sequence of separate rows. We must also compare every added sequence with its own limit, since otherwise arbitrary subfields might cease to lift at B.

Use natural individuals carried identically, zero and top as constants, and eventual agreement in place of ultrafilter agreement. Keep the S, V, T diagram of the tower. We describe all new arrows and all conditions on the extension tables. As before $D_0=T$.

**At $D_k$.** For $0\le r<k$ the arrows to $D_r$ have the following labels.
\[
 P,\quad Q,\quad (j,m)\quad(r\le j\le k-2,\ m=1,2,\ldots).
\]
The capital letters name the all-p and merged paths of the original proof. Chronological composition of nonidentity arrows retains the earlier label if the later one is P, and uses the later label otherwise. This is associative. For each available j the rows $(j,m)$ must eventually agree with Q as m increases. Impose this at each r separately. Thus Q is free at $k-1$ and is a prescribed limit at all lower levels.

**At B.** Use streams s indexed by eventually zero binary strings on the natural numbers starting at 0. Write $t_j(s)$ for the string keeping the first j bits, flipping bit j, and zero thereafter. For fixed s these strings are distinct from s and from one another. For $i<j$ we have $t_i(t_j(s))=t_i(s)$.

For each stream s and height k there are numbered arrows $d_{s,k,n}$ and a limit $d_{s,k,\infty}$ into $D_k$. Two limit arrows at height k are identical when the streams agree on bits $0,\ldots,k-2$, an empty requirement at heights 0 and 1. No numbered arrows are identified. Use the zero stream at height zero for the numbered exits through S, with the common limit reached through V. As in the tower keep the other V exits separate. Rows along each stream at each height agree eventually with the indicated limit.

After $d_{s,k,n}$ the arrows to $D_r$ act by
\[
 P\mapsto d_{s,r,n},\qquad Q\mapsto d_{s,r,\infty},\qquad
 (j,m)\mapsto d_{t_j(s),r,m}.
\]
Allow $n=\infty$ here. The formulas depend only on the indicated prefix for a limit arrow. They respect composition. In particular a further Q after $(j,m)$ has the required limit since the streams agree below j, and a further $(i,l)$ uses the identity for $t_i$ above.

**Admission and Barcan.** The restrictions are on current extensions at the specified arrows, on the full tuple domain of their destination. They imply agreement of *whole* transported parameters eventually in each comparison. At B, for fixed s and k, only the current and P entries of the value at $D_k$ can vary with n. These are finitely many rows. The same argument holds from $D_k$ along $(j,m)$ compared with Q, since subsequent non-P labels are independent of m. The comparison at S is immediate. This proves both that restriction is admitted and that evaluating a term, even on all fresh bound arguments, respects the constraints. Current rows are free and necessary agreement detects identity of tables as in the tower.

Every $D_k$ value lifts on a prescribed $d_{s,k,n}$ with n finite. At each lower r put its P row at the specified n of s and its Q row at the common limit for the prefix of s. Put its $(j,m)$ rows on streams $t_j(s)$ at height r. These prescriptions are disjoint, and each specified sequence converges to the correct limit because $j\ge r$. Fill remaining limits arbitrarily and remaining numbered positions by their own limits. Do the same at height k with just the single current entry prescribed. The S constraint agrees with the zero-stream constraint. Conversely any S value lifts since it specifies only the zero stream at height zero, its limit, and other free rows. All other V rows lift individually. Limit occupations repeat on numbered rows. This proves Barcan at B.

**Atoms.** Every nonempty component contains a singleton confined to a free row, moving to a numbered row if necessary. Such a singleton is strong. In $D_k$ nonunique continuations of a fixed prefix to a fixed row can only target Q at a height at most $k-2$. Indeed after an earlier label, a continuation P may retain it, but a new pair label has a strictly lower first index than any earlier pair. Mergers at Q thus occur only at prescribed limits. From B, the possible numbered streams after a fixed prefix are s and the mutually distinct $t_j(s)$. A merger can again target only a limit. The S and V cases have no such merger. Thus Strong Atomicity holds necessarily.

**Power.** As before rigid fields at B have exact images on all free rows, by the single-omission test. Each limit row at height k is reached by $d_{s,k+1,1}$ and then the free Q row. At $D_k$ itself every nonfree Q row can likewise be reached by going first to the level just above it via P and then via Q. Thus exactness holds everywhere, including for rigid parts formed at intermediate sites.

For a rigid F at B, compare its extension at $d_{s,k+1,n}$ with the eventual value. All members at the limit have equal P and Q projections one step down. Hence for every sufficiently large n, $d_{s,k,n}$ and $d_{s,k,\infty}$ agree **simultaneously on F**. Every subset of F therefore has an admissible exact-image table, including on the zero stream through S. Pulling back any later rigid part of the image of F gives a lift, as in the tower. This gives Rigid Power. Its failure at S is unchanged.

**Remaining signs.** Singleton choices can be fixed at each limit and copied wherever the extension agrees with that limit, choosing freely at the exceptions. At B each numbered row belongs to only one stream. The resulting choices are admitted at every site. Current rows are full, the individual domain is infinite, the identity is isolated and a fixed well-order per site can be repeated. The scalar Barcan failure at $D_2$ remains, since Q still identifies its continuations. At S take the field of all the $x_n$ of the tower with n even. Their sets of images alternate between two bits and one bit. A weakly rigid copy must give exactly those images on numbered rows, impossible. The even single-exit scalar family has no least upper bound either, by separately excluding every odd exit. Thus local Rigid Comprehension fails by Barcan and the later Barcan failure, and neither Weak Rigid Comprehension nor scalar Boolean Completeness holds necessarily.
