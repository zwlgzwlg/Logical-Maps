# New rigid parts after one step

Use the [returning family](growth-with-cyclic-and-priority-returns.html)
with a step $H:V\to S$ that drops a finite support requirement. Both
versions have a rigid field at $V$ gaining new rigid parts at $S$.
With a single exact entrance we get [Rigid Comprehension throughout](support-cycle.html).
Comparing entrance rows by a free ultrafilter instead gives the two
finite bounds at the root.

## Domains

At $W$ use a single individual. At $V,S$ use one common set $D$ consisting of a distinguished zero and countably many disjoint pairs. Use the full group of independent swaps in the pairs. Support means fixation by the pointwise stabilizer of finitely many pairs. The map $H$ is identity on individuals, the two returns $j$ are unique there, and entrances take the individual to zero.

Use a singleton index $I$ with its principal ultrafilter $U$, or the positive
integers with a free ultrafilter $U$. For argument tuples at the three
sites let $A,B,C$ be the power sets of the respective tuple domains.
Superscripts $0,*$ denote invariant and supported sets. Put
$$
D^W=A\times((B^0\times C^0)^I/U),\qquad
D^V=B^*\times C^*\times D^W,\qquad
D^S=C\times D^W .
$$
The group acts by relabeling the two ordinary extensions at $V$, and the ordinary extension at $S$, always fixing root data. Some elements at $S$ have no finite support. The action still permutes the entire domain there. Each element at $V$ is supported.

Read the first entry currently and the last root coordinate on return $j$ from either site. Put $H(P,Q,a)=(Q,a)$ and $h_n a=(P_n,Q_n,a)$ for a representative $(P_n,Q_n)$ of the germ of $a$ at $W$. Both returns commute with all permutations and $jH=j$, $jh_n=1$. The $h_n$-values are invariant. Constants can use zero or top.

Use the usual current term computation, and for the second extension at $V$ use the computation at $S$ on $H$ of the parameters. Use the $W$ result on returned parameters for each last entry. For the root germ at $n$ compute the two extensions at $V,S$ on $h_n,Hh_n$ of the parameters. Each abstraction uses **all** local bound arguments, including at $S$ the unsupported ones. The current rules are equivariant by induction, since quantification uses whole domains preserved by the action. Thus both ordinary entries computed at $V$ have finite support, contained in the combined parameter support, and the two entries in the root germ are invariant. The formulas commute with $H$ and return directly and with $h_n$ modulo $U$. The common set of good indices depends only on the finitely many parameters, not on the bound arguments. This gives substitution and the conversions as in the returning family. Current singletons exist at each kind, H equivalences agree in each coordinate, and C holds.

## Root signs

At $W$ any pair of distinct parameters stays distinct, since return recovers it even after $H$. Each possible proposition stays possible by the same return, giving modal 5. The pure current bit with empty germ is still a strong actual atom, having only its atom in the final coordinate on both proper steps. Both versions have Gallin comprehension and Functional Choice by
[the return calculation](paired-returns.html#what-the-root-recovers).
The two rows are independently invariant. In the free version use the
same calculation with the first row for omissions. The tag tester at
$V$ has both ordinary entries full, and the root tester omits a different
return fibre in the first entry only. This proves Finite Inextensibility
and Finite Weak Rigidity at $W$.

## Failure at the entrance

Let $Z$ at $W$ be the literal haecceity of the distinguished individual. At $V$ let $F=(D,D,Z)$. Then $HF=(D,Z)$. Both are rigid. Indeed at either site every individual persists as an instance, since $H$ is identity on individuals and they all return to zero. A tester necessarily accepting each current individual has every ordinary entry full and its root tag necessarily accepts zero, hence includes $Z$. This proves weak rigidity at both sites, and $Z$ itself is rigid, as required for the return.

At $S$ choose a subset $L$ containing exactly one point from each pair. It has no finite support. The predicate $Y=(L,Z)$ there is rigid and lies below $HF$. For persistence all members return to zero. An accepting tester contains $L$ currently and its root tag necessarily accepts zero by any one member of $L$. Thus it includes $Y$, and again the return tag is rigid. However $Y\notin H[D^V_{et}]$ since every such image has supported current extension.

Test the rigid power of $F$ at $V$ by the relation with full current extension, second extension $H[D^V_{et}]$, and top root tag. This is available since the displayed image is invariant. Every current predicate passes necessarily. But after $H$ the new rigid part $Y$ is rejected. Weak inextensibility of the power fails, so Rigid Power fails at $V$ and necessary Rigid Power fails at $W$. The same tester refutes Weakly Rigid Power.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.
