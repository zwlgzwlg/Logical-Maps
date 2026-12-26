# A cycle with changing support requirements

The [new rigid parts](new-rigid-parts.html) construction has an even simpler version when we want Rigid Comprehension instead of finite bounds. Use just one entrance and an exact return. This gives a second failure of the transfer of choice in the [recurrent Cantor model](recurrent-cantor-retraction.html), this time with Atomicity at the root.

## Three sites

Take paths around $W\xrightarrow{i}V\xrightarrow{H}S\xrightarrow{j}W$. There is a single individual at $W$. At $V$ and $S$ take the same set consisting of a distinguished point $0$ and countably many disjoint pairs. The entrance selects $0$, $H$ is identity on individuals and $j$ is the unique return. Use the group of independent swaps within the pairs. A supported set is one fixed by all swaps outside a finite set of pairs. Interpret names by $0$ (or the single individual) and by top for relational names.

At a relational type $\tau$ write $A,B,C$ for the power sets of the products of the lower argument domains at the three sites. The empty product is a singleton. Superscripts $0,*$ mean invariant and supported, respectively. Take
$$
 W_\tau=A\times B^0\times C^0,\qquad
 S_\tau=C\times W_\tau,\qquad
 V_\tau=B^*\times C^*\times W_\tau .
$$
The first coordinate gives the current extension. The group acts by relabeling the $B,C$ entries, fixing $W_\tau$ pointwise. Set
$$
 i(a,b,c)=(b,c,(a,b,c)),\qquad H(u,v,x)=(v,x),\qquad j(w,x)=x .
$$
In particular $jHi=1$. Write $r=jH$ and $l=Hi$. At all types the maps commute with the group action.

At each path evaluate an abstract on all target arguments with the parameters carried along that path. The listed coordinates suffice since each completed circuit from $W$ is identity. Once back at $W$, all subsequent rows are those of the returned value. Equivariance of evaluation follows inductively, since applications take sections, quantifiers range over entire permuted domains and the maps along the arrows commute with the group. Hence parameters coming from $W$ give invariant rows at both later sites. Parameters at $V$ have a common finite support and give supported rows there and at $S$, even for binders ranging over unsupported arguments at $S$. There is no restriction on the first row at $S$. These clauses commute with path concatenation, giving substitution and the conversions. Equality of extensions along all paths is exactly equality of records, which verifies Logical Equivalence.

## Comprehension and choice

For any current extension at the indicated site use, respectively,
$$
 a(P)=(P,i[P],l[P]),\qquad
 (U,H[U],a(r[U])),\qquad
 (T,a(j[T])).
$$
Each is admissible by equivariance and the support conditions. It has exactly the direct image of its field along every path. This gives persistence. At every destination a test necessarily accepting each member there covers all subsequent direct images, giving weak inextensibility there. Thus the copies are rigid throughout. For Gallin comprehension at $W$ use $(P,r^{-1}[P],j^{-1}[P])$. Membership is constant along all paths from each site since the ultimate return to $W$ is unchanged.

At $W$ choose outputs $(P_x,Q_x,R_x)$ for all inputs $x$ of any current serial relation with relational outputs. A single operation with sections $P_x$ at $x$, $Q_x$ at $ix$ and $R_x$ at $lx$, otherwise empty, realizes these outputs. The latter two rows are invariant because the displayed inputs there are individually fixed and their prescribed sections are invariant. There is no clash since both maps have left inverses. This gives Functional Choice. Atomicity holds at $W$ at all relational types. In a nonempty coordinate take a singleton in the first row or one whole orbit in either other row, with the remaining entries empty. The individuals are infinite at $S$ by full current extensions and the ordinary finite iterates, while there is only one at $W$.

At $V$ ask each predicate of individuals with exactly two current members for one of its members, using $0$ on all other inputs. The invariant current relation is available with the remaining rows empty. Any selecting relation would have a current extension supported by finitely many pairs. Take a pair outside those supports and the input predicate with that pair as its first row and all other rows empty. Its swap fixes the predicate and moves either answer. This refutes necessary Relational Choice at $W$.

## Atomicity can also be lost

At $V$ take empty current and return entries and, in the second row, the field of all
predicates at $S$ that choose one point from each pair, exclude zero, and have bottom
return coordinate. This field is invariant. For any nonzero part, its nonempty second
row is fixed by swaps outside finitely many pairs. Choose one pair outside this support.
Swapping it shows that some members select its first point and others its second.
Restricting the field to those selecting the first point costs just this one extra
pair in the support. This gives a nonzero proper part. Hence Atomicity fails at $V$.

## Power

At $V$ take the exact-image copy $F$ of the entire individual domain. At $S$ take the exact-image copy $Y$ of a set containing just one point of each pair. It is rigid and entails $HF$, since the set is included now and both fields return to the singleton. Yet $Y$ cannot lie in $H[V_{et}]$, since its first row has no finite support. The test at $V$ with full first row, second row $H[V_{et}]$ and top return coordinate is admitted by invariance. Every current predicate necessarily passes it. The image of the rigid power contains $Y$, which fails it. Hence the power is not even weakly inextensible at $V$. This refutes necessary Rigid Power at $W$.

OpenAI Codex, prompted by Daniel Kodsi, 25 December 2026.
