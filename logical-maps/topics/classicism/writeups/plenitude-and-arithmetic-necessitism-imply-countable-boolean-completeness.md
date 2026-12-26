# Joins indexed by Frege numbers

Fix a counting type $\sigma$, and write $N,0,S$ for its Frege numbers,
zero and successor. Suppose a current family of relations of type
$\tau\ne e$ injects into $N$. The two types are independent.

## When the Peano conditions fail

Then $N$ itself is finite. Here is a direct internal proof.
By induction each $n\in N$ belongs to a finite $A\subseteq N$
containing zero and closed under successor except possibly at $n$,
with the following comparison property. For every $b\in N$ and
$B\subseteq N$ containing $0,b$ and closed under successor except
possibly at $b$, either $n\in B$ or $b\in A$.

Start with $\{0\}$. At the next step use $A\cup\{Sn\}$.
If $Sn\notin B$, either $n\notin B$ and the previous comparison
applies, or $n\in B$ and $b=n$. This proves the induction using
only finite adjunction.

If $Sn=0$, the field ending at $n$ is inductive. If $Sm=Sn$ for
distinct numbers, compare the two finite fields ending at $m,n$.
One contains the other endpoint, say $m$ belongs to the field ending
at $n$. It then contains $Sm=Sn$ and is inductive. Either way $N$
equals a finite field. The injecting family is finite by induction
deleting at most one preimage at a time. Its join exists by finite
disjunction, starting at bottom.

## When the Peano conditions hold

Plenitude gives [[plenitude-r-implies-distinctness-necessary-r|necessary
distinctness]] and hence [[distinctness-necessary-t-implies-modal-five|5]].
So the true Peano guard is necessarily possible. By
[Goodsell's Lemma 5](countable-boolean-completeness-implies-necessity-of-arithmetic.html)
possible Peano conditions imply the conditions themselves. That lemma
uses only induction and necessity of identity. Thus the guard holds
necessarily and Arithmetic Necessitism makes $N$ rigid.

Invert the injection, assigning bottom elsewhere on the entire input
type, including nonnumbers. This is a total single-valued current graph.
By Plenitude it has an operation $L$ returning the indicated relations
as whole objects. Put
$$
 J(\bar x)=\exists n\,(Nn\land L(n)(\bar x)).
$$
The tuple may be empty. Each original member entails $J$ by persistence
of its index and necessity of identity. If $U$ bounds the original
family, every original number necessarily satisfies $L(n)\le U$,
by 4 and the use of bottom in blank slots. Weak inextensibility of
$N$ makes this test hold of all numbers at every observation.
Consequently $J\le U$.

Only the two weak conditions on $N$ at the starting point are used
in the join argument.
