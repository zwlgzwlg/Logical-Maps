# A cycle with changing support requirements

The [new rigid parts](new-rigid-parts.html) construction has an even simpler version when we want Rigid Comprehension instead of finite bounds. Use just one entrance and an exact return. This gives a second failure of the transfer of choice in the [recurrent Cantor model](recurrent-cantor-retraction.html), this time with Atomicity at the root.

## Three sites

Use [the cycle of pairs](new-rigid-parts.html#domains) on a singleton
index. In the notation there write $i$ for the exact entrance, $j$ for
the return from $S$, and $r=jH$, $l=Hi$. Since the entrance comparison
is now literal, the root domain and maps simplify to
$$
 W_\tau=A\times B^0\times C^0,\qquad
 i(a,b,c)=(b,c,(a,b,c)),\qquad H(u,v,x)=(v,x),\qquad j(w,x)=x.
$$
Every completed circuit from $W$ is identity. This is the only version
in which we use the following direct images at the entrance.

## Comprehension and choice

For any current extension at the indicated site use, respectively,
$$
 a(P)=(P,i[P],l[P]),\qquad
 (U,H[U],a(r[U])),\qquad
 (T,a(j[T])).
$$
Each is admissible by equivariance and the support conditions. It has exactly the direct image of its field along every path. This gives persistence. At every destination a test necessarily accepting each member there covers all subsequent direct images, giving weak inextensibility there. Thus the copies are rigid throughout. Gallin comprehension and Functional Choice
at $W$ follow by [return](paired-returns.html#what-the-root-recovers).

Atomicity holds at $W$ at all relational types. In a nonempty coordinate take a singleton in the first row or one whole orbit in either other row, with the remaining entries empty. The individuals are infinite at $S$ by full current extensions and the ordinary finite iterates, while there is only one at $W$.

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

Apply [the common test](new-rigid-parts.html#failure-at-the-entrance)
to the exact-image copy of the entire individual domain at $V$. A
selector of the pairs supplies a rigid part at $S$ outside $H[V_{et}]$.
This refutes necessary Rigid Power at $W$.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026.

## Finite orbits in the middle

A version of the same cycle uses $G=\bigoplus_{n\in\mathbb N}\mathbb Z/2$ acting by the pair swaps. In the display for $V_\tau$, take the star to mean finite orbit under $G$. Invariance at $W$ and unrestricted current rows at $S$ are unchanged. This allows the argument to use only orbit sizes, with no need to locate a finite support for a given row.

More explicitly, attach a coefficient in $G$ to each path, adding coefficients on composition. The zero-coefficient rows determine every row by target equivariance. Impose the orbit requirement at the source and after every restriction to a subsequent site. These are precisely the displayed coordinates with the new meaning of the star. A path from $S$ to $V$ passes through $W$, so its image is fixed. All completed circuits from $W$ at coefficient zero are identities. To interpret arbitrary constants, index sites by paths from the designated root, take continuations as arrows and transport the given root denotations along the paths. This leaves all outgoing tests unchanged.

A finite tuple at $V$ has finite orbit, so evaluation on all arguments gives a row with finite orbit. Images under equivariant maps preserve this bound. The direct-image, root Functional Choice and root Atomicity arguments therefore apply without change.

For failure of Atomicity at $V$, put in the second row the orbit of a single predicate at $S$ selecting one member of each pair with empty return row and excluding zero. Keep the other rows empty. Every member of this orbit has infinite orbit. A nonempty second row of a part has finite orbit as a set, so cannot be a singleton. Two members differ on some individual. Restrict to those containing that individual. The individual itself has finite orbit, so this is again an admitted part, nonempty and proper.

Finite-orbit argument by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026.
