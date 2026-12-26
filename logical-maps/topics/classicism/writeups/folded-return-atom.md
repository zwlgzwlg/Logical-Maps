# An atom on a folded exit

This combines the cofinite entrance comparison of [Suppressing the entrance atoms](star-return-cofinite-marked.html) with an ordinary exit to a shift action which identifies all later shifts of that exit. The diagonal omission below adapts the retraction case of [Ultrafilter stack](ultrafilter-stack.html).

## The interpretation

Work in ZFC with three kinds of worlds R, S and K and evaluation at R. Individuals are the natural numbers throughout, with identity transports. For each relational type, including the scalar type, write $E_L$ for the powerset of the product of the argument domains at $L$. For no arguments this is a bit. At this type use the domains
$$
\begin{aligned}
D_R &= E_R\times ((E_S\times E_K)^\omega/{\sim}),\\
D_S &= E_S\times E_K\times D_R,\\
D_K &= E_K^\omega\times D_R.
\end{aligned}
$$
Here $\sim$ denotes eventual equality. In the quotient compare entire rows, with no fixed bound required across different pairs of values. The current extension at each kind is the first extension displayed, at time zero for K. Each coordinate is free. For a signature of any set size interpret individual constants by zero and relational constants by top at all three kinds.

At K the ordinary moves are left shifts by nonnegative integers, keeping the R coordinate. S has the ordinary identity and an exit u to K sending $(B,C,X)$ to $(\operatorname{const} C,X)$. Thus shifting after u still gives u. The returns j from S and K project to R, unchanged by preceding ordinary moves. For $X$ at R with representative $(A,(B_n,C_n)_{n\in\omega})$, its $n$th entrance to S reads $H_n X=(B_n,C_n,X)$, and the K entrance is $uH_n$. Both return exactly X. Read entrances with representatives, comparing modulo cofinite agreement. No single n is a map on the quotient.

For clarity, use the simultaneous current semantics at the three kinds. Application reads the current slice, abstraction tests all tuples in the local domains, and quantification uses the whole local type. For a relational output assemble the full values from these calculations as follows.

* At R take the current row and the two local current rows calculated on the assignments $H_n$ and $uH_n$ at each $n$.
* At S take the current row, the current K row on the u assignment and the whole R value on the j assignment.
* At K take the current rows on each shifted assignment and the whole R value on the j assignment.

These clauses are simultaneous by induction on terms. Current calculations need only already constructed values of the immediate subterms, including for every fresh local argument of an abstraction. For application one takes slices of the corresponding rows at the corresponding transported argument, keeping all subsequent ordinary coordinates. Equivalently this follows by transporting the two subterms. Variables reconstruct the given values. K shifts commute with evaluation by addition, u by constancy, j by projection. With the assembled representatives $H_n$ and $uH_n$ commute with evaluation since their return assignments are the original ones. Changing representatives only affects finitely many n for the finite tuple of free parameters, hence gives equality of whole rows eventually, including rows computed with fresh bound variables. These observations give substitution and the beta and eta equations. All local extensions are available, so classical H rules hold and singleton tests separate unequal values. H-equivalent bodies agree on every local tuple at every kind, hence give identical abstractions in all coordinates, as required for C.

In particular a scalar is necessary exactly when it equals top. At R this tests its current bit and both entrance bits cofinitely. At S it tests the ordinary current and u bits and top at the whole R coordinate, and at K every time and top at R. Necessary inclusion is consequently the product order at every type, modulo eventual inclusion of whole entrance rows at R. These tests allow fresh arguments at each tested kind.

## The separation

ND holds at R for every type. Two unequal values have unequal entrances at every index for every choice of representatives, since j recovers the two values. The only atoms at R at any relational type are singleton current extensions with zero entrance coordinate. Any nonempty entrance factor has infinitely many occupied indices, so splitting those indices into two infinite occupied parts gives a proper nonzero part. Each current singleton atom at R has, cofinitely, entrances with zero ordinary coordinates and just the original singleton atom in the R factor. Both at S and K this is an atom of the product order. It follows that every R atom is strong, and hence self, even at all relational types. The current bit gives Strong Actuality.

At S take the scalar $(0,1,0_R)$. It is an atom, solely in the u coordinate. At u it becomes $(\operatorname{const} 1,0_R)$, true at K and no longer an atom, since time zero can be separated from time one. Thus S fails both Atoms are self-atoms and Atoms are strong atoms already at t. The sentence expressing either property at $t$ fails at every S entrance from R. Consequently both necessary conclusions fail at R, both at t and in their all-types forms. The witness is supplied by a fresh quantifier at S.

## Other signs

At R Functional Choice holds. For any function $a\mapsto Y_a$ into a relational type, choose representatives of its outputs. Define an operation whose current slice at a is the current extension of $Y_a$. In entrance row n at S or K, on a first argument b use the corresponding n-th row of $Y_{j b}$. Applying the operation to a gives exactly $Y_a$ because both entrances return a. Now choose the function externally for any serial current relation. Gallin Extensional Comprehension holds at R too. Given a current extension A, use entrance extensions accepting a tuple b just if j b belongs to A. On each tuple the answer persists, as does its negation, since the return is unchanged along ordinary moves and recovers every root tuple after either entrance.

At every kind there is Modal Well-Ordering, by placing an external well-order of each local domain in each coordinate for that kind. Modalized Relational Choice and Intensional Choice likewise hold necessarily by choosing independently in the rows, ignoring any finite exceptional set for the R factor. Relational Choice, Transversal, Transversal Choice and weakly inextensible comprehension hold necessarily by current fullness, using for the latter a spelling with zero everywhere except the current extension. In particular at K only its time zero row is used. All types are infinite at all kinds and have unrestricted current predicates and graphs.

Apply the [first-entrance omission argument](return-series-forecasts.html#the-two-finite-bounds) with cofinite comparison. At R one may vary the S readings independently of the K readings. At S one may delete an original tuple solely at the current row of its R factor. Every S tuple has the same return after the exit and all K shifts. Thus both deletion tests are available and all unchanged components can be full. This proves Finite Weak Rigidity and Finite Inextensibility at R, since externally finite extensions are internally finite by finite adjunction. In contrast, infinite current-only extensions show that Finite Weak Inextensibility fails at R.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.
