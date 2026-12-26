# Countable joins in a symmetric return forest

Use the [symmetric return forest](return-forest.html), changing just the order of the doublets and the meaning of stabilization. We want the intersection of any countable family of protection intervals at a point to contain a protection interval, while retaining the symmetries of the open ray above that point.

## The order

Take the underlying order $I$ of an ultrapower of the rationals by a nonprincipal ultrafilter on the positive integers. Every countable set has a strict upper bound. For a sequence of representatives, choose the $n$th coordinate larger than the first $n$ representatives at that coordinate. Likewise any countable family of positive elements has a strictly positive common lower bound. At each coordinate choose a smaller positive rational than each of the first $n$ positive entries there, ignoring nonpositive entries. For fixed $b$, the automorphisms fixing the initial segment through $b$ act transitively on the open ray above it. To send $x>b$ to $y>b$, keep the initial segment fixed and multiply distances above $b$ by $(y-b)/(x-b)$.

## The interpretation

Retain countable supports, the color flips and the protection condition of the symmetric forest. At each word $w$ require $x_{wi}=x_w$ as whole tables for all letters $i$ with first index above **some bound** in $I$. The bound can depend on $w$ and on $x$. Keep the positive layers and their broad trees unchanged. Use a single individual and top relational constants.

The verification of C carries over. In the argument for a term take an upper bound of the finitely many stabilization bounds at a word and intersect the finitely many protection intervals for its parameters. The equivariance argument still gives whole residual equality for an abstraction on all admitted arguments. Every countably supported current extension is available. Repeat it at the root until a letter at or below a bound strictly above its support occurs, then switch to bottom, taking the attached trees empty.

Each exact first lift of a root inextensible relation is inextensible. The root already tests every observation of the lift, using the actual attached tree as its forecast representative. The [positive-height tests](return-forest.html) still use only countably many supports. Their root data are top, so they obey every protection and stabilization condition. At the root choose a letter above a stabilization bound for the relation. The first lift has finite current field, and by weak inextensibility it entails the finite disjunction of its members' haecceities. Returning bounds the original field by a finite image. This gives necessary Finite Inextensibility.

## Countable joins and the failure of Transversal

Each countable list of entities has a common countable support, so its range is admitted. At any counting type the standard finite iterates form an admitted inductive field and exhaust the Frege numbers. Thus a field injecting into the numbers is externally at most countable. Take the union of its tables coordinate by coordinate. This has countable support, stabilizes above a common bound at each word, and satisfies protection by the common lower bound on countably many positive interval lengths. Inclusion at the root is coordinatewise inclusion on the exact data, so this union is the least upper bound.

Suppose there is a transversal for properties of propositions. Choose $b$ above its support. For $c>b$ let $q_c$ have just the bits $U(w,(b,0),\epsilon)$ where all first indices of $w$ exceed $c$. It is supported by $b,c$, stabilizes above $c$ and is protected at $b$ through $c$. The field of all these $q_c$ is supported by $b$. Its unique selected name $Z$ must be fixed by every order automorphism fixing the initial segment through $b$ and carrying the colors along unchanged. For some $j>b$ we have $Z_{(j,0)}=Z$. Carry $j$ into the protection interval of $Z$ at $b$. The resulting letter still fixes $Z$, so the flip at $b$ fixes $Z$ as well. This is impossible since the flip changes its current extension.
