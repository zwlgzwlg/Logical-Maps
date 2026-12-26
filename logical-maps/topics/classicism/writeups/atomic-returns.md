# A strongly atomic entrance to a retraction with a chain of shifts

Adapt the fixed-ultrafilter retraction in [the priority and retraction notes](ultrafilter-stack.html). The new site has a whole sequence of current rows before returning. A separate initial point sees those rows converge to the value reached at the return's next entrance.

## Three domains

Fix a free ultrafilter $U$ on $\omega$. Use $\omega$ individuals with identity transports at each of $r,s,Z$. At any relation type $\sigma_1\ldots\sigma_k t$ let $A_b$ be the product of the previously constructed argument domains at $b$, using a singleton at $t$. Define
$$
 D_r=\mathcal P(A_r)\times(\mathcal P(A_s)^\omega/U),\qquad
 D_s=\mathcal P(A_s)^\omega\times D_r.
$$
The ultrafilter compares whole extensions. At $r$ write $x=(E,[V_i])$ and at $s$ write $a=((A_n),x)$. Here $A_n$ denotes an extension, not an argument domain. Current extensions are $E$ and $A_0$ respectively. Use the following maps.

* At $s$, shift $L$ drops the first row and keeps $x$. Return $j$ gives $x$.
* From $r$, the virtual entrance $h_i$ gives $((V_i,V_i,\ldots),x)$, using a representative for each forecast, constant whenever possible. The individual $h_i$ need not preserve operations. Their aggregate modulo $U$ does. We have $jh_i=1$, $Lh_i=h_i$, and $jL=j$.

At the initial point $Z$ take any current extension over $A_Z$ and one $s$-value $a$ as above subject to
$$
 \text{for some }D,\quad [V_i]=[D,D,\ldots]\quad\text{and}\quad A_n=D\text{ for all sufficiently large }n .
$$
Write $\pi$ for projection to $a$. Under these conventions $L^n a=h_i j a$ for all large $n$ and all $i$.

## Term check

As in the fixed-ultrafilter retraction, one can evaluate terms directly at these three points. Current operations use ordinary truth, equality and full quantification, slicing an extension on application and taking the whole current table of a body on abstraction. For each compound term first compute its current extension rule at $r$ and $s$ from its proper subterms. At $r$ use its current rule and the forecast of its current $s$-rule applied to the parameters after $h_i$. At $s$ use the current rule on the parameters shifted by $L^n$ for row $n$ and give it the whole $r$-denotation on the returned parameters as return. Variables are supplied as given. These calculations give the prescribed rows also for variables. Use fixed individuals and top relations for constants.

Each term commutes with $j$ and $L$ exactly. It commutes with $h_i$ for $U$-almost all $i$ for each assignment. Indeed the $s$-rows after $h_i$ are constant by $Lh_i=h_i$, their row zero is the forecast by construction modulo $U$, and the return is the original denotation by $jh_i=1$. These are equalities of all extensions, including on fresh bound arguments. At $Z$ use the current rule and as projection the term on projected parameters at $s$. For a finite tuple, $L^n\pi$ agrees with $h_i j\pi$ simultaneously on the tuple for all sufficiently large $n$. Therefore the resulting $s$-rows are eventually the same extension as the constant forecast in the returned coordinate. This proves closure.

Substitution follows by induction using the transport comparisons for the substituted term. At a binder these concern only the free parameters, so there is no intersection over newly bound arguments. Beta holds by slicing the extension of the body at each transported assignment and eta by reassembling all sections. Current singletons witness equality. An H-equivalence gives identical abstract extensions at all the assignments used in these rows. This verifies C. Box is equality with top, and the Boolean order is coordinatewise with forecast comparisons modulo $U$.

## The scalar calculation

At $t$ a forecast is one bit $d$ modulo $U$. A scalar at $r$ is thus $(b,d)$ and at $s$ is $((u_n),b,d)$. At $Z$ add the initial bit with $u_n$ eventually $d$. The evaluations for a scalar and for its box can be read on the ordered positions
$$
 Z<0<1<\cdots < \{b,d\},
$$
where the last two positions see each other. At $Z$ the box tests the entire list. At row $n$ it tests all rows from $n$ on and both last bits. At either last bit it tests both last bits, using $jh_i=1$ and $Lh_i=h_i$. At $s$ omit $Z$, and at $r$ use only the last two positions. These box calculations follow immediately by testing whether the appropriate shifted entity equals top. Hence .3 holds for arbitrary scalars at each point. Closed sentences true at all three points are necessary at $Z$ by the term rules, giving necessary .3.

For each type take a well-order on each of the three domains and put the corresponding current order in every row at that kind. The forecast and the $s$-rows use the very same order, giving Modal Well-Ordering. Choosing least outputs row by row on serial extensions gives necessarily Modalized Relational Choice. All current subsets are represented. Frege finiteness agrees with ordinary current finiteness by the standard successor-orbit predicate, and both necessary Axioms of Infinity hold at $Z$ only if the corresponding carriers are infinite at all points. Here the individuals are infinite, but the proposition carrier at $r$ has four members.

## Strong atoms at $Z$

Any nonzero relation at $Z$ contains a singleton tuple on one of three kinds of coordinates, with every other extension empty.

1. A current singleton at $Z$.
2. A singleton at one finite row $n$ of its $s$-coordinate.
3. A current singleton at $r$, giving its $s$-coordinate zero rows and its return an empty forecast.

Indeed any occupied forecast repeats in the finite rows. All these singletons are admitted. The first dies on projection. The second becomes bottom or a one-row singleton on shifting and dies on return. The third is a singleton at $r$ with empty forecast and a singleton of the return factor at $s$ with every current row empty. Under further entrances and returns it keeps these same forms. Each listed form is a Boolean atom. Thus each original singleton is necessarily bottom or an atom, hence is strong. This gives Strong Atomicity at every relational type at $Z$.

## Two failures at $r$

If an inextensible $F=(\omega,[V_i])$ represents the universal individual predicate, then $h_i F$ is weakly inextensible at $s$ for $U$-almost every $i$. For any such $i$, test it by an $s$-predicate with every $s$-row full, current return extension $V_i$ at $r$, and full forecast there. Every member of $V_i$ necessarily passes since individuals stay fixed. Thus the returned extension $\omega$ is contained in $V_i$. It follows that $V_i=\omega$ almost everywhere. Now at $r$ test $F$ by the current full extension and forecast $i\mapsto\omega\setminus\{i\}$. Each individual necessarily passes but $F$ is not below this tester. This contradicts weak inextensibility at $r$ and proves failure of Inextensible Comprehension.

For the second failure put $p=(1,0)$ at $r$. Every true guard is possible after $h_i$ because it returns to a truth. Yet $p$ is false there. Thus $p$ is not ND-necessary. On the other hand it is two-hat necessary with witness $p$ itself. At $s$, $h_i p$ is false on every finite row. The true scalar supported at row zero alone becomes impossible after any positive shift or return. Hence no continuation can realize $h_i p$ while retaining possibility of that scalar. This is exactly the failure of $\Diamond_{\ne}(h_i p)$. At $r$ the consequent $p$ holds. Thus $\Box(\Diamond_{\ne}p\to p)$ at $r$. By the comparison theorem $p$ is 5-necessary.

Both failures at $r$ refute the corresponding necessary claims at $Z$, because the return of the projection computes their sentences at $r$.

### Atomic entrance to a chain of shifts

At r any nonzero forecast contains the class of one tuple singleton per occupied column, an atom by the ultrafilter. At s use a single finite row or a return atom. Together with Z this proves necessary Atomicity. Current-only extensions give weak inextensibility by T at each point because other coordinates are bottom. The true current singleton at r remains an atom of the return factor at s. At s and Z the identity singleton vanishes on any proper shift. This gives necessary Strong Actuality. The individuals are infinite and the scalar sort at r is finite.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.
