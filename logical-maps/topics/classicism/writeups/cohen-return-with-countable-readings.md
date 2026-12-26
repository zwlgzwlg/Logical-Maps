# Reading new lists on return from a Cohen extension

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 26 December 2026.

**Functional Choice and necessary Countable Boolean Completeness at all
relational types do not imply Necessity of Analysis.** Use the
[principal entrance with lifted operations](principal-entrances-with-lifted-returns.html)
with one Cohen real and all second-row names. The key is that a return
value can depend on the real.

## A filter on ground sets

Use $V=L$ and one Cohen real $x$ in Cantor space $I$. Write $I_0$ for the ground set of reals in this space. In $V[x]$ call a ground $A\subseteq I_0$ large if for some finite initial string $s$ of $x$, in the ground $A$ is comeager in the cylinder $[s]$. We do not assume $A$ Baire measurable. This is a proper filter on the ground algebra.

**For a ground sequence $(A_n)$, if all its terms are large then their intersection is large.** In the ground let $U_n$ be the union of all basic cylinders on which $A_n$ is comeager. It is comeager relative to $U_n$ by countability of the basis. The generic belongs to the open set coded by each $U_n$. Some one condition $s$ in the generic forces this simultaneous statement. Thus every $U_n$ is dense in $[s]$. The intersection of the $A_n$ is comeager there.

For a nonempty ground set $Y$ let $D_x(Y)$ consist of the ground functions $I_0\to Y$ modulo agreement on a large set. Ground finitary operations lift pointwise. Constants give an injection $\delta:Y\to D_x(Y)$.

**Packing.** Every sequence of elements of $D_x(Y)$ in $V[x]$ is represented coordinatewise by one ground map $f:I_0\to Y^\omega$. Indeed choose representatives $g_n$ in the extension. These are individual ground objects. Use a ground forcing name for the sequence and a condition forcing all its terms into the ground set of possible representatives. For each $n$ take a maximal antichain below the condition deciding the $n$th representative. On a cylinder deciding $g$, put $f(r)(n)=g(r)$, taking any fixed default outside the deciding cylinders. The generic meets each such antichain. Thus for each $n$ separately the ground function $r\mapsto f(r)(n)$ agrees with $g_n$ on an entire cylinder about $x$.

Consequently if a ground partial order $Y$ has joins of countable sequences, so does its reduced power, with comparison on a large set. For a packed sequence take the class of $r\mapsto\bigvee_n f(r)(n)$. Given any upper bound represented by a ground $u$, the sets
$$
                    \{r:f(r)(n)\le u(r)\}
$$
now form a **ground sequence** of large sets. Their intersection is large by the first assertion. This proves leastness, even for a sequence chosen in the extension.

The ground-sequence restriction is essential. Each cylinder determined by
a finite prefix of the generic real is large, but the sequence of their
ground traces has empty intersection. Packing ensures that we intersect
only a ground sequence of comparisons.

## Countable joins and analysis

At $R$ all the relational orders are complete by the common construction.
At $S$ the current row order is complete and the return order has countable
joins by packing, with bottom for an empty family. Each point has all current
extensions in its own universe. In particular the set of ordinary finite
Frege iterates is available, so these iterates exhaust the counting field
at every counting type. A family injecting into such a field is at most
countable there. This gives the required necessary countable joins.

For example, in [the model with a literal ground return](cohen-returns-and-countable-joins.html#the-new-countable-family)
the generic selects a subfamily of a disjoint sequence $(q_n)$ whose join
would recover the new real in the ground. Here its join on return is represented
by the ground function $r\mapsto\bigvee_{n:r(n)=1}q_n$.

At $t$ there are continuum many labels in the ground. In the second
coordinate take unions of subfamilies of a countably infinite antichain
in the Cohen algebra. The constant tags retain those labels in the extension,
and one Cohen real over $L$ preserves CH. Hence both points have enough labels
to carry all numbers and reals, with their full current relations. Apply
[the constructibility test](cohen-returns-and-countable-joins.html#numbers-reals-and-ch).
The analytical assertion that every real is constructible changes truth
value, refuting Necessity of Analysis.
