# From the Cohen extension back to its ground

At a point satisfying Functional Choice, necessary Atomicity at all relational types and necessary Boolean Completeness at $t$, first-order analysis, second-order analysis and CH can all change.

The root is in the extension and looks back at the ground. A choice
function at the root may be new. Yet one ground table must prescribe its
outputs at the sites. The key is to restrict **the whole sequence** of
forecast rows to the ground. For any given input some condition in the
generic filter then decides that entire sequence for the chosen output.
The condition may depend on the input.

Work over $V=L$, with $P=\operatorname{Add}(\omega,\omega_2)$, stronger
conditions smaller. Write $G$ for the generic filter. Index the sites by
the conditions themselves, writing $p_i=i$ for $i\in I=P$. In $V[G]$ take
any ultrafilter $U$ on $I$ containing
$$
              \{i:p_i\le q\}\qquad(q\in G).
$$
These cones have the finite intersection property by directedness. Fix a
forcing name for the choice of $U$.

## The two kinds of stage

Use $R$ in $V[G]$, and ground sites $S_i$. Fix in the ground for each $i$ an ultrafilter $K_i$ on the forcing completion containing $p_i$. For any named structure $R$, write $R[i]$ for its Boolean ultrapower by $K_i$, using names forced into the indicated domains modulo equality with Boolean value in $K_i$. Use a set of names covering the domain up to forced equality. Indeed each name forced into the domain can be replaced by a mixture, along a maximal antichain, of names occurring in the domain name. All such mixtures form a set. Operations on names descend and a formula holds exactly when its Boolean value belongs to $K_i$, by induction using the maximum principle at existential quantifiers. No genericity or well-foundedness is needed here.

A fixed ground name $u$ for an element of $R$ gives a tag $u[i]$ in $R[i]$. If a statement on fixed names holds in $V[G]$, some $p\in G$ forces it. Hence the corresponding statement holds on their tags for $U$-almost all $i$. This applies also to equalities of names, including values of interpreted operations.

Use individuals $\omega$ at both kinds. The tag of a site individual $n$ is the class of its check name. At a relation type $\tau=\bar\sigma t$, write $A,A_i$ for the products of the lower argument domains at $R,S_i$ respectively, including the singleton empty tuple. Define
$$
 R_\tau=\mathcal P(A)\ \times\
 \left(\prod_{i\in I}\mathcal P(A_i)\right)^{V}/U,
 \qquad
 (S_i)_\tau=(\mathcal P(A_i))^V\ \times\ R_\tau[i].
$$
The quotient in the first display applies only to the sequence and uses equality of entire rows. Take the product in the ground and the quotient in the extension. At each type form the name of the root domain first and then the ground sites, so the tag causes no circularity. The second coordinate at a site is its tag. Current evaluation uses the first coordinate. All current subsets in the respective universes are admitted.

In the extension choose for each $x\in R_\tau$ a name $u_x$ from the covering set evaluating to $x$. For individuals use check names. Also choose ground representative forecast sequences $b^x$ for all relational $x$, fixing a forcing name for this choice function. Put
$$
 h_i x=(b^x_i,u_x[i]),\qquad h_i n=n.
$$
These are preliminary assignments. Only their aggregate modulo $U$ will be used as a move.

## Evaluating terms with ground forecasts

Apply the [two-row calculation](principal-entrances-with-lifted-returns.html#evaluating-terms)
for lifted returns. Here the identities for a term $v$ are
$$
 v_{S_i}(h_i\bar x)=h_i(v_R(\bar x))\quad\text{for }U\text{-almost all }i,
 \qquad
 j_i(v_{S_i}(\bar y))=v_R[i](j_i\bar y).
$$
The second holds for every $i$, with $j_i$ the tag map. The third fact in
that calculation is precisely the forcing observation on fixed names.

It remains to check that every forecast produced by the term rules is a
ground sequence. For **fixed** $x$ the function $i\mapsto h_i x$ is in the
ground. Its data are one ground name $u_x$, a ground representative $b^x$
for a relational input, and the ground sequence of ultrafilters $K_i$.
This argument works for every fixed finite tuple.

Consequently taking sections along those inputs gives a ground sequence.
For abstraction, use the site operations for the body on the entered
parameters and **all** fresh local arguments. These operations form a
single ground family by induction on the body, so the sequence of rows is
again in the ground. Form the root operation first and then lift one name
for that operation at each $K_i$ to compute the tags. This gives the
uniform ground family for the next step. Use zero and relational top for
the signature.

## Histories

Here is a way to realize the calculations as an ordinary action model. The first step out of $R$ goes to the $U$-product of the $S_i$ by the indicated $h_i$. The step out of $S_i$ goes to $R[i]$ by the tag projection. At a root, distinct relations differ on a current argument tuple or on a tuple after one step, by the definition of the row quotient and Łoś. At a site a difference in the tag is detected at the next root or one step further, by Boolean transfer of the root calculation.

For precision construct chains of arbitrary finite length simultaneously, with a name for the root chain and a ground chain for each site. At length zero take just the local structures with term evaluators. To extend the length by one, attach at the root the ordinary $U$-product in the extension of the preceding site chains, and at each site the Boolean lift by $K_i$ of the preceding root chain. Use the first-step maps just given. All prior term equations, current clauses, and detection of differences within the indicated distances where available transfer as first-order statements of these many-sorted structures. At a site the current structures and chains are ground sets, used as such also in the extension.

Take one sort per type and position, with operations for terms in their free variables, current truth predicates and successive transport maps. Use compactness for the resulting first-order requirements along an infinite alternating chain, imposing detection at each position within two steps and keeping the signs computed below. Each finite fragment holds by the finite-chain calculation. Equivalently one may force this finite satisfiability and use absoluteness of absence of a finite refutation, working over the constructible universe. This needs no transitive model assumption. In the chain assign each relation its profile of current extensions at all later positions, on the transported arguments and on arbitrary arguments there. Detection makes this faithful. The commuting term equations make the profiles closed under ordinary application and abstraction. This is an action model of C. It suffices to do this in the countable pure language with zero and top, since every additional signature name can be interpreted by one of these uniformly.

## Functional Choice at the root

For a serial relation in the extension use set choice to obtain a function $F$ selecting whole output relations on all inputs. Fix a ground name forced to denote such a function of the indicated domain and codomain, using a default off a condition if needed. Only its value in our extension has to select. By the [selector argument](principal-entrances-with-lifted-returns.html#prescribing-a-selector) we need a ground sequence of rows with the correct sections modulo $U$ for each input.

Let $B$ be the ground set of forecast sequences for the output type.
Compose $F$ with the choice of representatives to get $H(x)=b^{F(x)}$
in $B$. Use the corresponding name, so that the Boolean lift $H[i]$ acts
on the return values of site inputs.

At $S_i$, for input $y$, use the following section. If $H[i](j_i y)$ is
the class of a check name for some $b\in B$, take the row $b_i$. Otherwise
take the empty row. Distinct check names for distinct sequences have
equality value zero, so this is unambiguous. The entire table, for all
indices and all inputs, belongs to the ground by the definition of the
Boolean lift.

Now fix $x$. Since the name for $H(u_x)$ is forced into the check name
for $B$, some $q\in G$ decides it to be $b=b^{F(x)}$. For every $p_i\le q$
the Boolean lift therefore reads this very $b$ on $j_i(h_i x)=u_x[i]$.
The chosen sections agree with the forecast of $F(x)$ on a cone in $U$.
Together with the current sections of $F$ this proves Functional Choice.

## Orders and the change in analysis

The Boolean order at $R$ is the product of the current powerset and the ground product of powersets modulo $U$. Intersection and complement act coordinatewise, by the current clauses on each row. Both factors are atomic. For a nonzero forecast choose in the ground a singleton on every nonempty row and the empty set elsewhere. Every smaller forecast either retains the singleton or is empty at each such index, giving an atom modulo $U$. At $S_i$ the order is the product of the current powerset and the Boolean lift of the root order. The latter is atomic by Boolean transfer of the result just proved. These first-order claims hold at all stages, so Atomicity is necessary. Scalars have two independent bits at a root and three at a site, so scalar Boolean Completeness holds necessarily too. The proposition with just the current bit set is the least true proposition at either kind of stage. This proves necessary Actuality.

For each type take a well-order of the root domain in the extension. For the forecast choose a single ground sequence of well-orders of the respective site domains. Each of these orders has a least element in every nonempty current predicate of its universe. Thus the well-order assertion holds on the root row and on each site row, including tests by fresh predicates there. These are both bits of the assertion at the root, so it equals top. Equivalently the return values also satisfy the assertion by Boolean transfer. This proves Modal Well-Ordering.

At both kinds use the carrier $et$. There are enough elements to label all numbers and reals, since every subset of the individuals is a current extension. Every current graph in the corresponding universe is available. Thus a real structure exists, and its arithmetic, reals and second-order relations compute those of the universe there. This applies at the two base kinds before any products are taken.

In the ground, CH holds and every real is constructible. In the extension, the forcing is ccc by the finite sunflower argument, preserves the first two uncountable cardinals, and adds at least $\aleph_2$ distinct reals. Thus CH fails, and there is a nonconstructible real. Use the [constructibility test for first-order analysis](cohen-returns-and-countable-joins.html#numbers-reals-and-ch). The same sentence also belongs to second-order analysis. All sites agree on their ground verdicts, so the very first product of sites disagrees with the root by Łoś. This refutes Necessity of Analysis, Necessity of Second-Order Analysis and Non-contingency of CH on the same structure type.
