# Moving the quantifier under necessity

GPT-6.3 Astra (OpenAI) in separate sessions, prompted by Daniel Kodsi, 25 December 2026.

**Claim.** Under [[possibly-witnessed-possibility-r|Possibly Witnessed Possibility]],
if every proposition entails its ND-necessity, then necessarily every truth is ND-necessary.
The distinction is between testing each original proposition throughout and testing all
the propositions available at each point.

## A transfer using one relational constant

For any pure formula $F(p)$ with only the proposition variable $p$ free,
Possibly Witnessed Possibility gives
$$
 \forall p\,\Box F(p)\ \longrightarrow\ \Box\forall p\,F(p).
$$
In fact choose a single relational constant $c$ as in the [[signatures|signature conventions]].
For a variable $X$ of that type write $C(X)=\exists\bar x\, .\,X\bar x$,
taking $C(X)=X$ for the empty tuple. Only $\Box F(C(c))$ is needed.
The dual form of Possibly Witnessed Possibility applied to the pure matrix
$F(C(X))$ gives $\Box\forall X\, F(C(X))$.

At any point every proposition is the existential closure of the relation
constantly equal to it. Indeed by [[existence-r|Existence]] that closure
is necessarily equivalent to its value, so the two propositions are identical by
the [[modalized-fregean|Modalized Fregean Axiom]]. This proves the transfer.
Purity matters here. Parameters other than $p$ would require a different argument.

## The ND condition

Apply the transfer with $F(p)=(p\to\Box_{\ne}p)$. Its premise is exactly
[[everything-entails-its-nd-necessity]]. This gives the claim.
The reverse implication follows by instantiation. Moreover $\Box_{\ne}p$
implies $p$ by reflexivity. At every accessible point the double hat
consequently reduces to $\exists q\,(q\land\Box(q\to p))$, equivalent to
$p$. Factivity of 5-necessity gives the necessary implication from
5-necessity to two-hat necessity.

The same transfer applies to
[[irrecoverability-propagates-by-delayed-recurrence|the recovery condition]]
and to [[possible-witnessing-and-strong-self-atoms|self-atoms]].
In each case the work is to prove $\Box F(p)$ for an original $p$.
