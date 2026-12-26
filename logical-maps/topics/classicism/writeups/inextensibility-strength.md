# The consistency strength of failing Inextensible Comprehension

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 26 December 2026.

**Theorem.** Suppose a set-sized action model of C has a point with
Well-Ordering at every type, necessary Boolean Completeness at all
relational types and failure of Inextensible Comprehension. Then there
is a set model of ZFC with a completely ineffable cardinal. One also
obtains a virtual version of the [finite embedding hypothesis](elementary-returns.html#the-embedding-hypothesis).
A collapse can add the embedding between given ground rank segments.

The proof is in ZFC. The resulting set model need not be externally
well-founded. If ZFC is consistent it cannot prove existence of this
action countermodel since that would prove its own consistency.
The lower bound does not establish any of the disputed implications in C.

## Scope

Every action countermodel for any of the [38 implications](elementary-returns.html#which-implications-this-refutes)
has such a point. So does one for Functional Choice together with either
boxed premise against Necessity of Analysis.

* Necessary Weak Rigid Comprehension gives necessary Boolean Completeness.
  For a failed boxed conclusion pass to a point of failure. In these cases
  the choice premise gives at least necessary Relational Choice. At the
  point in question Relational Choice suffices for Well-Ordering by the
  [countable completeness theorem](relational-choice-and-countable-boolean-completeness-t-imply-transversal-choice.html)
  and the passage from Transversal Choice through Zorn's Lemma.
* For the further conclusions with Functional Choice, suppose Inextensible
  Comprehension held. Functional Choice gives Plenitude, hence Necessary
  Distinctness and B. Necessary distinctness of propositions and Inextensible
  Comprehension give Rigid Comprehension and Weakly Rigid Power, hence
  Tame Rigidity and Rigid Power. Apply the
  [transfer of Atomicity](modal-b-and-necessary-rigid-comprehension-imply-atomicity.html)
  and the [argument for first- and second-order analysis](necessary-boolean-completeness-and-rigid-power-imply-necessity-of-second-order-analysis.html),
  including CH. This contradicts the proposed failure in each case.

## 1. What the joins give

Write $R$ for the initial point. Choose least witnesses in well-orders to get Relational
Choice. Thus $R$ has a strongest true proposition $w$ by the [argument for Actuality](well-ordering-and-boolean-completeness-t-imply-vicinity.html). Write
$g=\Diamond w$. In any chain from $R$ ending where $g$ holds, $g$ holds all along the
chain. At every occurrence of $w$ every assertion true at $R$ holds on the transported
parameters. In particular two distinct original objects stay distinct wherever $g$
holds, by Necessity of Identity.

For a current field $E$ of tuples at any point let $J(E)$ be the join of the haecceities
of its current members. We use
$$
  E(a)\ \Longrightarrow\ \Box J(E)(a),\qquad
  [\forall a\,(E(a)\to\Box T(a))]\ \Longrightarrow\
  \Box\forall a\,(J(E)(a)\to T(a)).                         \tag{1}
$$
Indeed the comparison of a haecceity with $T$ is precisely $\Box T(a)$. With $T(a)=\Box J(E)(a)$, (1) and 4 give persistence of the join at every point. At $R$, take
$T(a)=(w\to E(a))$. Thus $J(E)$ is coextensive with $E$ there. At a later point we use
(1) directly, without inferring coextension. All chosen joins are fixed parameters when
carried forward.

The second clause works on products. For example if all original pairs satisfy $\Box T(a,b)$, apply (1) first in $b$ for each original $a$. Apply it in $a$ with test
$\forall b(J(F)(b)\to T(a,b))$ for the second field $F$. This gives the necessary
universal test on the product of the joins.

In this argument moves are arrows. We make no general assumption of injectivity or surjectivity on transport.

## 2. A proper elementary inclusion

Choose a field $D$ on a tuple of types $X$ witnessing failure of Inextensible
Comprehension at $R$. It is internally infinite. Rigid copies of finite fields exist by
induction, adjoining one haecceity at a time, also for Frege-finite fields of
nonstandard size. The field
$$
                         g\land J(D)
$$
is coextensive with $D$ at $R$. Its failure of inextensibility gives points $R\to S\to U$ and a tester at $S$ which necessarily accepts every current member there but misses a
member of the field at $U$. Both $S$ and $U$ satisfy $g$. For any field $E$ chosen at
$R$ use the notation
$$
                  A_E=J_R(E),\qquad B_E=J_S(A_E).
$$
Use the appropriate transported reading throughout. By (1) the missed member witnesses
$$
                         B_D\subsetneq A_D\quad\text{at } U.             \tag{2}
$$
Inclusion follows from persistence of $A_D$ and (1) at $S$.

Now fix any finite many-sorted first-order relational structure at $R$, with its sorts
given by fields, including $D$. Take joins of the sorts and of the basic relations to
obtain $A$. A relation stays inside the product of the indicated sorts by (1). Use unary
singletons to name constants. The following three properties hold.

**First-order stability.** For any ordinary formula relativized to these sorts, each
original tuple keeps its truth value throughout $g$ in $A$. For positive atomic facts
use (1). For a noninstance $a$ of a basic relation $E$ use (1) on $E$ with test $g\to x\ne a$. Each original instance passes this test necessarily. Equality is handled by NI
and the observation about $g$. Boolean connectives follow directly. A true existential
carries an old witness. For a false existential apply (1) in the quantified variable to
the test $g\to\neg\varphi$ using the induction hypothesis.

Moreover at any $g$-point the same stability holds for all its local $A$-tuples from
then on, as long as $g$ holds. Indeed at $R$ each original tuple necessarily passes the
test
$$
 g\ \to\
 ((\varphi\to\Box(g\to\varphi))\land
  (\neg\varphi\to\Box(g\to\neg\varphi))).
$$
Here $\varphi$ is read in $A$. This follows from the preceding argument and 4. Use the product version of (1) at $R$.

**Well-orders.** Any well-order among the relations of the original structure remains
internally a well-order on its $A$-sort throughout $g$. Linearity is first order. At a
proposed failure take the local join of a nonempty subfield without a least member. It
remains nonempty inside the sort. Each current member has a smaller one which stays in
that join, and strict comparison persists along $g$. Apply (1) to the test that at $w$
there is a smaller member of the join. At a reachable $w$ the resulting bad subfield
contradicts the original well-order assertion about the $A$-sort and order. That
assertion at $w$ tests even the subfields available only there.

**Elementarity.** At $U$ the $B$-sorts form an elementary substructure of $A$. For each
basic relation $B_E\subseteq A_E$ by persistence. For the reverse on $B$-tuples, the
test
$$
                 g\to(A_E(x)\to B_E(x))
$$
holds necessarily of all $S$-tuples in the $A$-sorts, by stability for negative
instances and (1) for positive instances. Use (1) on the product at $S$. For the
Tarski–Vaught test, each $S$-tuple $x$ in the $A$-sorts necessarily satisfies
$$
 g\to\bigl((\exists z\in A_F\,\varphi^A(x,z))
         \to\exists z\in B_F\,\varphi^A(x,z)\bigr).
$$
A true antecedent at $S$ has a witness there whose membership in $B_F$ and whose
required property persist along $g$. A false one stays false along $g$. Again use (1) on
the product at $S$. This proves the test at $U$ for every first-order formula, including
with new parameters from $B$.

## 3. How large the smaller structure must be

For a tuple type $X$ let $C(X)$ be the single type of predicates taking a binary
relation on $X$ and an $X$-tuple. Suppose a specified ordered field at one point has its
members transported distinctly into a later reading of that field, where the specified
order is a well-order. If the later field admits an injection into $X$, the earlier
field injects into $C(X)$.

For each earlier $a$ take the literal predicate
$$
  \lambda L,x.\ \exists f\,(f\text{ is an order isomorphism from the
  specified ordered field to the field of }L\ \land\ f(a)=x).
$$
Use reflexive orders so the field is read off the diagonal. At the later point push the
given order down the injection to its image. Test the two predicates for $a\ne b$ on
this image order and the image of $a$. They differ by uniqueness of an isomorphism of
well-orders, proved by the first discrepancy. These two test arguments can be entirely
new. NI excludes earlier equality, and the displaying term gives the graph of the
injection by abstraction.

At $R$ choose the type $Y=C(C(X))t$ of predicates on $C(C(X))$, with a current
well-order. There is no injection $Y\to C(C(X))$, by diagonalizing against the partial
inverse. Include this order and sort in the structure of §2. At $U$ we have
$$
                          B_Y\not\hookrightarrow X_U.                    \tag{3}
$$
Otherwise apply the comparison first from $S$ to $U$ with the chosen $B$-field and
$B$-order as parameters. They contain the original $S$ members and comparisons,
distinctness of those members persists along $g$, and the order at $U$ is the
restriction of the $A$ well-order. Thus $A_Y$ at $S$ injects into $C(X)$ there. Apply
the comparison again from $R$ to $S$ with the $A$-parameters. This contradicts the
choice of $Y$. No well-order of the full later type $X_U$ has been used.

## 4. A bounded amount of set theory at the first point

We detail what is coded, since replacing admitted relations with arbitrary external subsets would change the problem.

At $R$ take an infinite well-ordered stock of size $\lambda$ containing copies of $D$,
$Y$ and the numbers. Products and disjoint sums can be coded by arguments of higher
types, using tuple haecceities and tags. For the numbers one can use the finite
positions on the well-order of the infinite field $D$. Use current extensions
throughout. Let $\theta=\lambda^+$ in the current well-order arithmetic. Form a coded
$L_\theta$ with membership, a well-order refining membership, and ordinals
$\alpha,\beta$ in it externally to that level equinumerous at $R$ with $D,Y$
respectively. Include the two bijections as relations of the many-sorted structure, with
ranges the predecessors of $\alpha,\beta$ under membership.

Here are coding details for this step within the finite types.

* Order types of well-orders on subfields of the stock are represented by least codes
  under a well-order of the relation type. Comparison by initial segments gives the
  Hartogs order $\theta$. Every proper segment has size at most $\lambda$, and the order
  itself cannot inject into the stock, by the initial segment contradiction. The product
  of two copies of an infinite well-ordered cardinal has that cardinality, by the least
  counterexample argument ordering pairs by maximum first. In that ordering every proper
  initial segment at a putative least counterexample has smaller size, giving an
  injection by position. Thus a union of at most $\lambda$ fields each of size at most
  $\lambda$ has size at most $\lambda$, using least injections on their codes. This
  proves regularity of $\theta$ and also bounds finite strings on the stock.
* Sets with transitive closure of size at most $\lambda$ can be handled by pointed
  well-founded extensional graphs on subfields of that stock. Restrict to the part
  generated downwards by the point and take least representatives under pointed
  isomorphism. Members are the pointed subgraphs immediately below the root. Equality of
  represented sets is extensional by well-founded induction, gluing the unique
  isomorphisms below matching members. A field of at most $\lambda$ such sets has a set
  code. Take the union of their downward closures as fields of representatives, identify
  common nodes by their least codes and add the specified set as root, reusing an equal
  node if present. The union bound keeps this on the stock. Foundation follows by
  looking below any one member and using well-foundedness of its code.
* This gives a single field of codes for all the small sets used during construction. In
  particular one has Separation for formulas on this field and Collection for any total
  request on a represented set, by least witnesses and the same union bound. The
  ordinals are exactly those below $\theta$. The ordinary recursion $L_0=\varnothing$,
  $L_{\xi+1}=\operatorname{Def}(L_\xi)$, union at limits, uses only such sets at every
  $\xi<\theta$. At successors use formula numbers and finite parameter lists. Truth for
  a set structure is defined on formulas and finite assignments by recursion on
  complexity. Recursions here can be implemented by taking the union of compatible
  initial attempts at fixed relation types. The hierarchy has a single graph on the
  Hartogs order with values in the field of codes. Its union is a field of codes,
  without requiring that union to have a small set code.

The resulting membership structure satisfies ZFC without Power Set, with Collection, and
$V=L$, for every ordinary first-order axiom instance. For the schema steps, given
finitely many formulas close under subformulas and raise any proposed level to include
witnesses in $L_\theta$ of true existential instances on that level. There are at most
$\lambda$ tuples. Least witnesses and regularity give one higher level. Repeat over the
numbers and take the supremum below $\theta$. The union level is correct for the given
formulas by induction. Separation follows by definability over such a level, and
Collection by taking the level containing the witnesses as a bound. Pairing and union
are definable over a level containing the parameters, Infinity holds since $\theta$ is
uncountable, and extensionality and foundation follow from the coding. With these
operations the hierarchy is computed correctly inside the union, by induction using
absoluteness of satisfaction on set structures, as detailed below. This gives $V=L$. The
definable constructible order, obtained by first stage and then least definition and
parameter tuple using earlier orders, gives Choice. For the additional external relation
refining membership we can simply order by stage of first appearance and break ties by a
current well-order.

## 5. The gap gives a critical point

Apply §2 to the enlarged structure. At $U$ the membership structures are internally
well-founded, since their carried well-orders refine membership, and extensional. Denote
their transitive collapses by $M$ for $B$ and $N$ for $A$. Inclusion induces an
elementary map
$$
                            j:M\longrightarrow N .
$$
Both satisfy the first-order assertions of §4. From here until extraction all
comparisons, inductions and size statements are internal to $U$.

There is no need at $U$ to choose representatives of arbitrary sets. Transitive collapse
means reading a node as the pointed membership graph on its downward closure. One
compares nodes in different graphs by existence of a pointed isomorphism. Such an
isomorphism is unique by well-founded induction. For ordinals this is just comparison of
initial segments. Membership, matching nodes, hulls and the graph of $j$ are relations
on fixed carriers. Thus these descriptions use typed comprehension, including where no
choice or Actuality is known at $U$.

Write $\alpha_M,\beta_M,\alpha_N,\beta_N$ for the named ordinals, so
$j(\alpha_M)=\alpha_N$ and $j(\beta_M)=\beta_N$. By the named bijections and (2), $j$
misses some ordinal below $\alpha_N$. Indeed if the ordinal for an omitted tuple were in
the image then its unique preimage under the named bijection would be in the smaller
structure. By (3)
$$
                    \alpha_N\hookrightarrow X_U,\qquad
                    \beta_M\not\hookrightarrow X_U .
$$
Hence $\alpha_N<\beta_M$, and even the cardinality of $\alpha_N$ is strictly smaller
than that of $\beta_M$. Only well-orderable sets are compared here.

Let $\kappa$ be the first ordinal missed by $j$. It belongs to $M$ since
$\kappa<\alpha_N<\beta_M$. The map on ordinals is strictly increasing. Induction below
the first omission gives $j(\xi)=\xi$ for $\xi<\kappa$, and $j(\kappa)>\kappa$. The two
copies of $\omega$ agree with the internal numbers of $U$. In each collapse the least
infinite ordinal is closed under successor and each nonzero element is a successor. A
missing number in the comparison with the internally generated initial segment would
have a least such element. Equivalently use recursion on the well-order and the
induction principle for the numbers. The map fixes these ordinals, including $\omega$.

## 6. Why the small power sets agree

An elementary map need not be onto the subsets of a fixed ordinal. The use of
constructibility is to prove agreement here.

Two internally well-founded transitive structures of the kind just obtained compute
identical constructible levels up to their common ordinal height. To see this, both have
the same numbers. All internally finite lists of elements of either structure are
available in it, by induction using adjunction. For a set structure belonging to a
collapse, its computed satisfaction agrees with the ambient one by induction on formula
complexity, since assignments agree and quantifiers range over the same set. This
argument uses induction at $U$, including on formula numbers which might be externally
nonstandard. For each shared ordinal, well-founded induction now gives agreement at
successor levels by definability with the same formulas and parameters, and at limits by
union. In §4 the same induction takes place wholly at $R$, comparing its coded hierarchy
with the levels computed in the union.

Fix $\delta<\kappa$. For any $a\subseteq\delta$ in either $M$ or $N$, take at $U$ the
elementary hull in that **entire** structure of the elements of $\delta$, together with
$\delta,a$. Use the carried well-order for least witnesses, closing under all internally
coded first-order Skolem operations. Concretely take the values of finite terms built
from these generators and the formula numbers. Satisfaction and term evaluation use
compatible partial truth and evaluation tables by depth, on the fixed structure,
allowing relations on assignments considered up to agreement by value. Lists of members
of a well-ordered domain also have well-ordered codes by length and lexicographic order.
No simultaneous choice of arbitrary names for assignments is needed. Closure gives the
witness test for each ordinary formula.

The hull has size at most $\max(\aleph_0,|\delta|)$ by counting the terms and using
first codes. This is at most $|\alpha_N|$. The transitive collapse of the hull satisfies
the same ordinary set-theory axioms, fixes $\delta$ and $a$, and has every ordinal
strictly below $\beta_M$ by the size bound. Since it satisfies $V=L$, the set $a$ is in
some level strictly below $\beta_M$. By the preceding agreement of levels and
$j(\beta_M)\ge\beta_M$, it lies in the common $L_{\beta_M}$ of $M$ and $N$.

Separation on that level supplies the power set of $\delta$ in both structures, with
precisely the same members. This says nothing about other subsets available at $U$. For
each such member $a$, $j(a)\subseteq\delta$ and its membership at every ordinal below
$\delta$ is unchanged, so $j(a)=a$. By elementarity $j$ takes this common power set to
itself.

## 7. Inaccessibility in both structures

In $M$ there is no cofinal map into $\kappa$ from a smaller ordinal. Its image under $j$
would have all values below $\kappa$ yet would have to be cofinal in $j(\kappa)$.
Likewise in $M$ there is no surjection from the power set of any $\delta<\kappa$ onto
$\kappa$, by §6. Thus in $M$ the ordinal $\kappa$ is an uncountable regular cardinal
with power sets of all smaller ordinals existing and of cardinality less than $\kappa$.

These facts suffice in $M$ to build $V_\kappa$. A set of size below $\kappa$ can be
enumerated by a smaller ordinal and powered using the power set of that ordinal. The
resulting set again has size below $\kappa$. Limits below $\kappa$ preserve the bound by
regularity and Choice. Collection and recursion therefore give every stage and the
union. That union satisfies the ZFC axioms. In particular for each Replacement instance
relativize its formula to the union. The domain has size below $\kappa$ and the ranks of
the values are bounded below $\kappa$, by Collection and regularity. Power Set holds by
the construction.

For a stronger conclusion, work in $N$ and use $j(\kappa)$ as the upper cutoff. By
elementarity $N$ has the same rank construction up to $j(\kappa)$. Crucially the proof
of §6 applies equally to **subsets of $\kappa$ itself and binary relations on
$\kappa$**, because $\kappa<\alpha_N$. For a binary relation take the hull including the
relation, $\kappa$ and every ordinal below it. Ordered pairs of these ordinals belong to
the hull, so the collapse fixes the relation. Hence $M$ and $N$ agree on all these sets.
In $N$, $\kappa$ is still uncountable and regular since any short cofinal graph would be
in $M$. It is still strong limit. For each $\delta<\kappa$, an enumeration of the common
power set in $M$ is coded by a binary relation on $\kappa$, recording membership in each
entry. The same code in $N$ gives the required enumeration.

## 8. Complete ineffability

In $W=(V_{j(\kappa)})^N$ we claim that $\kappa$ is **completely ineffable**.
That is, there is a nonempty upward closed family of stationary subsets
of $\kappa$ such that, for every member $S$ and every two-colouring of its unordered
pairs, some homogeneous subset of $S$ is again a member.

Inside $W$ begin with all stationary sets and delete at each successor stage those
members admitting a two-colouring with no homogeneous refinement still in the family.
Intersect at limits. Each stage is upward closed, by restriction of colourings, and the
process stabilizes by Hartogs applied to the set of possible families.

At $U$, for $a\subseteq\kappa$ belonging to $W$, call $a$ large if $\kappa\in j(a)$.
This makes sense because these subsets belong to $M$. Largeness is closed under finite
intersection and chooses a side of each complementary pair. Every large set is
stationary in $W$ because for any club $C$ in $W$, $C$ is club in $M$ and $j(C)$
contains $C$, hence contains $\kappa$ by closure.

Let $S$ be large and $c$ a two-colouring in $W$ of its pairs. Extend by zero, and
code it by $A_\eta=\{\xi<\eta:c(\xi,\eta)=1\}$. This relation belongs to $M$. Then
$b=j(A)_\kappa$ belongs to both structures. Since $j(b)\cap\kappa=b$, the matching set
$\{\eta<\kappa:A_\eta=b\cap\eta\}$ is itself large, by testing its image at $\kappa$.
Intersect it with $S$ and with whichever of $b$ and its complement is large. The resulting set belongs to $W$ and is large. A pair from it has colour one
exactly when its smaller point belongs to $b$, so it is homogeneous.

Induct at $U$ on the deletion stages of $W$, which are internally well-ordered at $U$.
All large sets survive every stage. Thus the stabilized family in $W$ contains $\kappa$
itself and has the required property. No measure in $W$ was required.
Reading the nodes for members of $W$ as a set structure gives the asserted
model. For each ordinary first-order axiom instance, satisfaction on this
structure agrees by induction with the relativized assertion at $U$.

## 9. Comparing the embedding hypotheses

For each ordinary finite $n$ we obtain a model of ZFC with specified
inaccessible ordinals $\kappa_0<\cdots<\kappa_{n+3}$ in which collapsing
the ground set $V_{\kappa_{n+1}}$ to countable forces an elementary embedding
$$
         V_{\kappa_{n+1}}^{\rm ground}
                 \longrightarrow V_{\kappa_{n+2}}^{\rm ground}
$$
fixing every ordinal below $\kappa_0$ and taking $\kappa_i$ to
$\kappa_{i+1}$ for $0\le i\le n$. Inaccessibility is required before the
collapse. This is the virtual analogue of the assumption in
[the construction](elementary-returns.html).

**Room for the iterates.** In §3 put $X_0=X$ and
$X_{i+1}=C(C(X_i))t$, through $X_{n+4}$. Carry $D$ and the full
fields of $X_i$ for $i>0$ together with their well-orders. In §4
enlarge the stock to include them all, with ordinals $\alpha_i$
equinumerous with these fields and the corresponding bijections. Take
$\alpha_0=\alpha$. The marked-order argument of §3 now gives, for
each $i<n+4$,
$$
 \alpha_i^N\hookrightarrow (X_i)_U,\qquad
 \alpha_{i+1}^M\not\hookrightarrow (X_i)_U,\qquad
 j(\alpha_i^M)=\alpha_i^N<\alpha_{i+1}^M .
$$
Thus the iterates $\kappa_0=\kappa$ and $\kappa_{i+1}=j(\kappa_i)$
exist through $\kappa_{n+3}$, with $\kappa_i<\alpha_i^N$ by induction.
The last size gap lets §6 apply to subsets and binary relations on each
of these ordinals in either structure.

**Common ranks.** Transfer inaccessibility forward by elementarity
from $M$ to $N$ at the next ordinal and back to $M$ at that same ordinal
by the common subsets and binary relations, as in §7. The ranks up to
each $\kappa_i$ also agree. For a member of either such rank take it and
every element of its transitive closure as generators of the hull in §6.
There are at most $\kappa_i$ generators by the rank construction.
The collapse fixes that member and puts it in the common constructible
level below $\alpha_{n+4}^M$. Rank agrees by well-founded induction.

Set $W_*=(V_{\kappa_{n+3}})^N$. In this model of ZFC let
$A=V_{\kappa_{n+1}}$ and $B=V_{\kappa_{n+2}}$.
At $U$ the restriction of $j$ sends $A$ elementarily into $B$,
including for the internally coded formulas. Indeed satisfaction
in a **set** structure is one fixed first-order predicate. Transfer it
from $M$ to $N$ with the structure, formula code and finite assignment
as parameters. The code is fixed and the assignment is mapped entrywise.
Induction at $U$ gives agreement on satisfaction and availability of
every internally finite assignment as in §6.

**Finding the map after a collapse.** Work in $W_*$ with the tree forcing
of finite lists from $A$ ordered by end extension. The generic list
enumerates $A$. Along this enumeration form the tree whose nodes at
length $m$ are lists in $B$ giving a partial elementary map on the first
$m$ entries. Require the indicated fixed points and images whenever
their inputs occur. Use the satisfaction relations of the ground
structures. A branch gives exactly the required embedding.

If some condition forced no branch, take below it a name for an ordinal
rank strictly decreasing down this tree. At $U$ consider all ordinals
which an extension forces to be the rank of a node agreeing with $j$
on a prefix decided by that extension. This is a definable test in the
coded structure using $j$ and the forcing relation in $W_*$. It succeeds
for some ordinal by deciding the rank of the empty node. Take the least
such ordinal in the internally well-founded order at $U$.

Decide one more input after the witnessing prefix. Its image under $j$
extends the matching node, even if the condition already specified
further inputs. This new finite node is in $W_*$ by induction using
adjunction, including for internally finite lengths. The condition
forces its membership in the tree by the satisfaction calculation.
Strengthen to decide its rank. That contradicts minimality.

Finally take the actual set of nodes of the coded $W_*$ as a first-order
structure. Ordinary satisfaction agrees with relativization for each
external formula by induction. This extracts a model of ZFC with the
stated forcing assertion, even when the ordinals are externally
ill-founded. Applying the tree argument at $U$ to shorter restrictions
gives the shorter assertions in that same model. Compactness now gives a model
of the scheme, one assertion for each ordinary finite $n$. We have not
obtained an embedding in the ground or a single internal assertion
quantifying over all its natural numbers.
