# Elementary returns and Inextensible Comprehension

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 26 December 2026.

An injection $k$ can carry a set $a$ in two ways. The direct image $k[a]$
contains just the images of members of $a$. If $k$ is an elementary embedding
of set universes, the set $k(a)$ can be larger. We arrange for a tester at
an intermediate point to see exactly the direct image, while the predicate
it tests must return with the elementary image.

**Relative consistency theorem.** Under the embedding hypothesis below,
one action model of C has all the following properties at its root.

| Holds | Fails |
|---|---|
| Functional Choice, Modal Well-Ordering | Inextensible Comprehension, Rigid Comprehension, Tame Rigidity |
| Necessary Weak Rigid Comprehension and necessary Boolean Completeness at all relational types | Atomicity at $t$ and hence the all-type schema |
| | Rigid Power, Weakly Rigid Power |
| | Non-contingency of CH, Necessity of Second-Order Analysis |

The embedding hypothesis is in the **metatheory**. Its consistency with ZFC
suffices for the corresponding nonderivability results. A derivation in C
from the indicated schemas uses finitely many instances and would contradict
the model construction in that theory. The [lower bound](inextensibility-strength.html)
explains why even the existence of a countermodel to one of these implications
can have substantial consistency strength.

## Which implications this refutes

Take either necessary Boolean Completeness or necessary Weak Rigid Comprehension,
at all relational types, as the first premise. Each line gives all
combinations with a second premise and a proposed conclusion.

| Second premise | Proposed conclusion | Number for both first premises |
|---|---|---:|
| Functional Choice | Rigid Comprehension, Tame Rigidity, Atomicity (all types or $t$), Rigid Power, Weakly Rigid Power, Non-contingency of CH or Necessity of Second-Order Analysis | 16 |
| Functional Choice, Relational Choice or Transversal Choice | Inextensible Comprehension | 6 |
| Modal Well-Ordering, Modalized Relational Choice, necessary Relational Choice or necessary Transversal Choice | Inextensible Comprehension or necessary Inextensible Comprehension | 16 |

The same model gives all 38 refutations. Modal Well-Ordering gives necessary
Well-Ordering and hence necessary Transversal Choice and necessary Relational
Choice. Choosing the least output at each input in a necessary well-order
also gives Modalized Relational Choice. Failure here implies failure of the
boxed conclusion by reflexivity. The CH test quantifies over relations on
the reals. It gives no verdict on Necessity of **first-order** Analysis.

The map includes this model by default. To see which implications would
be open without this model, run `python3 topics/classicism/checks/elementary_returns.py`
from `logical-maps`. The comparison keeps all other models and rules
fixed. It includes the effect of every conclusion derived from this model.

## The embedding hypothesis

For each finite $n$ suppose there is an elementary embedding
$$
 e:V_\alpha\longrightarrow V_\beta
$$
with critical point $\kappa$ such that $\kappa_i=e^i(\kappa)$ is defined,
strongly inaccessible and below $\alpha$ for $0\le i\le n$. Here
$\kappa_0=\kappa$, and $V_\alpha,V_\beta$ are rank segments of the
ground universe. The witnesses may depend on $n$. We first describe a
step of the construction and then verify that any finite fragment needs
only finitely many of these bounds.

A sufficient single assumption is I3 in the form of a nontrivial
elementary $e:V_\lambda\to V_\lambda$ with $\lambda$ the supremum of
the critical sequence. Indeed $\{a\subseteq\kappa:\kappa\in e(a)\}$
is a nonprincipal $\kappa$-complete ultrafilter, by fixation below the
critical point. Thus $\kappa$ is regular and strong limit. A short cofinal
sequence would partition $\kappa$ into fewer than $\kappa$ bounded sets,
and an injection into the subsets of a smaller ordinal would be constant
on a measure-one set by deciding each bit. The critical point exceeds
$\omega$ and is a cardinal by fixation of smaller ordinals and their
enumerations into $\kappa$. Inaccessibility transfers to successive
points since the relevant power sets and functions are below $\lambda$.

## Three successive readings

Use $P=\operatorname{Coll}(\omega,{<}\kappa)$, the finite partial
assignments of a value below $\xi$ to positions $(\xi,m)$ for infinite
$\xi<\kappa$ and $m<\omega$. Each condition is fixed. The image forcing
$e(P)$ extends the range of coordinates to $\kappa_1$. Split off $P$
and then $Q=\operatorname{Add}(\omega,\mu)$ with $\mu=\kappa^{++}$ in
the ground. For $\kappa\le\xi<\mu$ split values by bijections of $\xi$
with $2\times\xi$. The binary entries give the Cohen factor. Conditions
specifying both entries at each used position are dense in the product.
Call the remaining factor $D$. With successive generics $G,H,L$ write
$$
 R=V[G],\qquad S=V[G][H],\qquad R'=V[G][H][L].
$$
These displays describe calculations by forcing. Only bounded parts of
the universes are used. The actual worlds are specified below.

The next root uses the images under $e$ of the ground names for the
first root's data. Put
$$
 k(\dot x[G])=e(\dot x)[G,H,L].
$$
A statement on the names true at the root is forced by a condition of
$G$. Its image holds at the next root since that condition is fixed.
This proves well-definedness, injectivity and preservation of the
operations on entered arguments. On any set in use the graph of $k$ has
a name. Use a set of names covering the potential members and the
restriction of $e$ to those names. With $G,H$ given we can therefore use
a $D$-name for the graph.

## The entrance and the return

Individuals at $R,S$ are the ordinals below $\kappa$. At $R'$ they are
the ordinals below $\kappa_1$. The entrance $h$ fixes the old individuals
and the return $j$ includes them into $\kappa_1$. For a relation type
$\tau$ let $A,B$ be its argument tuple domains at $R,S$, taking a
singleton for the empty tuple. Use
$$
\begin{aligned}
 R_\tau&=\mathcal P(A)\times
       \{Q\text{-names for subsets of }B\},\\
 S_\tau&=\mathcal P(B)\times
       \{D\text{-names for members of }R'_\tau\},\\
 h(E,U)&=(U[H],\ \text{the name of }k(E,U)),\qquad
 j(V,z)=z[L].
\end{aligned}
$$
In $k(E,U)$ the argument is the whole pair. Quotient names by forced
equality and use the powersets of the indicated universes. The first row
gives the current extension. The other row at $R$ is a forecast. At $S$
it is a tag naming a whole relation at the next root.

First form $R_\tau$ from lower types. Its name supplies the image name
for $R'_\tau$, so we can now form $S_\tau$. The displayed products have
sets of representatives. The domain of a set name supplies covering
names for possible members. Mix over maximal antichains to obtain names
for arbitrary forced members, and record Boolean values on covering
names to name subsets.

At every type $jh=k$, so $h$ is injective. The full table of $h$ has a
$Q$-name by the graph calculation above. This includes the return names
modulo forced equality, before any particular $L$ has been chosen.

## Why the term interpretation works

Use the [two-row calculation for lifted returns](principal-entrances-with-lifted-returns.html#evaluating-terms).
Here the lift of an operation on the tags is the name of its operation
at the next root. In particular, it acts on fresh arguments there.

At $R$ take sections in the two rows at the argument and its $h$-image.
At $S$ take the current section and the name of the next root section
on the tags. For an abstraction, first compute the two current extensions
of the body, on **all** local arguments. At $R$ use the first and the
name of the second with the free parameters entered by $h$. At $S$ use
the second and the name of the next root abstract on the tags of the
free parameters. Only proper subterms are needed to form the root
operation, whose image then supplies the operation used on the tags.
Use the ordinary local tables for the logical constants, including
whole-object equality and unrestricted local quantification. Interpret
individual constants by zero and relational constants by top.

For a term operation $u$ the two equations are
$$
 u_S(h\bar x)=h(u_R(\bar x)),\qquad
 j(u_S(\bar y))=u_{R'}(j\bar y).
$$
The second follows by evaluation of names. In the first the current
extension is the prescribed forecast, and the tag equation holds for
every return by $jh=k$ and preservation of the root operation. Thus it
holds by forced equality. As in the linked calculation this gives
substitution and beta on whole outputs. For eta take all sections of
the two tables, including sections at arbitrary site arguments. The root
identities transfer to the tags.

At $R$ differences of relations are detected currently or after an
entrance. At $S$ a difference of tags is detected on a return, possibly
followed by one entrance. Each nonzero forcing condition can be realized
in this test. Consequently the relation order at $R$ is inclusion now
and forced inclusion of the forecasts, as is also seen by computing
intersection. At $S$ it is inclusion now and forced comparison of the
tags in $R'$. Necessity is equality of the proposition to top. At $R$
this says that both the current bit and the forecast are full. At $S$
it says that the current bit is full and the tag is forced to be top.
These tests apply with parameters.

## Choice, joins and weak rigidity

For Modal Well-Ordering take any well-order of the root domain and
a name for a well-order of the full site domain. The two bits of the
well-order assertion are full. For Functional Choice choose whole output
relations for all inputs at the root. Use their current rows for the
current sections and their forecasts for the sections at the corresponding
$h$-images, taking empty sections elsewhere. The named injection makes
this a single forecast table, as in the
[selector argument](principal-entrances-with-lifted-returns.html#prescribing-a-selector).

For a family at $R$ take the union currently and the name of the union
of its forecasts, indexed by the original family. At $S$ take the current
union and a name for the join at $R'$ of the evaluated tags of the
current family. The root calculation applies there by transfer. These
are least upper bounds by the two comparisons above. In the name
calculation, if every fixed member is forced below a bound, the bounded
universal over the check name for the family has full Boolean value.
Complements give meets.

For a field $E$ at $R$ put
$$
 K_E=(E,\ \text{the name of }h[E]).
$$
Each member is accepted necessarily, and every relation necessarily
accepting each member contains both rows. This is exactly weak rigidity.
At $S$ take for $T$ the relation
$$
 K^S_T=(T,\ \text{the name of }K'_{j[T]}).
$$
Here $K'$ is the same root construction at $R'$. The set $j[T]$ is the
direct image obtained by evaluating the tags of the members of $T$.
A tester necessarily accepting each member of $T$ has a tag forced
to accept necessarily every member of this direct image. By the root
calculation it is forced to contain $K'_{j[T]}$. Conversely each member
persists by the same calculation. These proofs include the nullary case.
They hold at the root and are forced at the site, giving both boxed
schemas. Two weakly rigid copies of the same current field are equal
by testing them against one another.

## The omitted individual and the new subset

Suppose $Y$ at $R$ has all individuals as its current field. Whatever
its forecast, its extension at $S$ is some $T\subseteq\kappa$. The
tester $K^S_T$ necessarily accepts each member there. But at $R'$ the
predicate $Y$ has become $k(Y)$, with current field $k(\kappa)=\kappa_1$.
The tester has field $j[T]\subseteq\kappa$. Thus the individual $\kappa$
refutes the inclusion. **No** such $Y$ is inextensible. Taking $Y=K_\kappa$
also refutes Tame Rigidity.

In contrast, take $F=K_\omega$. For every $a\subseteq\omega$ at a root
we have $k(a)=a$ by fixation of the integers and $\omega$. Thus
$h(K_a)=K^S_a$, with tag naming $K'_a$. This proves rigidity of $K_a$,
since weak rigidity holds here and is forced at the site. Even for
a new $b\subseteq\omega$ at $S$, $K^S_b$ is rigid. It is weakly rigid
there and its tag is forced to be rigid by the root argument applied
at $R'$ to **all** its subsets of $\omega$.

For either power of $F$, every current member is a weakly rigid
subpredicate, hence $K_a$ for its current subset $a$ of $\omega$.
If $b$ is a new Cohen real then $K^S_b$ belongs to both powers at $S$
and is the image of none of those members. For each power the tester
$K_E$ on its current field $E$ accepts each current member necessarily
and misses $K^S_b$ at the site. This refutes weak inextensibility of
each power.

## Propositions and the continuum

The root algebra of propositions is the product of the two-element
algebra and the Boolean completion of $Q$. Below the proposition with
empty current bit and full forecast every nonzero part splits by a fresh
Cohen bit. Thus Atomicity fails at $t$.

At $R$, $\omega_1=\kappa$ and CH holds. The collapse is $\kappa$-cc by
thinning finite domains to a sunflower and fixing the root values.
Every nice name for a real then uses boundedly many coordinates below
$\kappa$, and inaccessibility bounds the number of such names by
$\kappa$. All smaller infinite ordinals have become countable.
At $S$ the ccc forcing $Q$ preserves cardinals and adds $\mu$ distinct
reals, so CH fails. At type $et$ both universes have room to label the
numbers and reals, since every subset of the individuals is a current
extension. All relations on the labels are available as current
extensions. Thus the two real structures compute their respective
universes' answers to CH, which is a second-order analytical sentence.

## Putting the steps together

The following details justify the bounded use of embeddings, including
evaluation on new parameters. For a set $X$ of data at the first step
store the graph of $e$ restricted to $X$. At shift $l$ use
$$
                         e^l(e\!\upharpoonright X)
$$
on $e^l(X)$, taking larger bounded sets as needed. These graphs agree on
overlaps by transfer of restriction. On $e^l(x)$ the value is $e^{l+1}(x)$.
Transfer the whole assertion about the tables and graphs, including its
universal quantifiers over the domains. This is what gives the next step
on parameters outside the image. The corresponding assertion about
fixing initial collapse conditions transfers too.

For precision take a many-sorted first-order theory with a level for
each successive root and site, starting with one root. Give each level
worlds, typed domains over them, current evaluations and operations
for terms. Include edges to the next level with transport functions.
Require the local term clauses, commutation on edges and detection of
every difference of relations at distance at most two. Require the stated
signs, using equality to top for necessity. Failures of schemas use the
particular instances above. There is no last-level axiom.

A finite selection uses finitely many levels, types and terms. Include
the required subterms, argument types and two further levels for each
detection test. In the sign calculations use enough further steps to
evaluate the named operations, for instance the weak rigidity calculation
at the next root when checking $K^S_T$. The dependency order is finite.
Lower argument domains precede each root domain, which precedes the site
domain at that type. The operations on proper subterms precede the root
operation, which precedes its use on tags.

Every fixed finite set of these calculations fits below sufficiently
many successive $\kappa_i$. Indeed $e$ restricts to an elementary map
$V_{\kappa_i}\to V_{\kappa_{i+1}}$ by relativization. Start with a bound
above the initial forcings. Inside an inaccessible bound, forming products,
powersets, covering names, mixtures and the forcing comparisons on the
indicated sets stays within the bound. For $X\in V_{\kappa_i}$ its image
and the graph on $X$ fit in the next bound, the graph being a subset of
$X\times e(X)$. Take another bound when storing a restriction on a whole
rank segment. Each further shift costs only finitely many such bounds.
Choose $n$ with room for this finite calculation.

Take a countable elementary substructure of a sufficiently large regular
$H_\Theta$ containing these data and forcing calculations and collapse it.
Start with an initial generic and include all successive generic choices
over the corresponding countable structures. This realizes each nonzero
condition needed for detection. It gives the chosen finite requirements.
Compactness supplies all levels simultaneously.

Use finite paths, including identities, as arrows. Replace each relation
by its profile of extensions along all paths on arbitrary destination
tuples. Detection makes this faithful, and commutation gives precisely the
sections and abstracts of the profiles. Thus equality to top tests truth
on every path. In particular the profiles of abstracts of H-equivalent
formulas coincide. This gives an action model of C on the fixed relational
types. The signature can be interpreted throughout by zero and top.
