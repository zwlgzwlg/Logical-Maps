# Two stacks with a return to the ground

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 26 December 2026.

A relation at the starting point $A$ has an arbitrary current extension and a
forecast of its extension at $B$. A relation at $B$ remembers a whole $A$-value.
Changing what counts as equality at $B$ separates three uses of choice.
An extra point $C$ separates the ability to refine a single property at $A$
from the necessity of this ability.

| Comparison of local rows | Comparison of returned values | Consequence at $A$ | Failure at $A$ |
|---|---|---|---|
| Boxed | At one atom | Modalized Relational Choice and Gallin Extensional Comprehension | □Transversal Choice |
| Boxed | Equality | Modalized Relational Choice and Functional Choice | □Transversal Choice |
| Current | Equality | Functional Choice and □Intensional Choice | □Relational Choice |
| Current, with $C$ | Equality | Functional Choice and Intensional Choice | □Intensional Choice and □Relational Choice |

All four have [[countable-boolean-completeness-r]] at $A$. We work in ZFC.
Section numbers refer to [Realizability: two stack bottoms](realizability-two-stack-bottoms.html)
by Branden Fitelson with Claude Opus 5.6 (Anthropic) and GPT-6.3 Astra (OpenAI).

## Combining countably many proofs

Use §§1–6 with $\kappa=2^{\aleph_0}$, $W=\kappa^++1$, the new top constant
$c_{\kappa^+}$ in place of $c_{\omega_1}$ and $\kappa^{++}$ in place of
$\omega_2$ in the bounded-set codes of §10. Add inert standard constants $d_n$
for $n\in\omega$. For each sequence $f$ of closed standard programs already
formed, add a standard constant $C_f$ with the step
$$
 C_f\star[d_n]\pi\ \longrightarrow\ f(n)\star\pi.
$$
Test the tag syntactically. Iterate the extension through the countable ordinals.
Every countable sequence in the union appears by some countable stage. Each
constant is a single symbol, so programs remain finite expressions. There are
at most $\kappa$ standard programs since $\kappa^\omega=\kappa$, and $\kappa^+$
programs in all. The new step is deterministic, commutes with change of bottoms
and introduces no bottoms, tokens or testers. Thus §1 still gives consistency.

The proof of least elements in §4 uses the same final-segment rule at each
nonzero ordinal up to the new top. Listing (§5) still fits into $W$.
In §6(1) use a ground index set of size $\kappa$ for the standard programs
with the same predicate $N(v)=\neg\mathbf T(V(\theta_v))$. The two realizers
there do not depend on the index sort. Each value among the candidates in
§8 has rank below $\kappa^+$, since there are at most $\kappa$ candidates.
In §10 any list of length $|W|$ is bounded in the new larger regular order.
Thus we still have canonical representatives for classes defined by an
auxiliary box, and no definable transversal, even with parameters, of
$$
 z\equiv z'\quad\Longleftrightarrow\quad X_z=X_{z'}
$$
on the bounded-set codes $D(\mathcal C)$.

Here is what the new instruction adds. For a sequence of auxiliary formulas
$P_n(u)$ on the same arguments, let $D_*(u,p)$ have the ground tests
$$
 \bigcup_{n<\omega}\{[d_n]\pi:\pi\in\lVert P_n(u)\to\mathbf T(p)\rVert\},
 \qquad J(u)=\forall p\,(D_*(u,p)\to\mathbf T(p)).
$$
The variable $p$ ranges over sets of stacks. As in §2, the indicated ground
test function supplies the formula. For every $n$, $P_n(u)\to J(u)$ is valid
by $\lambda x\,v.v\,d_n\,x$. Conversely, if every
$H(u)\to(P_n(u)\to Q(u))$ is valid, so is $H(u)\to(J(u)\to Q(u))$.
Choose standard realizers $f(n)$ of the former implications, uniform in $u$.
Use $\lambda h\,v.v(\lambda d.C_f\,d\,h)$, instantiating $p$ by the tests of
$Q(u)$. On a test beginning with $d_n$ the argument supplied to $v$ runs
$f(n)$ with $h$ on the remaining test. This proves the universal property
needed for joins under common hypotheses $H$.

## The points and their domains

Use all first-order models $M$ of auxiliary validity, with a free parameter
$o$ of sort $2$ satisfying $G(o)=(o\ne0\land o\ne1)$. Such assignments exist by §3.
Write $[G]P=\Box_0(G(o)\to P)$ for the guarded §6 box. It obeys S4 at these
assignments. An implication true at all such assignments, including with free
parameters, is valid under $G$ by §2. We may therefore box it, retaining any
hypotheses that imply their own guarded boxes. Write $x=_a y$ when
$a\le[x=y]$, taking $a=o$ for the first setting and $a=1$ in the others.
This equation respects ground functions and persists, as does its negation.
Indeed every characteristic is one of $0,1,o,\bar o$, and an equation to any
one of these values persists.

Here $C$ denotes the optional intermediate point when used as a point label.
The domains $A_\sigma$ are ground sets. For $B$ and, when present, $C$ use
raw ground sorts $S^U_\sigma$ ($U=B,C$) via their interpretations in $M$.
Take $A_e$ a singleton and $S^U_e=\mathcal C$ with actual auxiliary equality.
The **tag** $\ell$ of each such individual is the unique ground individual.
Entrance $h_U$ from $A$ sends that individual to a fixed code, the same at both
points. In the last setting each index $z$ gives a map $k_z$ from $C$ to $B$,
the identity on individuals.

Proceed by types. For $\tau=\sigma_1\ldots\sigma_r t$, including $r=0$, put
$$
 L^U_\tau=\mathcal P(\Pi)^{\prod_i S^U_{\sigma_i}},
 \qquad
 E^U_0(P,Q)=\forall u,v\,
   (u\sim_U v\to(\mathbf T(P[u])\leftrightarrow\mathbf T(Q[v]))).
$$
Here $\Pi$ is the stack set and $\sim_U$ on tuples uses the already defined
lower comparisons. Put $E^U=[G]E^U_0$ for boxed comparison and $E^U=E^U_0$
for current comparison. A forecast at $U$ is a ground function
$P:2\to L^U_\tau$ with $G(o)\to E^U(P(o),P(o))$ valid. Identify two such
functions by validity of $G(o)\to E^U(P(o),Q(o))$. These tests involve only
sorts already formed. Adjoining further sorts and ground functions leaves
the tests of existing formulas unchanged.

An element of $A_\tau$ consists of a subset of $\prod_i A_{\sigma_i}$ together with
one forecast class for each $U$. Choose representatives $P_F^U$ in the
ground. Now form the later sorts.

* At $B$ use $S^B_\tau=L^B_\tau\times A_\tau$, with comparison
  $E^B(P,Q)\land b=_a c$ on $(P,b),(Q,c)$. The second entry is the tag.
  Put $h_BF=(P_F^B(o),F)$.
* In the last setting use
  $S^C_\tau=L^C_\tau\times(L^B_\tau)^{\mathcal C}\times A_\tau$.
  Compare the local rows by $E^C$, the tags by equality, and the middle
  entries $R,R'$ by $\forall z,z'\,(z\equiv z'\to E^B(R(z),R'(z')))$.
  The map $k_z$ takes the row at $z$ and retains the tag. Entrance uses
  $P_F^C(o)$, the constant family with value $P_F^B(o)$, and $F$ as tag.
  Hence $k_z h_C=h_B$.

These comparisons are partial equivalences by the tuple comparisons, with
the guarded box rule in the boxed cases. Take self-related values modulo
comparison. Equivalent indices give the same map. The tag sort is $D(A_\tau)$,
so a tag need not be an original ground value. Entrance of each **fixed**
ground value is validly self-related under $G$. We need no uniform assertion
of this for varying internal tags.

## Interpretation of terms

Truth at $A$ reads the current extension. At $U$ it reads $\mathbf T$ of
the local entry. Application at $A$ takes the current section and, for each
forecast, the section at the entered argument. At $U$ take the local section
at the whole raw argument and apply the tag to the argument's tag by the
ground application. At $C$ take the section at index $z$ using $k_z$ of the
argument. These operations respect the comparisons by specialization,
using persistence of relatedness for boxed comparison.

Compute the ground and later operations together by induction on terms.
The tag of a later operation is always the ground operation on the tags.
Use the usual truth clauses at each point, testing identity by the whole
comparison and quantification on all self-related arguments. Section 2
supplies the local test tables for these clauses. At $A$ use the same
later tables for forecasts. Use top relations and the fixed individual
for the signature.

For abstraction collect the local tables of the body at fresh raw arguments
and all remaining tuple entries. At $A$ use the current body on ground
arguments and take those later tables with the free parameters entered.
At $C$ take the $B$ computation on parameters moved by $k_z$ for its row at
$z$. The function of $z$ exists jointly by §2. The local calculation uses
only previously computed body operations. After forming the ground abstract,
use it on the tags to complete the later abstracts.

For related assignments the body gives agreement on related fresh arguments.
In the boxed cases put this calculation under $[G]$ with the persistent
hypotheses of relatedness. In the current cases the calculation is at the
assignment itself. At equivalent indices the moved parameters are related at
$B$, giving exactly the indexed comparison. Tags agree by ground congruence.
On fixed entered parameters the same reasoning gives admissibility of the
forecasts, and the interpretation of each term agrees with entrance of its
ground value since $\ell h_U x=x$. At the intermediate point use also
$k_z h_C=h_B$.

Substitution and both conversions now follow by sections. In the abstraction
step compare the substituted bodies at fresh related arguments. On indexed
rows use the $B$ law, since $k_z$ commutes with the operations by their
definition. The resulting ground identity transfers to the tags as a ground
equation. This gives BBK models. For Logical Equivalence an H-equivalence holds
under all assignments in these models. Thus the local bodies agree on related
tuples, validly under $G$ and admissibility. Box as above where required.
This gives agreement of forecasts and, with current agreement at $A$, a
ground equation for the abstracts. That equation also gives equality on
internal tags. Together with local and indexed agreement it proves the
abstract identity at the later points too. This verifies C.

Comparison with top gives the following necessity tests.

* At $A$, require truth here and truth on entrance at every later point in
  every guarded assignment. In the boxed cases this already gives the
  required guarded box, by uniform validity.
* At $B$, require the tag to equal ground top modulo $a$, and require local
  truth under $[G]$ in the boxed cases or current truth in the others.
* At $C$, require current truth, top tag and truth at $B$ under every $k_z$.

Distinct ground values have equality characteristic zero, so their tags
remain distinct on entrance. This proves [[distinctness-necessary-r]] at
$A$. In particular $p\ne\top$ gives $\Box\neg\Box p$, hence
$\Box(\Box p\to q)$. Otherwise $\Box(\Box q\to p)$. This gives [[modal-dot-three]].

## Joins at the ground point

All current subsets at $A$ are available, for instance with empty forecasts.
The finite iterates of zero thus form an available inductive set. The Frege
counting field at any type is externally at most countable, so the same
is true of any field injecting into it. Use bottom for the empty join.
Otherwise enumerate the values $F_n$, allowing repetitions.

Take the union of their current extensions. For each forecast separately
use $J$ above with $P_n$ testing the $n$th forecast on the raw tuple. With
the guard and relatedness of $u,v$ as common hypotheses, each $P_n(u)$
implies $P_n(v)$ and hence $J(v)$ uniformly. The new instruction gives
$J(u)\to J(v)$ under the same hypotheses. Interchange the tuples. Box the
comparison where required. This gives admissibility. Each $F_n$ is below
the resulting relation. For any upper bound take $Q$ to test its forecast
and take the guard and admissibility of the tuple as common hypotheses.
The order test gives every branch implication, hence the uniform implication
from $J$ to $Q$. This proves leastness, since current inclusion holds by union.
At $C$ the entered family remains constant at the joined $B$ row. The proof
requires countability only at $A$.

## Choice on a whole domain

At any later point we can name an invariant definable local extension by
the saturation of §7, assigning a fixed tag and any required constant family.
At $B$ the individuals are exactly $D(\mathcal C)$. The equivalence $\equiv$
therefore has a name, and a transversal would contradict §10, Lemma 6.
A well-order there would select by taking least members. Thus necessary
Transversal Choice and Modal Well-Ordering both fail at $A$.

In the boxed cases each comparison is equivalent under $G$ to a single
auxiliary box, since the tag equation persists. For a necessarily serial
relation take a current functional subrelation by ground choice. For its
forecast use §8 to take the least raw representative of each later input
and §§4–5 to take a successful admissible output there, as in §9. Saturate
the resulting graph. Its tests are one ground function of $o$ and the
entered relation. This gives an admissible forecast, functional and included
at every guarded assignment. Pair it with the ground subrelation. The test
for necessity at $A$ gives [[modalized-relational-choice-r]].

**One atom.** Given a ground extension $X$, use a relation $Y$ with that
extension and forecast $o\le[X(\ell u)]$ on the tags of the tuple.
Congruence modulo $o$ and persistence of both signs give admissibility.
For each ground tuple $x$, $Y[x]$ is literally top or bottom according to
membership in $X$, by the forecast at $h_B x$. Hence the ground inequalities
$$
 [X(x)]\le[Y[x]=\top],\qquad [\neg X(x)]\le[Y[x]=\bot]
$$
hold on all internal tags. Exactly one sign holds at $o$, so even on fresh
later tuples the persistent local sign agrees with the corresponding tag
modulo $o$. This gives [[gallin-extensional-comprehension-r]].

**Full return.** For any ground function $f:A_\sigma\to A_\tau$ with
relational output, use the current extensions of $f(x)$ and at each $U$
the forecast
$$
 \exists w'\,\big(w\sim_U w'\land
              \mathbf T(P^U_{f(\ell u)}(o)[w'])\big)
$$
on input $u$ and remaining tuple $w$. Related inputs have equal tags.
Saturation in $w$ gives congruence even if the table at an internal tag
was inadmissible. For $u=h_U x$ with fixed ground $x$, the table is the
valid forecast of $f(x)$ and saturation preserves its extension on admissible
arguments. This gives the required section at every forecast, with the
guarded box rule when applicable. Thus the output at $x$ is literally $f(x)$.
Ground choice of $f$ gives [[functional-choice-r]].

## Single requests under current comparison

At $B$, for each code $z$ give the property $U_z$ of its $\equiv$-class
one fixed bottom tag. Then $U_z=U_{z'}$ exactly when $z\equiv z'$.
Name the serial relation assigning to $U$ all individuals $z$ with $U=U_z$,
or all individuals when none qualify. A selecting relation would define a
transversal by asking whether $z$ is selected at $U_z$. Thus
[[necessary-relational-choice-r]] fails at $A$ in both current settings.

Nevertheless at $A$ each necessarily inhabited property has a necessarily
singleton refinement. Choose a current singleton. For the entered property
at each later point use §§4–5 with that **fixed** input and $o$ to find an
accepted admissible witness, then take as forecast the tests for being
related to that witness. No comparison of answers to different descriptions
is needed. At $C$ the entered request and the answer have constant $B$ rows
across all indices. The necessity test gives [[intensional-choice-r]] at $A$.

Without $C$, choose in the ground one such solution $s(F)$ per ground
property, defaulting elsewhere. The implication from the existence
proposition being top to the singleton-refinement proposition for $s(F)$
being top holds for every ground $F$. Its characteristic inequality transfers
to all internal tags. At $B$ take a current singleton of a necessarily
inhabited property and give it tag $s$ of the property's tag. Local truth
and tag equality give the required necessity there, proving
[[necessary-intensional-choice-r]] at $A$.

With $C$, form a property of individuals there with full current extension,
top tag, and row at $z$ accepting precisely the $y$ with $y\equiv z$.
This respects index equivalence and is necessarily inhabited.
A necessarily singleton refinement would give a single representative on
each row, equal on equivalent indices. Asking whether $z$ belongs to row
$z$ of this refinement would define the forbidden transversal with
parameters. Thus Intensional Choice fails at $C$, proving the last row
of the table.
