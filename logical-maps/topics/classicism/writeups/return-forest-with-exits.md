# Two kinds of exit from a return forest

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026.

We work in ZFC. The [full return forest](return-forest.html) gives BF at
the root and Finite Inextensibility necessarily. We preserve both facts
while adding two independent exits. One changes arithmetic and CH. The
other makes a propositional atom fail to be a self-atom. The latter exit
needs extra approximating observations because it does not satisfy BF.

## The arithmetic component

We first produce an old evaluation $E$ of C with one individual, local
BF at all types, and necessary Finite Inextensibility at all relational
types. We want $I_t$ there, a real number structure on propositions with
the opposite CH verdict from the ambient universe, and a single true
arithmetical sentence denied both on the canonical numbers at $t$ and in
that real number structure.

Here are details of the first-order argument giving these requirements.
Use the pure language. In a many-sorted first-order language include one
sort per type, application, a current truth predicate at $t$, and the
evaluation functions of every term in finite variable contexts. Include
the following recursive schemes.

* Require projection for variables, composition for application, renaming
  and substitution, the conversion equations, literal identity and the
  classical current clauses, including quantification over each whole
  local domain. These are first-order requirements. For example the
  application of the function evaluating $\lambda x.M$ at parameters
  $a$, to any $b$, equals the evaluation of $M$ at $(a,b)$.
* Require truth at every assignment of the theorems of C, including
  Logical Equivalence. One can enumerate finite proofs. Necessity has
  its definition as identity with top.
* Include the cardinality-one condition on $e$, the two schemas BF and
  necessary Finite Inextensibility, and $I_t$. Name a tuple forming a
  real number structure at $t$ and require the opposite CH verdict in
  that structure. For every ordinary first-order arithmetic sentence
  $B$, equate the truth of its canonical translation $B^t$ with that of
  the numerical translation in the named structure.

Call this theory $T$. The choice between CH and its negation is a
single fixed axiom, so $T$ is recursively enumerable either way.
Every $B$ for which $T\vdash B^t$ is true in the ordinary natural
numbers. To see this, force the opposite CH verdict. If CH holds,
add $\aleph_2$ Cohen reals by finite conditions, preserving cardinals
by the countable chain condition. Otherwise use countable partial maps
from $\omega_1$ to the old reals, ordered by extension. This countably
closed forcing adds no reals, preserves $\omega_1$ and supplies a
surjection onto the old reals.

In that forcing extension the full return forest, without any extra
exits, is a model of $T$ at its root. The independent first rows at
countably many letters already give continuum many propositions.
All current extensions are available. In particular we can use disjoint
labels for the ordinary numbers and all subsets of the numbers. Induction
and the comparison graphs have full current ranges, so CH in that
structure agrees with CH in the extension. The standard finite iterates
of zero at $t$ count the ordinary finite sizes, are distinct and form
an admitted inductive field, hence exhaust the canonical numbers. The
usual sum and product graphs are available and the recursion equations
give their ordinary values. Thus $I_t$ holds and the two translations
give the same standard arithmetic. This verifies the soundness claim,
since finite proofs and truth of a fixed arithmetical sentence are
absolute under forcing.

The true sentences of arithmetic are not recursively enumerable.
Choose a true $A$ with $T\nvdash A^t$. First-order completeness in the
**original** universe gives a model $E$ of $T+\neg A^t$. We will use
its term operations and current truth exactly as given. No extra
quantifier instances or subsets are added to its domains.

## The finite component

Let $L$ be the full one-object model on the two-element group with one
individual. Add a site $K$ with one individual and an identity, and just
one entrance $h:K\to L$, fixed under postcomposition by the involution.
Use full action tables on this two-site category. Equivalently a relation
at $K$ has a free current extension and an independent value at $L$ fixed
as a whole by both group elements. All domains are finite by type
induction. All current extensions are available, so Finite
Inextensibility holds necessarily. The scalar true precisely at $h$ is
an atom at $K$. Its $h$-image is top at $L$, true there and split by
the proposition supported just at the identity. Thus at $K$ an atom
fails to be a self-atom.

## Attaching the exits

Take the unrestricted version of the [return forest](return-forest.html),
with the following additional data. In the type recursion keep all the
forest extension tables on the **new** lower argument domains. At height
zero give a relation of type $\tau$ also

$$
 (e,k,(l_n)_{n\in\mathbb N})\in E_\tau\times K_\tau\times L_\tau^{\mathbb N},
 \qquad l_n=h(k)\quad\text{for all sufficiently large }n.
$$

These are entire old entities. Use ordinary equality of the sequence,
without quotienting. The exit data are unchanged by every ordinal word.
At positive heights inherit the data of the root ancestor. Every core
observation thus preserves them, including the exact lifts whose return
changes the ancestor by one ordinal letter. Individual transports are
unique. Use top relational names.

In detail, an ordinary root table prescribes a current extension at each
ordinal word $w$ and an entire tree of extensions indexed by finite
numerical words for each $(w,i)$ with $i<\omega_1$. At each $w$ the
whole residual is fixed by all but countably many next letters $i$.
Positive heights retain the parent, the current extension and a forecast
modulo agreement on a tree containing the empty word and cofinitely many
children of each retained node. The requirements on these data are
unchanged. For a term the new exit coordinates are its evaluations on
the projected parameters inside their respective components. This is
admissible because the finitely many parameters have one common
eventual threshold, and $h$ commutes with all term operations. In
particular at the limiting coordinate of an abstraction we take its
whole value on the old target domains, with arbitrary fresh arguments.

For the forest coordinates use the original observed-assignment
calculation. At a root word a finite assignment is unchanged by all
but countably many next letters. For positive forecasts, representatives
of a finite assignment agree in whole residuals on a common broad tree.
In both cases the agreements include the new coordinates. Hence the
same observations work for the entire output extension, uniformly for
all bound arguments. The calculation commutes with word restriction,
return and exact observation, and with forecast lifts on a broad tree
as in the full forest. This verifies substitution, the conversions and
the classical current clauses. For H-equivalent bodies the forest tables
of the abstracts agree on all observed assignments, and the exit
components agree by Logical Equivalence in their own interpretations.
Thus C holds. Equality with top tests every original observation and,
additionally, equality to top in $E,K$ and each copy of $L$.

## Local Barcan

Suppose every original argument necessarily passes the same predicate
$X$. All exact forest observations remain onto. To prescribe the residual
at one ordinal letter, assign the exit data of the desired residual to
the entire source and graft that residual after the first occurrence
of the letter. To prescribe a positive stack use the exit data of its
root ancestor and the same graft at the chosen letter. Along the
specified finite numerical path, change a representative forecast in
one immediate subtree at each step, leaving all earlier forecast classes
unchanged. This is the original surjectivity proof with the extra data
carried unchanged. Thus the universal passes at every root forest
coordinate.

Projection onto $E$ is onto at every type, so each $E$-argument
necessarily passes the projected predicate. **Local** BF there makes
the universal top in $E$. At $K$ surjectivity supplies the current
universal. For each $n$ the projection onto that copy of $L$ is also
onto, since any one $l_n$ can be prescribed. At that copy each argument
therefore necessarily passes. BF holds in $L$ because the group acts
by bijections. So the universal is top at every $L$ coordinate. For
large $n$ the projected predicate is exactly $h(X_K)$, proving the
missing universal at the entrance from $K$ too. Hence the universal
is top in every factor. This proves BF at the new root.

## Necessary Finite Inextensibility

Use the [positive-height omission](return-forest.html) with all exit data
top. Both the tester upstairs missing one tuple on return and the tester
here omitting a tuple at each chosen child satisfy the exit condition
because the top sequence converges to top. Thus each positive height
still satisfies Finite Inextensibility.

For an inextensible $F$ at height zero, choose one ordinal letter whose
restriction fixes $F$. Its exact first lift is inextensible, since all
the observations there are already covered by the root test, including
the unchanged exits. The lift has finite field and by weak
inextensibility lies below the finite disjunction of the haecceities of
its members. Returning gives a finite bound on the current field of
$F$. Current finiteness is ordinary finiteness throughout the forest by
full current extensions. The exit factors satisfy necessary Finite
Inextensibility by construction, so the result is necessary at the root.

## The disagreements

The independent first rows still give continuum many propositions at
the root, with every current relation available. Thus the root has
$I_t$ and satisfies $A^t$, and admits a real number structure at $t$
satisfying the numerical reading of $A$ and ambient CH or its negation
according to the ground truth. The $E$ coordinate has $I_t$ but denies
$A^t$ and has a real number structure giving the opposite answers on
both questions. Consequently Necessity of Arithmetic, Necessity of
Analysis and Non-contingency of CH all fail at $t$. The failure at $K$
also refutes necessary conversion of atoms to self-atoms at $t$.
