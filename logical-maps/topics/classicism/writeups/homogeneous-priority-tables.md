# Least-priority tables with homogeneous tails

OpenAI Codex, prompted by Daniel Kodsi, 24 December 2026. The argument
against Relational Choice is by GPT-6.3 Astra (OpenAI), prompted by
Daniel Kodsi, 24 December 2026.

In ZFC there is a model of C satisfying, simultaneously,

* necessary Boolean Completeness at $t$,
* necessary Atomicity at every relational type,
* necessary Finite Weak Inextensibility at every finite argument tuple, and
* the necessary Axiom of Infinity at $t$.

In particular Finitude fails. We give the direct term interpretation, as
in [[priority-profiles]]. In this version a word of entrances remembers
only the first letter of least priority index. A single free ultrafilter
makes each scalar row a bit. Order symmetries make arbitrary admitted
unions of those rows eventually constant. For the weak inextensibility
test, an earlier priority reads a tuple independently of the particular
later entrance just taken.

## Priorities and supports

Let $I=\omega_1\times\mathbb Q$ in lexicographic order and $G$ be its
order automorphism group. Write $G_c$ for the pointwise stabilizer of
$\{i:i\le c\}$. Every bounded initial segment is countable and every
countable subset of $I$ has a strict upper bound. Moreover $G_c$ is
transitive on $(c,\infty)$. For $i,i'>c$ take $d$ above both. Map
$(c,i)$ onto $(c,i')$ and $(i,d)$ onto $(i',d)$ by order isomorphisms
of countable dense orders without endpoints, send $i$ to $i'$, and fix
the points outside $(c,d)$.

In a $G$-set an object is supported if some $G_c$ fixes it. The action
on a finite tuple is componentwise. On sets the action is by direct
image, so support of a set only requires setwise invariance. A finite
or countable collection of supported objects has a common bound for
their supports. In particular its members are then all fixed by the
same $G_c$.

Fix a free ultrafilter $U$ on $\omega$. There is an entrance $H_{i,n}$
at each $i\in I,n\in\omega$. The empty word is the identity. A nonempty
word reduces to the first occurrence of a letter of least index. Thus
$$
 H_{i,n}H_{j,m} =
 \begin{cases}
 H_{i,n} & i\le j,\\
 H_{j,m} & j<i.
 \end{cases}
$$
This reduction respects concatenation, since one can first reduce
each of two consecutive blocks and then compare their winning letters.
An automorphism of $I$ moves the first index only.

## Domains and equality

Take a single individual with trivial action. Recursively, at type
$\tau=\sigma_1\cdots\sigma_l t$ let $A=\prod_{a=1}^l D_{\sigma_a}$
with its tuple action, a singleton for the empty tuple. A raw relation
profile $p$ has entries
$$
 p(\epsilon),\quad p(i,n)\quad(i\in I,\ n\in\omega)
$$
which are supported subsets of $A$. For some $c$ and every $i>c$ and
every $n$ require $p(i,n)=p(\epsilon)$. Otherwise the entries are
arbitrary. Read $p(w)$ on a word by reduction. The class $[p]$ in
$D_\tau$ identifies two profiles iff their current sets at $\epsilon$
are equal and at each $i$ their **entire** sets agree for $U$-almost
every $n$. The large set may depend on $i$. Put $E([p])=p(\epsilon)$.
Thus the current extensions are precisely the supported subsets, by
constant profiles. Truth at $t$ means current membership of the empty
tuple.

The action is $(gp)(gw)=g[p(w)]$ on sets of arguments. It preserves
admission since $gG_cg^{-1}=G_{gc}$, and it preserves the equivalence
relation and descends to classes. Each raw profile is itself supported.
Indeed take a bound above its cutoff and the supports of its current
entry and all entries at or below its cutoff. There are only countably
many such entries. Fixing the resulting initial segment fixes all
their indices and all those sets. On later indices the common current
entry is fixed too. Hence every object of every domain is supported.
In particular singleton extensions and singletons of tuples are
admissible.

The residual $p_w(v)=p(wv)$ at $H_{i,n}$ has current entry $p(i,n)$,
the original rows of indices $j<i$, and the constant entry $p(i,n)$
at every $j\ge i$. It is an admissible raw profile. On individuals use
the identity. If $p,p'$ represent the same object, then at each $i$
$$
 [p_{H_{i,n}}]=[p'_{H_{i,n}}]\quad\text{for }U\text{-almost every }n.
$$
Indeed one needs only $p(i,n)=p'(i,n)$ in addition to their existing
agreement row by row below $i$. No single entrance is assumed to give
a map on classes. For finitely many parameters intersect their large
sets at each $i$. If $i$ is beyond every parameter cutoff, the raw
shifts themselves equal the original profiles for every $n$.

## The interpretation of C

Take raw representatives $a$ of the finitely many free parameters.
Write $[a_w]$ for the tuple of their classes after shifting by $w$.
For any equivariant function $f$ of these classes into the supported
subsets of some argument domain, the profile
$$
                 w\longmapsto f([a_w])
$$
is admitted. It respects reduction, and a common cutoff for the
parameters suffices. Changing representatives preserves its class by
the preceding residual calculation. Even when $f$ forms a set by
ranging over a whole domain, agreement of the shifted parameters
gives equality of the entire output set. Equivariance of a set-valued
rule on a finite tuple already guarantees support of the output, by a
common support for the input tuple.

For a term $M$ use $P_M(a)$ for the chosen raw denotation and
$\llbracket M\rrbracket_{[a]}$ for its class. Variables use the given
representatives. Logical constants have constant profiles with the
ordinary current extensions. In particular identity is the diagonal
of the class domain, the universal quantifier tests fullness of
the current extension, and negation and conjunction use current
truth. These extensions are invariant. Identity defined instead by
indiscernibility gives the same test by supported singletons.
Interpret signature constants by the individual or the full relation.

For application and abstraction define the raw profiles by
$$
\begin{aligned}
 P_{MN}(a)(w)
   &=\{\bar z:(\llbracket N\rrbracket_{[a_w]},\bar z)
        \in E(\llbracket M\rrbracket_{[a_w]})\},\\
 P_{\lambda x.M}(a)(w)
   &=\{(b,\bar z):\bar z\in
        E(\llbracket M\rrbracket_{[a_w][x:=b]})\}.
\end{aligned}
$$
The second rule ranges over all literal $b$ of the indicated type.
By simultaneous induction these rules give admitted profiles,
well-defined classes and equivariance. In detail, $E$ commutes
with the action. For application use equivariance of both terms.
For abstraction the transformation $b\mapsto gb$ is a bijection of
the full quantified domain, and the body transforms equivariantly.
So the displayed sets are equivariant functions of the shifted
classes and the preceding observation applies. Finally
$(ga)_{gw}=g(a_w)$, proving equivariance of the resulting profiles
and their classes. This argument does not require a common support
for all bound arguments.

For these representatives $P_M(a)_w=P_M(a_w)$, directly from
concatenation in the two displayed rules, and immediately for variables
and constants. Substitution now follows by induction, using that
identity for the term substituted under an abstraction, after renaming
bound variables. In beta conversion the section of the abstract at
each word is the body's extension with the supplied argument shifted
to that word, exactly the extension of the substituted term. For eta,
taking all sections on a fresh argument recovers the original extension
at each word. Equality is literal equality of classes and current truth
has the ordinary classical rules, including unrestricted quantification
over the specified domains. This validates H. If H proves a biconditional,
the two formulas agree under every assignment, in particular every
shifted outer assignment with every tuple of fresh bound arguments.
Their abstracts therefore have equal profiles. This validates Logical
Equivalence and hence C.

Necessity means equality to top. By the transport identity above,
$\Box\varphi$ holds just when $\varphi$ holds now and, at each $i$,
holds for $U$-almost every $n$ under the shifted parameters. In
particular $F\le X$ means inclusion of current extensions and, separately
at each row, inclusion of entire extensions for $U$-almost every $n$.
For $\Box X[\bar a]$ one instead tests membership of the shifted tuple
$[\bar a_{H_{i,n}}]$ in $X(i,n)$, as well as current membership. Every
true closed sentence is necessary since its free parameter tuple is empty.

## Scalar completeness and relational atoms

At $t$ every row is a single bit modulo $U$. Thus propositions correspond
exactly to functions $I\to\{0,1\}$ constant on a tail, ordered pointwise.
The tail value is the current bit. Every such function is admitted by
making each row constant in $n$. The action of $G$ is reindexing.

Let $X$ be any admitted property of propositions. Its current extension
is invariant under some $G_c$. Take the ordinary pointwise union of the
functions in this extension. The union is invariant under $G_c$, so by
transitivity constant on $(c,\infty)$. Hence it is an admitted proposition.
It is the least upper bound by pointwise order, including at the tail.
This proves Boolean Completeness at $t$ by duality. The argument uses
support of the family as a set, without a common bound on the cutoffs
of its members.

At any relation type a nonzero $F$ has an index $i$ with $F(i,n)$
nonempty on a large set of $n$. Indeed a nonempty current set also
occurs on every row above the cutoff. At that index retain a singleton
from each nonempty set, and put empty sets at every other entry,
including the current entry. These singletons are supported since
every tuple is supported, and the resulting profile is admitted with
cutoff $i$. It is an atom below $F$. A subelement is zero away from
this row, and at the row it is almost everywhere either empty or
the chosen singleton. The ultrafilter makes one of these alternatives
hold on a large set. Thus Atomicity holds at all relational types.

## Weak inextensibility

Fix a relation $F$ with infinite current extension $E$. Choose distinct
$b_n\in E$ for $n\in\omega$, using raw representatives of their tuple
components. Choose $k$ above the cutoffs of $F$ and of every component
of every $b_n$, and $j>k$. Such a $k$ exists since the tuple is finite
and there are only countably many $b_n$. Every $H_{k,m}$ fixes these
chosen representatives, and $F(j,n)=E$ for every $n$.

For any raw tuple $a$, there is **at most one** $n$ with
$[a_{H_{j,n}}]=b_n$. Indeed if this equality holds, shifting both
representatives at $H_{k,m}$ gives equal classes for $U$-almost every
$m$. The earlier index wins, so for all those $m$,
$$
       [a_{H_{k,m}}]
       =[(a_{H_{j,n}})_{H_{k,m}}]=b_n .
$$
Two different hits would force two distinct $b_n$ to agree by intersecting
the two large sets. The argument works for every raw tuple, including
representatives with cutoffs above $j$.

Take $X$ full everywhere except at row $j$, where $X(j,n)$ omits just
$b_n$. These entries are supported, and the profile has cutoff $j$.
For every current tuple $a$ we have $\Box X[a]$, since the possible
exception at row $j$ is at most one index and $U$ is free. Yet
$F\le X$ fails, since for every $n$ the tuple $b_n$ belongs to
$F(j,n)$ and fails $X(j,n)$. This refutes weak inextensibility of $F$.

Finally, internal finiteness is exactly finiteness of the current
extension. The ordinary finite Frege numerals count the respective
finite sizes by induction. The set of all these numeral denotations
is invariant because each is a closed logical term, so its constant
profile is available. It is inductive, hence contains every internal
finite cardinality. This proves Finite Weak Inextensibility, including
the empty tuple. The scalar domain contains the distinct single-row
propositions for all $i\in I$, giving Infinity at $t$ and refuting
Finitude. All the positive claims pass to their necessitations by
the closed-sentence observation above.

## Three forms of choice

**Relational Choice fails.** Let $a_i$ be the scalar with its sole
positive bit at $i$, and put $A=\{a_i:i\in I\}$. On $D_t$ take the
relation
$$
 R=\{(a_i,a_j):i<j\}\cup\{(x,\bot):x\in D_t\setminus A\}.
$$
Since $ga_i=a_{gi}$ and the action preserves the order and bottom,
$R$ is invariant. Its constant profile at type $ttt$ is serial at the
empty word. If a functional subrelation existed, its current extension
$T$ would be fixed setwise by some $G_c$. For $i>c$ there would be a
pair $(a_i,a_j)\in T$ with $j>i$. Choose $j'>j$. Transitivity of $G_i$
above $i$ gives $g\in G_i\subseteq G_c$ sending $j$ to $j'$. Hence
$(a_i,a_{j'})\in T$ too. The two output propositions are distinct
classes, contradicting functionality. This uses only support of the
current extension, whatever the other rows of the proposed selector.
The negation of this instance is a true closed sentence and so is
necessary.

**Transversal holds.** At every property type take the classes with a
constant representative. This set is invariant, so its constant
profile is admitted. For every current extension there is exactly one
such class, since two constant profiles agreeing currently agree
everywhere.

**Intensional Choice holds.** Represent a necessarily instantiated
property by $F$ with cutoff $c$. Choose one current member and repeat
its singleton at every entry above $c$. For $i\le c$ choose a singleton
in each nonempty $F(i,n)$, leaving empty entries empty. This takes at
most countably many additional choices. Each singleton is supported.
The new profile lies below $F$, and it has a unique instance currently
and at $U$-almost every column of each row, as required.

## Signature and modal laws

The closed-sentence argument proves No Contingency for the whole
signature, since even the nonlogical constants have uniform profiles.
Independence fails at the instance with no arguments. A relational
constant exists by the signature convention and denotes the same
class as the pure top of its type.

Choose scalar representatives constant in the column index. Append a
last position $\epsilon$ to $I$ for the current bit. At priority $i$ a
residual retains the earlier bits and repeats bit $i$ from then on.
Thus at any position $i$, including $\epsilon$, a box on such a
proposition tests precisely the bits through $i$.

* **.3** holds. If both disjuncts failed there would be positions
  satisfying $\Box p\land\neg q$ and $\Box q\land\neg p$, respectively.
  The box at the later position rules out the negation at the earlier
  one.
* **Truths are ND-necessary.** For a truth $p$ let $q$ indicate a final
  segment containing $\epsilon$ on which $p$ holds, starting above a
  cutoff for $p$. Everywhere below that segment $q$ is impossible.
  This witnesses $q\land\Box(\Diamond q\to p)$.
* **McKinsey and Irrecoverability fail.** Let $p$ alternate on the
  negative integers of the first rational block and be true elsewhere.
  Both values occur below every position, giving $\Box\Diamond p$
  and $\neg\Diamond\Box p$. For Irrecoverability take any position $i$
  with bit true. Choose $k<j<i$ with bits true at $k$ and false at $j$.
  In the evaluation at $i$ the quantifier over $q$ ranges over the
  whole scalar domain. Take a fresh local truth indicating the segment
  strictly above $j$. After shifting first to $j$ and then to $k$,
  this $q$ is impossible, while $p$ has become true again. This
  refutes the required $\Box(\neg p\to\Box(p\to\Diamond q))$ at $i$.

There are no self-atoms at any relational type. Whenever a residual has
a current instance, its extension is nonempty on a tail. Mask it by a
single priority in that tail. This gives a nonzero proper part, since
a different priority in the tail remains outside the mask. A nonzero
profile has an occupied row on a large set of columns, and on all of
those columns the instantiated residual thus fails the atom test.
Consequently every self-atom is a strong atom vacuously.

## Infinity and analysis

There is only one individual under every shift. The two-individual
instance of the Infinity Schema fails and the numeral two at $e$
cannot possibly count a property, refuting Potential Infinity there.

In a current number structure the finite iterates of zero form an
admitted property, since countably many elements have a common
support. Induction and the successor axioms therefore give exactly
the standard numbers. In a real number structure choose a common
support for the structure and these numbers. Its stabilizer fixes
each real, since its number members determine it uniquely. Every
subset of the numbers and every finite-arity relation among the
numbers and reals is then supported and available by a constant
profile. Fullness and extensionality give exactly one real per subset.
All the structures therefore agree on second-order analytical
sentences. At each type one of the two closed universal readings
is true, both if no structure exists. No Contingency gives Necessity
of Second-Order Analysis.

At $t$ take two disjoint, bounded, countably infinite sets of
priorities. Use singletons from the first for numbers and indicators
of subsets of the second for reals, identifying each set of
priorities with the natural numbers. A single stabilizer fixes all
these objects pointwise, so the fields, successor and membership
relations are admitted. Thus a real number structure exists. A rigid
one would have an infinite weakly inextensible number field, contrary
to Finite Weak Inextensibility. This refutes Analytic Necessitism at $t$.
