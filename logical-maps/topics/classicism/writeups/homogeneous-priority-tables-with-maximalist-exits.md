# Relational Choice and maximalist exits

The construction in §1 is due to GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026. It separates Relational Choice from the indicated principles in ZFC. Section 1A extends it with delayed labels. Throughout, quantifiers use the current extensions and identity compares whole intensional objects.

We use the following tests from the definitions. To disprove weak inextensibility of $F$, it suffices to find $X$ with $\Box X[\bar a]$ for every current tuple but $F\not\le X$. Weak rigidity additionally requires $\Box F[\bar a]$ for every current instance. Finite Weak Inextensibility implies the other three indicated finiteness principles by the defining implications between their antecedents.

## 1. Homogeneous tables with exits

Start with the priorities and word reduction of [Least-priority tables with homogeneous tails](homogeneous-priority-tables.html). Thus $I=\omega_1\times\mathbb Q$ lexicographically, $G=\operatorname{Aut}(I,<)$, and a support is a bound $c$ whose initial-segment pointwise stabilizer $G_c$ fixes the object. Countably many supports have a common bound. Each $G_c$ acts transitively above $c$, by the interval-isomorphism argument for countable dense orders. Fix a free ultrafilter $U$ on $\omega$. Nonempty words reduce to their first letter of least index, with letters $H_{i,n}$.

### Exit data

Take as individuals distinct tokens for all individual names and one additional token, with trivial action. For every consistent signature formula in Possibility+ and every tuple of these individuals satisfying its guard, take a Henkin interpretation $M_d$ of C making the formula true at a tuple of witnesses. Include the empty tuples. Furnish a map $h_d$ from the current individuals to its individuals taking the displayed tuple to the witnesses and the tokens of individual constants occurring in the formula to their interpretations. The guard makes these prescriptions compatible. Interpret the remaining individual constants at this exit by the images of their tokens, choosing unspecified images arbitrarily. This changes no truth required at the exit.

For clarity, the Henkin interpretations here need only the ordinary syntactic construction. Add fresh parameters for the free witnesses, extend the consistent theory by existential witnesses using fresh typed parameters, and complete it to a maximal consistent witnessed theory, iterating the witnessing construction so every formula is covered. Fresh-parameter generalization gives conservativity at each witnessing step. Use closed terms modulo provable identity in the completed theory, application by term application, and abstraction by substituting representatives of the free parameters into the abstract. Identity substitution makes these operations independent of representatives. The truth lemma follows by induction, with the witness property for quantifiers. Conversion and the C identities hold by construction. In particular no full-set interpretation or extra consistency assumption is needed. The exits form a set. Reinterpreting unused names preserves the logical laws, since these names have no nonlogical axioms.

### Domains and interpretation

At each relational type $\tau=\bar\sigma t$, put $A=\prod D_{\sigma_i}$, including the singleton empty product. A representative consists of

$$
 (p(\epsilon),p(i,n), (v_d)_d),\qquad v_d\in M_{d,\tau}.
$$

The sets in the table are supported subsets of $A$, with $p(i,n)=p(\epsilon)$ above some cutoff. Equality requires equal current sets, equality of entire sets almost everywhere in each row separately, and literal equality of all exit coordinates. The group reindexes priorities and acts on argument sets, leaving exit coordinates fixed. Every representative is supported: bound its cutoff and the supports of the countably many exceptional entries and the current entry. All supported current extensions are available.

Residuals shift the table by concatenation and **retain every exit coordinate**. At $H_{i,n}$ the new table has current set $p(i,n)$, unchanged rows below $i$, and constant rows $p(i,n)$ from $i$ onwards. Equivalent representatives give equivalent residuals for almost every column of each row. Individuals do not shift; their exit coordinates are $h_d$.

Use the usual invariant current logical extensions, constant through the table, with the logical interpretations at the exits. In particular identity tests equality of whole objects and quantification tests fullness of the current extension. Give relational signature names full constant tables with their prescribed exit interpretations.

For term formation use the application and abstraction rules of homogeneous priority tables. Explicitly, at word $w$ evaluate the outer parameters at their residual classes. For application take the section of the operator's current extension at the resulting argument; for abstraction collect the sections given by evaluating the body with the bound variable ranging over the entire current domain. At each exit take the interpretation of the term in $M_d$ on the exit assignments, including for abstraction the full local quantifier domain of that interpretation.

Here are the closure checks for this enlargement. Both table rules are equivariant functions of the shifted parameter classes: for abstraction one changes the bound argument by the group bijection. Their outputs are therefore supported. Above a common parameter cutoff all residuals are unchanged, giving the required tail. Changing representatives preserves the whole output set almost everywhere in each row, since only finitely many outer parameters need simultaneous agreement. No intersection over bound arguments is involved. The exit rules are independent of representatives and equivariant for their trivial action.

The chosen term representatives commute with residuals, by concatenation for the table and invariance for the exits. Substitution follows inductively, including under abstraction. Thus beta conversion holds by taking sections at each word, and eta by recovering all sections; both hold at the exits as well. Current truth is classical with literal identity and unrestricted quantification over the constructed domains. These facts validate H. An H-provable biconditional agrees on every shifted assignment and every fresh bound tuple, hence gives equal abstract tables; the exit abstracts agree by C there. This verifies Logical Equivalence and therefore C. Supported singletons also give literal identity if identity is expressed by indiscernibility.

### Maximalism and finiteness

A required possibility holds because its chosen exit makes the formula true: the negation cannot equal top in that coordinate. This proves the signature Possibility+ schema and its pure restriction. For a closed identity not provable in C of the signature, its negation is consistent and has an empty-tuple exit. The two terms consequently differ at that exit. The pure version follows as well, by conservativity of adjoining uninterpreted names.

For completeness, let $F$ have infinitely many current instances and choose distinct tuples $b_n$ among them, with representatives. Choose $k$ above all their cutoffs and that of $F$, and $j>k$. For any representative tuple $a$ there is at most one $n$ with $[a_{H_{j,n}}]=b_n$. Indeed, shifting such an equality at $H_{k,m}$ gives $[a_{H_{k,m}}]=b_n$ for almost every $m$, since the earlier priority wins and the chosen representatives of $b_n$ are fixed there. Two hits contradict distinctness.

Take $X$ full except that its row $(j,n)$ omits $b_n$, and give it top at every exit. This is admitted. The preceding calculation gives $\Box X[a]$ for every tuple, including the exit tests, whereas the whole-set inclusion test at row $j$ fails in every column. Thus $F$ is not weakly inextensible.

In this construction and the next, ordinary finite extensions are internally finite: the ordinary Frege numerals count them by induction. Conversely the set of denotations of the ordinary numerals is invariant, since they are closed logical terms, and is an admitted inductive property. Thus the internal finite cardinalities introduce no additional sizes. The empty argument tuple causes no exception.

### Failure of selection

Use scalar objects $a_i$ positive just at row $i$, with bottom exit coordinates and false current bit. They are distinct and $ga_i=a_{gi}$. Put $A_0=\{a_i:i\in I\}$. The current extension

$$
 \{(a_i,a_j):i<j\}\;\cup\;\{(x,\bot):x\notin A_0\}
$$

is invariant and serial, hence available. A functional subrelation would have a current extension supported at some $c$. For $i>c$ its output at $a_i$ must be $a_j$ for some $j>i$. An element of $G_i\subseteq G_c$ moves $j$ while fixing $i$, forcing a second output. This proves failure of Relational Choice independently of the exit coordinates.

### A splitting atom

Each $a_i$ is an atom. A part has only the $i$-row left after masking
by $a_i$, with the ultrafilter deciding its bit. The required support
can include $i$. But at every $H_{i,n}$ its residual holds currently
and at every priority at least $i$. It therefore has the original
$a_i$ as a proper nonzero part. This refutes the self-atom condition.

## 1A. Delayed labels on the same priority rows

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026.

The unlabelled construction above suffices for signature Possibility+,
Finite Weak Inextensibility, failure of Relational Choice and a splitting
atom. To rule out Transversal too, use the delayed flips from the
[symmetric return forest](return-forest.html) on the rows themselves.
The independent two-element group below serves a separate purpose,
to refute the principle that all truths are 5-necessary.

### The labelled site

Keep the priority order $I$, the free ultrafilter $U$, the word rule
and the evaluation on shifted parameters of §1. At priority $j$ keep
the ordinary address and add addresses $(j,b,d)$ for $b<j$ and
$d\in\{0,1\}$. Each address has its own columns $n\in\omega$. Multiply
the word monoid by a two-element group, writing its coordinate as a bit
added modulo two. Tables now have a current extension and address rows
for **each** bit. Use the same cutoff for tail repetition in both
bits, with the corresponding current extension repeated. Compare
entire extensions modulo $U$ separately at each address and bit.
Require literal equality at both current entries and all exits. Truth
is read at the empty word and bit zero. All exits are common to both
bits and remain unchanged under all shifts.

The symmetries acting on these tables are order automorphisms carrying
the labels with them, together with finite products of flips $\pi_b$,
where $\pi_b$ interchanges $d=0,1$ at every address based at $b$.
They act on the arguments in extensions as before. They preserve
ordinary addresses up to reindexing by order automorphisms, leave the
group bit alone and fix all individuals and exit data. For support
through $c$ require invariance under order automorphisms fixing the
initial segment through $c$ and flips based strictly above $c$.
Entries must be supported. The whole representative is then supported
by a bound above the cutoff and the supports of all exceptional
entries and both current entries. There are only countably many.

Impose one further condition on a representative. For each $b$ there
must be a $v>b$ such that at every letter of priority $j\le v$ the
whole raw residual is fixed by $\pi_b$, for either group bit.
This condition is invariant under the symmetries. It persists after a
shift of priority $h$. For $b<h$ choose a new endpoint between $b$ and
$\min(h,v)$, so the next letter wins. For $b\ge h$ the winning letter
has priority at most $b$, already covered by the condition. Pure bit
shifts commute with all flips.

Every supported current extension is still available. Put empty rows
through a bound strictly above its support and repeat the extension
above that bound, in both bits, with bottom exits. For a base below
the bound stop at that bound. At or above the bound the extension is
fixed by the relevant flip and the rows use no labels.

For C use the term clauses of §1 with these addresses and bits.
Equivalent representatives give the same residual classes on
$U$-many columns at each address, since a shift reads the selected
column from its priority onwards and retains all earlier rows.
For the extra condition at $b$, take the minimum of the finitely
many endpoints for the free parameters. At every required letter
the parameter residuals are fixed by the flip. Evaluation on shifted
parameters is equivariant, including at abstraction because the bound
arguments are permuted over the whole domain. Hence the entire raw
result on that residual is fixed as well. The proof works for all
later rows of the residual at once, since shifting commutes with term
formation on the chosen representatives. Logical extensions in the
tables and full signature extensions are invariant. The substitution,
conversion and equivalence checks of §1 now apply, with the product
rule for the bit. A box requires both current bits, both bits almost
everywhere at each address, and necessity at every exit.

### Two consequences of the symmetries

For $c>b$ let $p_{c,b,d}$ be the proposition true just on address
$(c,b,d)$, in both group bits and in every column, with bottom exits.
It is admissible. At $b$ choose an endpoint strictly between $b$ and
$c$, and all other flips leave its single marked address unchanged.
If a transversal for properties of propositions had support through
$a$, take $b>a$ and the supported current extension
\[
 S_b=\{p_{c,b,0}:c>b\}.
\]
The selected property $Z$ with this extension is fixed as a class by
every order automorphism fixing the initial segment through $b$.
Indeed such automorphisms fix both the transversal's extension and
$S_b$, so uniqueness applies.

Fix a representative of $Z$. At an ordinary letter of priority above
its cutoff, with group bit zero, all columns give back $Z$. For
**every** ordinary priority $j>b$, almost all columns therefore give
back $Z$ as a class. Move the high priority to $j$ by an order
automorphism fixing through $b$, using the homogeneity in §1.
The moved representative still represents $Z$, so comparison of
residual classes gives the assertion. Take $j$ in the delay interval
of the chosen representative at $b$. Its residuals are fixed by
$\pi_b$, forcing $\pi_b Z=Z$. But this flip takes $S_b$ to the
disjoint nonempty set with label $1$. This rules out Transversal.

For the S5 operator use the property $X$ of propositions whose entry
on every table row tests current truth of the argument at **both**
group bits. This extension is invariant and the constant table
satisfies every delay condition. At each exit use the identity
operator. At every table residual, necessity implies truth in both
bits, giving N. The ordinary conjunction test gives K. For B, if
$p$ holds at one bit, $X\neg p$ fails at both, so $X\neg X\neg p$
holds. These checks concern every argument of the local domain and
the identity operator satisfies all three laws necessarily in C.
The proposition true on bit zero throughout the tables and bottom
at the exits is true here and fails $X$. Hence Truths are 5-necessary
fails.

### What survives and where to evaluate

* For the omission argument in §1 use just bit zero of an ordinary
  row $j$. Take $k<j$ above all the previous cutoffs **and** supports.
  For $b<j$ the tester meets the delay condition by stopping strictly
  below $j$. For $b\ge j$ the omitted tuples are fixed by $\pi_b$ and
  the row is ordinary. The lower ordinary priority $k$ again proves
  that a fixed tuple can meet at most one omission. Thus Finite Weak
  Inextensibility holds. The numeral argument of §1 still applies
  because invariant current extensions are admitted.
* Failure of Relational Choice uses the same request as §1 on
  propositions marking a single ordinary address, in **both** bits.
  For the splitting atom use just **one** bit of that address. These
  profiles and all their residuals ignore the labels. Shifting to
  the marked row makes the atom true and gives it a nonzero proper
  part just as in §1.
* The signature version uses the same tokens and independent Henkin
  exits as §1. The guard and the choice of each exit assignment are
  unchanged, including for empty tuples. In the pure version use
  just one current individual and only exits for pure requests.
  Any tuple satisfying the distinctness guard then has length at
  most one. Send the individual to the prescribed witness, or to
  an arbitrary individual for an empty tuple. Send all individual
  names along that same map and use top for relation names.
  This gives pure Possibility+ with only one actual individual.
  With just one propositional name, the signature construction itself
  has exactly one individual. The same length bound applies to the
  signature requests, and the exits now give the propositional name
  its prescribed independent coordinates. Both forms of Possibility+
  then hold while the two-individual instance of Infinity fails.
* Finally take the labelled site with countably infinitely many
  individuals and **no** exits as a destination $K$. At a new root
  use ordinary priorities $\omega_1$ without symmetries, labels or
  group bit. Use the [independent exit construction](priority-handoff.html)
  with an arbitrary whole $K$-coordinate for each relation. Map the
  sole root individual to a fixed individual of $K$. All individual
  names follow that map and all relation names are top. The exit
  commutes with each shift because the individual shifts are
  identities and the relation coordinate is unchanged. This is
  the only compatibility of the individual map needed in the term
  argument. Every current root relation is admitted, giving
  well-orders and transversals by ordinary choice. The unlabelled
  omission and splitting arguments work at this root. The labelled
  omission works at $K$, and pure closed sentences holding there
  hold necessarily there since there are no other sites. Hence
  Finite Weak Inextensibility holds necessarily. The exit witnesses
  possible individual Infinity and failure of necessary Transversal.

### Countable exits in the signature construction

For the signature setting choose a **countable** Henkin interpretation
for each request, working in the finite nonlogical vocabulary of the
formula. Restricting the vocabulary preserves consistency and the
witnessed theory construction of §1 uses only countably many terms.
Afterwards give unused names interpretations, respecting the specified
images of all individual tokens. This works for any set-sized ambient
signature. The following argument uses this particular choice of exits
and also works without the labels.

Every nonzero proposition has a nonzero part with a countable
principal interval. A nonzero table bit on an address gives an atom
by restricting to that address and bit. Even for a marked address the
restriction satisfies the delay condition by stopping below its
priority at the base of the label. A nonzero current bit repeats on
the tail. In the remaining case isolate a single nonzero exit
coordinate. Its interval injects into the countable scalar sort of
that exit.

For comparison, use the [ordinal threshold argument](countable-bases-and-mathematical-possibilism.html).
The empty-tuple requests include the existence of well-ordered
individual fields of each standard finite size, consistent by the
ordinary finite models. Thus the closed thresholds $z_n$ testing size
at least $n$ on well-ordered fields are distinct at the source. They
belong to the inexact ordinal benchmark $H$ and are fixed by all the
row symmetries. For each subset of their list take its constant table
name with bottom exits. These names, too, are individually fixed, so
every current subset and graph on them is admitted. Use the contained
basic cylinders to code each regular open subset of Cantor space this
way. The result is a current presentation of a complete Boolean
algebra of size at most the continuum.

It passes the revised smallness test. In a subfield $Y$ of the carrier
with $H<Y$, use the witnessing injection to send the threshold list
to a countably infinite $A\subseteq Y$. Then $A<Y$ since the inverse
on $A$ embeds $A$ into $H$. Any representation of its power in a
field $C\subseteq Y$ with $C<Y$ would inject the full power set of
$A$ into $C$, by the unique code for each extension. But $Y$ embeds
into that power set, and the composite into $C$ is admitted since all
members of both fields are fixed individually. Thus $Y$ cannot be
power-closed.

Every nonzero regular open set contains a basic cylinder and hence
countably many disjoint nonempty cylinders. Regularizing unions of
these distinguishes all subfamilies, since even the closure of a union
misses each omitted open cylinder. So every nonzero part has an
uncountable principal interval. An isomorphism with a scalar interval
would contradict the countable interval found above. This refutes
Mathematical Possibilism.
