# Constant entrances to priority models

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026. Work in ZFC.

At the root of [least-priority tables](homogeneous-priority-tables.html)
each priority contributes a single scalar bit. Add two further bits.
One stands for an ordinary finite hierarchy. The other can stand for
an entire one-site model whose scalar order even lacks atoms. The
reason is that the entrance transmits only constant tables, while the
quantifiers at its target range over that model's whole domains.

## The two coordinates

Take one individual at every site. Give each relational name top and
each individual name the sole individual. For the separate exits use two extra coordinates
at every relational type.

* Use the full extensional hierarchy $T$ on one individual.
* Use the **constant tables** of one of the three models $K$ below.
  For every subset of the product of the local argument domains of
  $K$, the table repeating that subset on every row is admitted.
  Every raw shift fixes the whole table.

The latter assertion concerns even subsets of the entire local domains,
including nonconstant arguments. On assignments of constant tables,
application takes ordinary sections. For abstraction the shifted
parameters are unchanged and the bound variables range over the same
whole domains at each observation. Thus term evaluation on such
parameters gives a constant table again.

For the two priority exits with and without labels take
$I=\omega_1\times\mathbb Q$ in lexicographic order. Use its order
automorphisms, with supports bounded initial segments. For the
protected shift take $I=\omega_1$ with trivial group. On the enlarged
argument domains keep the original root construction. Besides its
extra coordinates a profile has a supported current extension and
supported rows $(i,n)$ for $i\in I$, $n\in\omega$, repeating the
current extension beyond a bound on $i$. The group fixes the extra
coordinates. A single free ultrafilter on $\omega$ compares entire
extensions separately on each row $i$. Require exact equality at the
current extension and both extra coordinates. Shifts keep the first
letter of least priority and preserve the two extra coordinates.

The [proof of C for the root](homogeneous-priority-tables.html)
uses only boundedness of the indices and supports of countably many
entries, and the action on these indices. It works also for the
trivial group on $\omega_1$. For fixed $i$, equivalent representatives
give equal shifted classes at almost all $n$, simultaneously for all
new arguments of an abstraction. Beyond the cutoffs the parameters
themselves are unchanged. In each extra coordinate evaluate terms on
the projected parameters, with all bound values of the respective
model. Closure under these operations was checked above. Substitution,
conversion and H-equivalence now hold componentwise. Current singletons
still separate distinct values. A box tests the present, almost every
column separately at each priority and both exit coordinates. In
particular a closed sentence is necessary exactly when it holds at
the root and both exits, since closed sentences have constant root rows.

## What the root retains

Current finiteness is ordinary finiteness. Every finite extension
is available, and the set of standard numeral denotations is an
invariant inductive property. Suppose a relation has distinct current
members $b_n$ for $n\in\omega$. Choose $j<i$ beyond the cutoff of the
relation and all cutoffs of representatives of these members. At
$(i,n)$ omit just $b_n$ in a tester full elsewhere, including both
exits. A miss by a fixed tuple there would identify its shift with
$b_n$. A subsequent shift at $j$ recovers the $j$-shift of the original
tuple and leaves $b_n$ unchanged, for almost all columns at $j$. Two
misses at different $n$ would therefore identify two of the $b_n$.
Every fixed tuple passes necessarily but inclusion fails throughout
row $i$. This proves Finite Weak Inextensibility.

In the root part of any nonzero relation some row has a nonempty
extension in almost all columns, using tail repetition if the present
extension is nonempty. Keep one tuple on each occupied column of that
row and zero elsewhere. The countably many entries have a common
support, and the ultrafilter makes this an atom. Each extra coordinate
is a powerset factor of the root order with singleton atoms. This proves
Atomicity. With homogeneous tails the union of the priority bits of a
supported scalar family is constant above its support bound, by
transitivity there. Assign that tail value at the present and take the
two exit unions. This is the join, just as in the original construction.

With separate exits, at $T$ every counting type is finite, so the Peano antecedent of
Arithmetic Necessitism fails under the box. For Mathematical
Possibilism the [finite threshold argument](mathematical-possibilism-in-full-action-models.html)
applies to the singleton individual. At every observation the inexact
ordinal thresholds $z_0,z_1,z_2$ on well-ordered fields test at least
zero, one and two individuals. The last is bottom. This finite list
is inductive. In particular a rigid family in it equals the finite
union of the haecceities of its present members, by persistence and
weak inextensibility. Its limit on well-orders is the most restrictive
threshold in that family, or $z_0$ if empty. These checks at every
observation establish the identities of the thresholds themselves.

Every infinite current carrier has a countably infinite subset fixed
pointwise by one stabilizer. All graphs on that subset are admitted,
so it exceeds this finite benchmark and its strictly smaller subsets
are finite. For each of those, assign a distinct code in a finite
part of the countable subset to every subextension. The relation
assigning codes to **all** names according to current extension is
supported by the same stabilizer. Thus the countable subset is
power-closed, and every algebra passing the smallness test is finite.
The interval below a join of as many distinct scalar row atoms as it
has atoms represents it, using a finite isomorphism graph.

## Linking the coordinates

Instead of two separate exits, put the unrestricted extra row at a
site $S$ with a single arrow to $K$, fixed by every loop there. Take
$K$ to be the full integer group action and use priorities $\omega_1$
with trivial symmetry at the root. The projection to $S$ now includes
the constant table at $K$. The root has one independent $S$-value,
unchanged by shifts. This is again a free extra row and an arbitrary
constant table. The same closure argument applies, since the term on
the $S$ parameters projects to the term on the constant tables at $K$.
The proofs of Finite Weak Inextensibility, Atomicity and Mathematical
Possibilism above use exactly this freedom of the two rows.

At $S$ there are just four propositions, given by two independent
bits. But $K$ has infinitely many propositions. All three sites admit
every current extension, so the set of standard iterates of zero is
itself an admitted inductive predicate. Every local Frege number is
therefore a numeral, and transport preserves each numeral. Every
numeral has an instance at $K$. Thus Potential Infinity at $t$ holds
necessarily although the Axiom of Infinity at $t$ fails at $S$.

## Priority exits with and without labels

With no labels use [priority profiles](priority-profiles.html) on one
individual. Their Finite Weak Inextensibility therefore holds also
under the box at the root.

For the labelled exit keep the monoid and priority equations of
[paired and unpaired priorities](paired-and-unpaired-priorities.html).
Use its countable set $D$ just for labels. It has countably many
pairs, countably many unpaired points $E$, and a fixed $s\in E$. A map
$h$ fixes $s$ and two inputs whose images are mates must themselves
be mates. The individual domain is now a singleton with trivial
action. Its transport obeys all the equations and needs no pin. In
particular the calculation of C and the existence of constant tables
continue to hold.

The argument for Finite Weak Rigidity in §§4–5 of that proof uses only
the action on tuple classes, finite dependence of raw representatives
on the label map, and composition. For clarity, given a pin closed
under mates, the test tracking an unpaired label sent to the mate of
a fresh paired label $b$ forces every current member to be fixed by
sending $b$ to $s$. No map passing the tracking test has $b$ in its
image. A fresh unpaired label can in turn be sent to such a $b$ and
restored on the tuple's finite pin. These two steps give a common
finite pin for representatives of all the current members. The
priority omission test with this common pin forces finiteness. The
individual components here are fixed automatically.

To exhibit an infinite inextensible property, take $u_x$ at type $t$
whose value at the ordinary map $h$ tests $h(x)=s$ independently of
the word. These propositions distinguish the labels by varying their
images among unpaired points, and transport by $g$ gives $u_{g(x)}$.
Use the constant property with extension $\{u_x:x\in E\}$. For a
tester necessarily accepting each of these members take a single
$x\in E$ outside its pin and different from $s$. On the broad tree
for that $x$, vary the image of $x$ to any unpaired point. This leaves
the tester row unchanged, so on that same tree the entire extension
is accepted. The property is fixed by every shift, hence is
inextensible. Thus necessary Finite Weak Rigidity holds at the root
but necessary Finite Inextensibility fails.

Two scalar arguments from [priority profiles](priority-profiles.html)
work at **both** exits. At priorities $i<j$ above a scalar's cutoff the
mandatory returns fix it. Use the stack test of cutoff $j$ that switches
permanently to true on a direct return at $i$ and permanently to false
on a direct return at $j$. Keep the usual matching pushes and pops.
For a nonzero scalar both parts of the split are nonzero, as the
corresponding mandatory returns recover it. For the missing join,
partition the natural numbers into infinitely many infinite blocks.
For each block use the stack test of a single exposed frame pushed
from the base at priority zero with index in that block. Their family
has a constant name. At the direct entrances, any upper bound is true
at the identity map on cofinitely many indices of each block. Choose
one such index per block and delete the stack test of the chosen set.
This strictly decreases the bound since infinitely many direct
entrances cannot be pruned. For a fixed block one need prune only
its chosen index at each node to preserve the bound on that test.
The stack tests ignore ordinary maps, so this single pruning works
for all such maps simultaneously.

The block tests are pairwise distinct, as the direct entrances in
each block cannot all be pruned. Thus there are infinitely many
propositions in either exit. Current fullness makes the finite
cardinalities of their properties distinct and admits the constant
graph sending the test of block $k$ to the $k$th such numeral.
So this family is countable internally with counting type $t$.
At the root these two exits refute necessary propositional Atomicity
and even necessary Countable Boolean Completeness at $t$.

## The protected shift

Use the [letters version of the protected shift](protected-shift.html)
for $K$, with top in place of the special assignment to relation
names. The proofs there of Atomicity at every relational type, Finite
Inextensibility and an infinite weakly rigid property use only the
pure construction. In particular the property is nonrigid. The
first two principles consequently hold necessarily at the root,
whereas necessary Finite Weak Rigidity and necessary Tame Rigidity
fail. The latter also refutes necessary Weakly Rigid Power by
[[necessary-weakly-rigid-power-implies-necessary-tame-rigidity]].

With trivial group, choose well-orders at each of the three sites
and use their constant tables to give Modal Well-Ordering. For Grz
let a root proposition be true. If an exit bit is true the proposition
stays true at that exit. Otherwise take its least true priority $i$,
which exists by tail repetition. We may use constant columns in each
scalar row by the ultrafilter. At $i$ the residual is true from $i$
onward and has its original, false bits below $i$. A shift that loses
truth therefore gives bottom, since both extra bits are false.
This proves Grz and hence [[everything-entails-its-nd-necessity]].
