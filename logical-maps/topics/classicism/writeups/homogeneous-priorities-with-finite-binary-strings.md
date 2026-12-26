# Homogeneous priorities with finite binary strings

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026.

In ZFC, for every signature, necessary Atomicity at $t$ and necessary
Finite Weak Inextensibility at all finite argument tuples can hold
together with failure of Atomicity already at $et$. The same model
has necessary Boolean Completeness at $t$ and the necessary Axiom
of Infinity at both $e$ and $t$.

## One support for the whole profile

Use [[homogeneous-priority-tables]].
Keep the priority order $I=\omega_1\times\mathbb Q$, its order
automorphisms with initial-segment stabilizers $G_c$, and the free
ultrafilter $U$ on $\omega$. A word reduces to the first letter
$H_{i,n}$ of least priority $i$. Profiles have an empty-word entry
and entries at $(i,n)$, equal to the empty-word entry above some
priority cutoff. Equality requires agreement at the empty word and,
at each $i$ separately, agreement of the entire entries for $U$-almost
all $n$.

Take individuals to be the finite binary strings $2^{<\omega}$,
unchanged by all shifts and priority automorphisms. Let
$\Gamma=\prod_{k\in\omega}C_2$ flip the indicated bits wherever
present, numbering positions from zero. This symmetry acts on the
arguments of entries by direct image and fixes the row indices. It
commutes with the priority action. In addition to the original
priority support condition, require for each raw profile a **single
finite** $S\subseteq\omega$ such that all flips trivial on $S$
preserve every entry setwise. This condition applies before passing
to classes. Every individual, profile, class and finite tuple thus
has a finite $\Gamma$-orbit. Interpret individual names by the empty
string and relational names by top.

The same interpretation proves C. The extra support survives every
residual, since shifts just reindex entries. Both actions respect
equality of profiles. For application and abstraction, the union of
the bit supports of the free parameters works at every shifted
assignment. Indeed each flip fixing that union fixes all shifted
parameters, and in abstraction it permutes the full domain of the
bound argument bijectively. Thus the induction by equivariance in
the linked proof still applies. No union of the supports of the
bound arguments is required. Every currently supported field is
available by its constant profile, including singleton tests. The
residual calculation, conversion and Logical Equivalence are unchanged.
Closed sentences have constant profiles, giving No Contingency for
the signature and necessitating all true closed instances.
Independence fails since a relational name denotes its pure top.

## Finite Weak Inextensibility

Suppose $F$ has infinite current extension $E$. Choose externally
$b_n\in E$ in pairwise distinct $\Gamma$-orbits $O_n$, possible
because each orbit is finite. Choose representatives of all their
members. Take priorities $k<j$ above the cutoffs of $F$ and of all
these representatives. This uses only countably many cutoffs.

Take a tester $X$ full except at $(j,n)$, where it omits exactly
$O_n$. Its bit support is empty. The countably many tuples admit a
common **priority** support, which can be enlarged through $j$.
Thus the tester is admitted even if the chosen tuples have no common
finite bit support.

For any fixed raw tuple $a$, a miss in column $n$ means
$[a_{H_{j,n}}]=b$ for some $b\in O_n$. Shifting this equality
at priority $k$ gives, for $U$-almost all $m$,
$$
 [a_{H_{k,m}}]=[(a_{H_{j,n}})_{H_{k,m}}]=b.
$$
The earlier priority wins and the chosen representative of $b$ is
unchanged at $k$. Two misses in distinct columns would therefore
identify members of disjoint orbits, by intersecting two large sets.
So $\Box X[a]$ holds for every current tuple separately. Yet
$F(j,n)=E$ contains $b_n$ in every column, and $F\le X$ fails.
This refutes weak inextensibility of $F$.

Finite cardinalities count exactly as in the linked proof. Finite
deletions and adjunctions preserve support, and the standard Frege
iterates form an invariant inductive field. This proves Finite Weak
Inextensibility, hence Finite Weak Rigidity. Both the individual
domain and the scalar domain are infinite.

## Atoms and choice

Scalars are unchanged. Their bits, one per priority modulo $U$,
are eventually constant with the tail giving current truth. A single
positive priority is an atom. The pointwise union of an admitted
current family is fixed by some $G_c$, hence constant above $c$.
This proves Boolean Completeness at $t$. The initial-segment argument
of the linked proof still gives .3 and Truths are ND-necessary and
refutes McKinsey and Irrecoverability. The same tail-masking argument
also excludes self-atoms at every relational type.

Fix one priority $i$. Let $P^{et}$ be empty except at $(i,n)$,
where it contains all strings of length $n$. This profile has empty
bit support and is nonzero. For any nonzero $Q\le P$ take a finite
bit support $S$ of a representative and choose $k\notin S$. For
$U$-almost every $n$ the entry $Q(i,n)$ is a nonempty subset of
$2^n$ and $n>k$. Flipping bit $k$ preserves it, so both values of
that bit occur. Retain at this priority only the strings with bit
$k$ equal to zero and put empty entries elsewhere. This is an
admitted nonzero proper part of $Q$, with bit support $S\cup\{k\}$.
Thus $P$ has no atom below it.

Intensional Choice fails. Use the same entries at $i$ but put the
singleton of the empty string everywhere else. The property is
necessarily instantiated. Any proposed subproperty
would have to give a singleton subset of $2^n$ on a large set of
columns at $i$. A flip at an unsupported position $k$ fixes each
entry but moves every string of length $n>k$. No such singleton can
occur there, even if its member varies with the column.

Transversal holds, since the classes with a constant representative
form an invariant field giving one representative of each current
extension. Relational Choice fails already on individuals. Require
each string to be assigned an extension by one bit. The relation is
invariant. For a proposed selector with support $S$, flipping a bit
$k\notin S$ fixes a string of length $k$ and interchanges its two
possible outputs.

## Analysis

The stabilizer of the parameters of any current number structure
fixes its standard iterates pointwise by uniqueness of successor.
Their set is therefore admitted and induction gives exactly the
standard numbers. In a real number structure the stabilizer of the
structure fixes each real too, by extensionality. All relations
among these numbers and reals are available by constant profiles,
so fullness gives the usual powerset of the numbers. Hence all such
structures agree on second-order analytical sentences, yielding
Necessity of Second-Order Analysis by No Contingency. The construction
of a real number structure at $t$ from two bounded countably infinite
sets of priorities is unchanged. A rigid one would have an infinite
weakly inextensible number field, so Analytic Necessitism fails.
