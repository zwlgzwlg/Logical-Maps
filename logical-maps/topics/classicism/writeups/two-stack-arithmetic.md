# Two stacks with additional projections: an arithmetic projection

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 26 December 2026.

In this setting [[necessary-modalized-relational-choice-r]] holds and no
real number structure is possible at any type. Both Analytic Necessitisms
and both Necessity of Analysis schemas therefore hold vacuously. Yet at
$t$ the Peano condition holds necessarily and the two arithmetics disagree
on a consistency statement.

Work in ZFC. Section numbers refer to
[Realizability: two stack bottoms](realizability-two-stack-bottoms.html)
by Branden Fitelson with Claude Opus 5.6 (Anthropic) and GPT-6.3 Astra (OpenAI).
The key change makes the ordinal search witnesses internally countable.
The two coordinates of the next larger order still cannot map onto one another.

## Numerical tickets

Keep §1 including tokens, testers and limits. Write $W=\omega_1+1$ and
$A=\omega_2$. Add constants $u_{n\alpha}$ for $n<\omega$, $\alpha\in W$,
excluded from the standard programs, and one standard constant $S$. Use
the Church numerals $\chi_0=\lambda s\,z.z$ and
$\chi_{n+1}=(\lambda m\,s\,z.s(m\,s\,z))\chi_n$ as syntax.
Add two clauses to the inductive success relation.

* Any process containing tickets $u_{n\alpha},u_{n\beta}$ for distinct
  $\alpha,\beta$ succeeds. Count occurrences inside saved stacks.
* $S\star[c_\alpha,v]\pi$ succeeds if
  $v\star[\chi_n,u_{n\alpha}]\pi$ succeeds for all sufficiently large $n$.

Run the change-of-bottoms induction with the additional hypothesis that the
starting process has no conflicting tickets. Old rules preserve this condition
in their premises. For $S$ choose a common $n$ past both thresholds and larger
than every ticket number in either finite process. The two premises are still
mirrors without conflicting tickets. The immediate success clause for a
conflict cannot apply. This proves the same contradiction as in §1. There
are still $\aleph_1$ programs and countably many standard ones, so §§2–6,
8 and 10 apply with the enlarged enumeration in §6.

In an auxiliary model $M$ put $V(t)=\{[t]\pi:\pi\in\Pi\}$ and
$J(n)=\neg\mathbf T(V(\chi_n))$. By the [Church number argument](two-stack-frege-numbers.html),
§1, $J$ is inductive with induction for every definable subset with parameters.
That proof only uses the old steps, backward success and the ground equations.
For either atom $a$ of $D(2)$ write $X_a$ for the copy of the ground sort $X$
normalized by pasting a fixed default at the other atom (§3).
Projection takes $J$ bijectively to $\omega_a$. It respects zero and successor.
Injectivity follows by induction on one number against all other numbers, using
predecessor decomposition in $J$. A least omitted point would be nonzero and
have an immediate predecessor by the ground equations. Leastness follows by
including $\omega$ in $W$ and applying §4. Here countability means being empty
or a definable image of $J$.

Let $O$ be the search predicate of §4. Each $\alpha$ satisfying $O$ has
some $n\in J$ with
$$
 R(n,\alpha)=\neg\mathbf T(V(u_{n\alpha})).
$$
Indeed for each ground $\alpha\in W$ use the restricted universal of §4.
Given $c_\alpha$ and a realizer $w$ of
$\forall n\,(J(n)\to(R(n,\alpha)\to\bot))$, run
$$
 S\star[c_\alpha,\lambda x\,y.w(\lambda k.kx)(\lambda k.ky)]\pi .
$$
Each premise succeeds by the defining tests. This is uniform with
$c_\alpha$ supplied, hence applies to $O(\alpha)$ by §4.

At each $n$ there is at most one such $\alpha$. For
$R(n,\alpha)\to(R(n,\beta)\to((\alpha\ne\beta)\to\bot))$ use
$$
 \lambda x\,y\,d.x(\lambda u.y(\lambda v.(\lambda a\,b.d)\,u\,v)).
$$
On the tests supplied to $x$ and $y$ the process contains both actual
tickets before discarding the arguments. If they agree it runs $d$ on the
remaining stack. Thus assigning least witnessing indices makes $O$ countable.

Search at $c_{\omega_1}$ now covers each axis below the top by segments
through projections of $O$-members strictly below the top at both atoms.
In fact §4 gives such a member dominating the given point on its axis.
In the ground choose enumerations of each $\alpha+1$ for $\alpha<\omega_1$
and preimage indices for every point of the segment. The Skolem equations
transfer on the axis. Its numerical part is the projection of $J$.
Pair the index of the $O$-member with the enumeration index and include
the top separately. Thus **both $W$ axes are countable**.

## Two larger orders exclude real structures

At least one axis $L=A_a$ is well-ordered for definable subsets. To see
this, strict comparison at **both** atoms of any ground well-order is
well-founded for definable subsets. For a progressive formula $B$ use
$$
 L_0=\lambda x\,f.f((x\,x)f),\qquad
 P=(L_0\,L_0)(\lambda p\,h.h(\lambda v.\mathsf{cc}(\lambda k.v(k(p\,h))))).
$$
Given a realizer $h$ of progressivity, ground induction gives
$P\,h\Vdash B(x)$. The argument supplied to $h$ realizes
$\forall y\,([y<x]=1\to B(y))$. On the stack $[v]\pi$ it supplies
$k_\pi(P\,h)$ to $v$. This realizes $[y<x]\ne1$, vacuously when $y$ is
not smaller, and by restoring $\pi$ and using induction otherwise. Apply
the resulting induction to the complement of a field without a minimal
element. If both axes had nonempty definable fields without least elements,
take the elements of $D(A)$ whose two coordinates belong to the respective
fields. Pasting makes this set nonempty and lets us decrease both coordinates,
a contradiction.

Put $Y=A_b$ for the other axis. No definable map $L\to Y$ is onto.
By Listing (§5) at parameters $z$ its values are among $g(z,x,\nu)$
for $\nu\in D(W)$. The $b$-coordinate of $x$ is the default $0$, so
$g(z,x,\nu)=_b g(z,0,\nu)$. The ground strict bound
$\sup_{\nu\in W}(g(z,0,\nu)+1)<\omega_2$ transfers at $b$. Interchanging
the axes rules out a surjection in the other direction too. An injection
would give a reverse surjection by extending the inverse with a default.

Every nonempty proper initial segment $L_{<l}$ has a uniform numerical
enumeration. Use ground surjections from $W$ onto the nonempty segments
below $\omega_2$, their right inverses, and countability of $W_a$.
Also $Y$ is separated by a single definable sequence of yes/no tests.
Take a ground injection of $A$ into $2^W$ and a distinguishing coordinate
for each unequal pair. Transfer at $b$ and enumerate $W_b$.

Now suppose the interpretation of C has a real structure. Here we use
just the naming property of §7 and the least raw representatives of §8.
Match its number field with $J$ by the least relation containing the zeros
and closed under paired successor. Minimality gives the seed and successor
decomposition, and induction on either side gives a unique total pairing.
The required relations are definable by §2, and §7 names every invariant
definable subset of the structure's field. Thus every definable subset of
$J$ has a unique representing real, with a unique least raw representative.

A definable injection $L_{<l}\to Y$ therefore has a literal code. Take $l$
and the least representative for the bits of its outputs, using the
enumeration of the segment, the separating tests and numerical pairing.
Use the empty bit set for the empty domain. Equal graphs give equal codes,
and the bits and $l$ determine the graph. On these codes §§4–5 select an
unused $Y$-point. One always exists, since a surjection on a segment would
extend to one on $L$.

Take the union of all definable injective histories that follow this
prescription at each earlier position. Quantification over their graphs is
available by §2. They agree on overlaps by first disagreement, so the union
is a definable injection on an initial segment. It cannot fill $L$. At its
first missing position the prescription extends it by one more point,
contradicting either the union or the impossibility of an injection on
all of $L$. This excludes real structures at every type.

## Choosing the projection

First interpret §§7–12 with singleton individuals. At $t$ the injection
by tokens of §11 still works, since its starting processes contain no
tickets. Section 12 gives Infinity at $t$ and the preceding argument rules
out real structures. This holds for every $M$, hence necessarily, and §9
gives both boxed choice laws.

The Frege arithmetic at $t$ agrees with standard first-order arithmetic.
The Peano condition follows from Infinity. Match the numbers with $J$ by
the paired induction just used. Ground addition and multiplication satisfy
the recursions on either normalized numerical axis and so give the operations
on $J$. For any true first-order arithmetic sentence in prenex form take
ground Skolem witnesses. The universal quantifier-free laws transfer at
that atom, proving the sentence. This uses no external standardness of $J$.

As in [Agreement on analysis with disagreement on arithmetic](analysis-with-disagreeing-arithmetic.html),
use a recursively enumerable many-sorted theory of C-points. Include the
term operations on pure contexts, their application, substitution and
conversion equations, classical truth and identity clauses, and Logical
Equivalence for H-provably equivalent bodies. Include the translated
theorems of C with their universal closures and necessitations. Add singleton
individuals, both boxed Choice schemas of §9, boxed Infinity and
$\Box I^*_t$ at $t$, and boxed nonexistence of real structures at every type.
These requirements can be enumerated by enumerating formulas and finite proofs.
The preceding interpretation satisfies them.

Let $T_*$ consist of the first-order arithmetic sentences whose Frege
translations at $t$ are provable in this theory. It is recursively enumerable,
extends PA by the guard and is sound by the preceding calculation. Use finite
computation certificates for its enumeration of axioms in the proof predicate
for $\mathrm{Con}(T_*)$. Gödel's second theorem and first-order completeness
give a ground point $K$ of the indicated theory satisfying the Frege translation
of $\neg\mathrm{Con}(T_*)$. Otherwise $T_*$ would prove its own consistency.

## Returning the arithmetic of $K$

Apply [Two stacks with additional projections](two-stack-henkin-exits.html)
with the ticket rules, the one projection $K$ and $a=1$. Include the actual
carriers and term operations of $K$ among the ground sorts and functions.
Their sizes do not affect Listing. Interpret the signature by the unique
individual and top relations. At every relational type, compare the ordinary
tables under $\Box_0$ on all related arguments and require **equality** of
the tags. The tag is in $D(K_\tau)$. The comparison and term proof there
applies unchanged, since equality of tags persists and hence moves inside
the same auxiliary box. The naming and canonical-representative arguments
still apply. The injection into $t$ takes a fixed tag, so the proofs of
Infinity and failure of both transversal principles at $t$ also apply.
A modal well-order would already give a current transversal.

For the tag of the §9 selector choose a ground function $F$ on the tags of
requests. In $K$ use Modalized Relational Choice for necessarily serial
requests and arbitrary defaults elsewhere. Transfer the ground inequality
$$
 [\operatorname{Serial}(k)=\top]\ \le\
 [\operatorname{Functional}(F(k))=\top]\land
 [\operatorname{Included}(F(k),k)=\top].
$$
Thus the required tag equations hold even for internal inputs. On the
ordinary side §9 gives the implication from seriality at all admissible
parameters and permits boxing it under the persistent admissibility
hypothesis. The combined selector gives Modalized Relational Choice.
Its ordinary part alone gives local Relational Choice.

For a closed pure formula necessity tests both ordinary auxiliary necessity
and equality to top of its tag, the ground value of the sentence in $K$.
Both Choice statements, Infinity at $t$ and nonexistence of real structures
hold for every auxiliary model, and their boxed forms hold in $K$. Hence each
holds necessarily here. Locally the earlier arithmetic argument gives
$I_t\land\mathrm{Con}(T_*)$. The tag of $I_t\to\mathrm{Con}(T_*)$ cannot be
top since the implication is false in $K$. Thus neither guarded sign is
necessary. This refutes [[necessity-of-arithmetic]]. Under the necessary
Peano guard rigidity of the number field would give the universal step
of [Goodsell's argument](countable-boolean-completeness-implies-necessity-of-arithmetic.html),
Lemma 8, and hence Theorem 9. Thus [[arithmetic-necessitism]] fails too.
