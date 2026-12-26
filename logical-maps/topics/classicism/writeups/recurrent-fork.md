# A recurrent fork with cofinite agreement

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026.

At the initial point every proposition that can become settled true is already
settled true. At a later point two incomparable successors give the opposite
verdict on .3. The construction keeps enough information in each transported
argument to represent arbitrary selecting functions at the initial point.

## Domains

Use the three-element order $J=\{0,u,v\}$ with $0<u$ and $0<v$. There is a
ground site $R$ and a local site $F_i$ for each $i\in J$. Take one individual
everywhere. Write $E_D(\bar\sigma)$ for the powerset of the product of the
argument domains at $D$, with the empty product a singleton. In order of
argument types put

$$
\begin{aligned}
R^{\bar\sigma t}&=E_R(\bar\sigma)\times\prod_{j\in J}
 (E_{F_j}(\bar\sigma)^{\mathbb N}/{\rm Fin}),\\
F_i^{\bar\sigma t}&=R^{\bar\sigma t}\times\prod_{j\ge i}E_{F_j}(\bar\sigma).
\end{aligned}
$$

The quotient uses eventual equality of **whole extensions**. The current
extension at $R$ is the first factor. At $F_i$ it is the local factor indexed
by $i$, and the first factor is the ground label. All these sets exist in ZFC
by first forming the ground type from the earlier argument domains.

Write $\pi$ for the return taking the ground label and $d_{ij}$ for restriction
from $F_i$ to $F_j$ when $i\le j$, retaining the label. Choose a sequence
representative in every quotient class. For each ground entity $x$ let
$L_i^n x$ have label $x$ and the local entries of those representatives at
$n$ for $j\ge i$. All maps are trivial on individuals. Thus

$$\pi L_i^n x=x,\qquad d_{ij}L_i^n x=L_j^n x.$$

Application at $R$ takes the current section at its argument $y$ and in
sequence $j$ at index $n$ takes the section at $L_j^n y$. Application at
$F_i$ takes the ground application of the labels and the local sections at
$d_{ij}y$. These rules respect the quotients. Return and restriction commute
with application exactly. For any fixed application each $L_i^n$ commutes
with it for all sufficiently large $n$, since the finitely many sequence
representatives of the result agree eventually with the defining sections.

## The arrows and the interpretation of C

Start with the principal ultrafilter on a singleton. At a history carrying an
ultrafilter $U$ on $I$, use the ultrapowers of the displayed domains by $U$,
with pointwise application and the ultraproduct truth test. Allow the
pointwise restrictions and returns. For **each** family of free ultrafilters
$V_b$ on $\mathbb N$, $b\in I$, make a child history carrying the ultrafilter

$$
A\in U'\quad\Longleftrightarrow\quad
\{b:\{n:(b,n)\in A\}\in V_b\}\in U.
$$

From the ground site of the parent to the child's $F_i$ use the lift

$$[x_b]_U\longmapsto [L_i^n x_b]_{U'}.$$

These arrows preserve application by the eventual agreement just proved,
separately at each $b$. Returning after a lift gives the diagonal embedding
into the child's ground domain. Use finite histories, identities and all
composites. Unfold into paths from the initial ground site, using the unique
individual and bottom relations for the signature.

Here are details of closure, including the role of freshly quantified arguments.
Compute auxiliary term values on $R$ and the $F_i$ by classical current clauses,
quantifying over the indicated domains. For a body $P$ with parameters $a$, the
ground box is true just if

$$
R\models P(a)\quad\text{and}\quad
\forall j\in J\ \forall^{\rm cof} n\quad F_j\models P(L_j^n a),
$$

where the last quantifier means all but finitely many. At $F_i$ require
$P(d_{ij}a)$ at all $F_j$ with $j\ge i$, and the ground box condition on
$\pi a$.

For an abstract write $H_D(a)$ for the body's current extension at $D$ on
**all** argument tuples, including remaining arguments of a relational
output. Prescribe $H_R(a)$ and the sequences $H_{F_j}(L_j^n a)$ at ground.
At $F_i$ take the ground abstract on $\pi a$ as label and the extensions
$H_{F_j}(d_{ij}a)$ as local entries. These instructions also give the
intensions of formulas, using the empty tuple. They commute with restriction
and return exactly and with lifts by eventual agreement of the finitely many
whole extensions, so commute with the actual ultrapower arrows.

At each history evaluate these operations coordinatewise. Truth agrees with
the auxiliary calculation on an ultrafilter-large set. In the induction,
Boolean and quantifier steps are the ordinary ultraproduct argument,
choosing witnesses coordinatewise. For a true ground box the cofinite tests
give truth at every lift. Restrictions change only the local index, and a
return gives ground parameters satisfying the same box test by diagonal
embedding. Induction on path length gives truth everywhere. If the test fails
on a large set, either current truth fails or, by finiteness of $J$, a fixed
$j$ has infinitely many failures on each of a large set of coordinates $b$.
Choose $V_b$ containing those failure sets and arbitrary free ultrafilters
elsewhere. This gives a counterexample at a child. The local box test now
follows by restriction and return.

In particular the order by inclusion at every reachable extension is precisely
the ultrapower of componentwise inclusion, using eventual inclusion in the
sequence factors. An inclusion failure in a sequence is exposed by the same
choice of $V_b$, using local witness tuples. A local failure in a label is
exposed by returning. Conversely componentwise inclusion survives all arrows.
Thus all future extensions together distinguish entities. The current
abstraction equations hold by construction on all local tuples and persist
under every transport, giving the equations also for relation-valued
applications. Current singleton tests are available at each base site and
coordinatewise in its ultrapowers. These facts give the classical truth and
identity clauses, substitution and the conversions. Equivalent bodies on all
assignments have equal abstracts by separation. This verifies C.

## Persistent coextensions and selecting operations

For a given ground extension $E$ choose that same current extension and
constant sequences with entries $\pi^{-1}[E]$ on tuples at each $F_j$.
Membership at the fork tests membership of the projected tuple. Both
polarities persist by $\pi L_i^n=1$ and $\pi d_{ij}=\pi$, coordinatewise
at every history, including on tuples new to the fork. This proves Gallin
Extensional Comprehension.

For a serial ground relation choose externally a selecting function
$f:R^\sigma\to R^\tau$, with $\tau=\bar\delta t$. Give an operation the
current sections of $f(y)$ at each $y$. In component $j$ at index $n$ give
it at $L_j^n y$ the corresponding section of the chosen representative of
$f(y)$. The prescriptions are compatible since $\pi L_j^n y=y$. Other
sections are free. The operation applied to $y$ equals $f(y)$ in every
factor. This proves Functional Choice.

## Atoms

Every nonzero sequence factor splits by partitioning its infinitely many
occupied indices into two infinite sets. Thus ground atoms have one current
tuple and zero sequences. Local atoms are either ground atoms as labels with
empty local entries, or one tuple at a single local index with bottom label.
The order calculation transfers these classifications to ultrapowers.

A ground atom lifts to a label atom since its zero sequences are eventually
empty. Restrictions preserve such labels and returns recover them. A local
singleton restricts to a singleton or bottom and returns to bottom. Thus every
arrow sends atoms to atoms or bottom, both of which decide every element of
the Boolean algebra. This proves necessary strength of atoms at every
relational type.

A ground self-atom instantiated currently is an atom by reflexivity. A
nonzero ground entity with empty current extension is occupied infinitely
often in some sequence $j$. Choose a free ultrafilter containing the occupied
indices. At the corresponding lift to $F_j$ the entity is instantiated,
but retains its nonzero original label. The current singleton on a witnessing
tuple, with bottom label and all other entries empty, is a strictly smaller
nonzero part. Hence the original entity is no self-atom. This proves that
all ground self-atoms are atoms. The ground proposition supported solely
by the constantly true sequence at $u$ has no atom below it, hence no
self-atom.

At a reachable $F_0$ take the proposition with bottom label and local
support $\{u,v\}$. It splits, yet wherever it holds it has restricted
to a single local atom. Every return kills it. This refutes the necessary
conversion of self-atoms to atoms already at type $t$.

## Local and necessary .3

A ground proposition settled true at some continuation is settled true
after return to a ground copy. There it is diagonal, so the box test
reflects back to the original site. Thus for any ground $p,q$, either
$\Box p$ holds nowhere, giving $\Box(\Box p\to q)$, or $p$ holds
everywhere, giving $\Box(\Box q\to p)$. This proves .3 locally.

At a reachable $F_0$ choose $p,q$ with top labels, supported locally
just on $u$ and just on $v$ respectively. At $u$ one has
$\Box p\land\neg q$ since return restores top, and at $v$ one has
$\Box q\land\neg p$. Hence necessary .3 fails.
