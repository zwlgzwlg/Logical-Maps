# Recurrent arithmetic with shifts

Use the arithmetic excursion, mixed-language elimination and local
Frege comparison of
[Recurrent worlds with disagreeing arithmetic](recurrent-worlds-with-disagreeing-arithmetic.html).
We give both sites shifts. Free words let us name witnesses on either
side, while integer translations allow inverse transport in defining
a Gallin representative. The two interpretations of the signature are
separate.

## Shifts and returns

Keep the marked presentations $A,B,T$, numeral maps $i,j$, elementary
$e$ with its low graph, fold $l$ and return maps $g,\delta$ of that
construction. In particular $A,B$ disagree on its fixed $\theta$.
Use one individual. At each site take its internal monoid of binary
words, or at each take its additive group of integers. Write both
operations multiplicatively for now. They have primitive recursive
numerical codes. Shift by $u$ sends $f$ to $v\mapsto f(uv)$. The
exit from $A$ to $B$ carries shifts by $i$ and the return by $lj$.
After commuting shifts past exits a path consists of alternating exits
followed by an arbitrary shift at the destination, including a shift
first available there.

Here are the raw tables on full tuples. Write $\bar a,\bar t$ for the
first and second components of fresh negative arguments. Omit the
trivial individual coordinates.

* A negative relation has coordinates $(Y,V,z)$. In $B$ the set $Y$
  takes a shift $d$, $\bar a$ and a real. In $T$ the set $V$ takes a shift,
  $\bar t$ and a number. The positive return $z$ in $T$ has the same type
  as the relation. At $d$ evaluate
  $Y(d,\bar a,\{b:V(j(d),\bar t,j(b))\})$.
  Its components as argument are $Y$ and $(V,z)$. Shift by $d$ prefixes
  $Y$ by $d$ and both $V,z$ by $j(d)$. Return takes $l(z)$.
* A positive relation has coordinates $(X,q,w,r,V_0)$. The arbitrary
  set $X$ in $A$ takes a shift and an argument tuple. The program $q$
  takes a shift, $\bar a$, a real input and a bank parameter. The
  register $w$ holds a shift, $r$ is the bank real, and $V_0$ has the
  shape for $V$ in $A$. Shift by $u$ prefixes $X,V_0$ by $u$ and
  replaces $w$ by $wu$. On exit put $V=e(V_0)$ and take $z$ to be $e$
  of the whole representative. Compute $Y(d,\bar a,R)$ by running $i(q)$
  in the set structure $D$ of the cited construction on
  $(i(w)d,\bar a,R)$ with bank $\{b:j(b)\in e(r)\}$. Malformed
  programs give false.

Current evaluation uses the identity shift. The shift equations follow
from $e(u)=ji(u)$ and the fold. All raw shapes remain of finite rank
over the naturals, so the low graph still computes the exit. Require
congruence on admissible arguments at every local shift, and at every
immediate negative shift for positives. At negative require an admissible
positive tail. Identify representatives agreeing in all those whole rows,
and at negative also require equivalent tails. Compute local congruence
and agreement using lower types, then the positive test at this type,
then the negative test. The marked elementary returns propagate the
tests to all later sites. Prefixing preserves them, and equality descends
under every move. Unequal entities differ at some visit and tuple.

## Abstraction

In the parity calculation for possibility, first take the unshifted
exits, then quantify over a final local shift at each site tested.
The result is still a fixed set test on the transported parameters.
Marked elementarity thus repeats the test by parity. At negative take a
local shift existential or positive possibility after the first return.
In the mixed language a shift changes the first component using $d$
and the second using only $j(d)$. The only crossings are numerical,
so the countable saturation elimination still applies.

For a positive abstract take $X$ at $u$ by evaluating the matrix on the
shifted parameters and arbitrary fresh arguments. For its negative rows
evaluate on the negative parameters shifted by $d$, with $d$ free.
After mixed elimination the finitely many $T$ tests on second components
of fresh arguments use only images of fixed parameters and marks and
numerical indices including $j(d)$. By separation in $A$ tabulate these
tests jointly as $V_0$ with a shift coordinate and the remaining tagged
indices packed into one number. Its image supplies every needed answer
at each $d$. Program $q$ runs the remaining first-language test with
initial register the identity. Bind each local parameter by its old
program, concatenating the old register, $d$ and the shift queried of
that shifted parameter. Tag their banks together. These substitutions
of syntax inside $A$ transfer by $i$ even for nonstandard old codes,
as in the cited proof.

For a negative abstract use the same calculation with actual parameters,
defining $V$ by separation in $T$, $Y$ by the remaining local test, and
$z$ by positive abstraction on the returned parameters. The new rows
are congruent because the matrix is. This proves full-tuple comprehension
on all fresh arguments. As in the base construction, taking sections
implements application, and the row calculations after transport give
substitution and the conversions. Agreement of bodies on all local tuples
gives equal abstracts, as required for C.

## Arithmetic

Code the local numbers by scalar entities with a sole true row at
$0^n1$ for words, or at nonnegative integer $n$ for translations.
At positive take empty outgoing negative rows. At negative take bottom
positive tail. At positive every internal current extension respecting
the quotient is available, using arbitrary $X$ at the identity and false
other and outgoing rows. At negative recognition of the $n$th code on an
arbitrary scalar is a mixed test. Check bottom positive tail and that at
every shift the trace evaluation agrees with equality to the specified
index. The arithmetic domain and graphs are thus admitted by the mixed
calculation for $Y,V$ at the identity with empty remaining rows and
bottom tail. Every admitted subset pulls back on canonical representatives
to an internal set of numbers in the relevant universe. This gives
induction. Local Frege comparison at counting type $t$ now gives the
guard and opposite values of $\theta$, refuting Necessity of Arithmetic
at both sites. Pure B holds since either site can be revisited after
any path.

## Integer translations at positive

Use the sole individual and top relation names, so the same return
gives B for the signature. A positive extension $E$ has a Gallin
representative. At positive shift $u$ test $E$ on the arguments
shifted back by $-u$. At negative shift $d$ take their projected
positive tails in $T$, shift back by $-j(d)$ and evaluate $e(E)$ on them.
Use bit zero of $V_0$ for this test, with the shift coordinate giving
the amount to undo. The negative program reads that bit. This respects
argument equivalence even on fresh negative tuples. Along shifts the
inverse translations cancel. On exit the projected tuple is the
elementary image with the translated register, and on return the test
is exactly the positive answer there. Both membership decisions persist
for every tuple at every visit. Distinct positive entities also stay
distinct. Any identification would persist to a positive return,
where the translation is invertible and the elementary map reflects
identity.

For Mathematical Possibilism use the
[singleton benchmark](mathematical-possibilism-in-full-action-models.html)
internally in $A$. The three thresholds through bottom are closed under
successor. A rigid subcollection is the finite disjunction of identities
of its current members by persistence and weak inextensibility. Its
limit is again a threshold. Thus the benchmark is finite. Full current
graphs on the internal quotient give every internally infinite carrier
a countably infinite subcarrier exceeding the benchmark, power-closed
since strictly smaller subcollections are internally finite. Each small
algebra is therefore internally finite. For $k$ atoms take a scalar
supported on $k$ distinct positive shifts with empty negative rows.
Entailment tests all positive and immediate negative rows by recurrence.
The interval is exactly the internal powerset of the $k$ shifts, even for
nonstandard $k$, since all positive tables occur and the quotient leaves
no further freedom. The actual order isomorphism is available, including
the case $k=0$.

## Binary words at negative

Consider finitely many requests. Positive representatives can be spliced
below any finite list of disjoint prefixes. Copy $X,V_0$ on the subtrees,
empty elsewhere. Dispatch $q$ by a prefix test, removing that prefix
and prepending the selected old register to the suffix before running
the old program with its bank column. Start the new register empty.
This syntax transfers by $i$. At every negative word the resulting row
is empty or the prescribed old row on that subtree, including on fresh
arguments. Shifting by a prescribed prefix recovers the **whole**
positive entity by agreement of $X$ and all immediate negative rows.
This works inside the presented positive $T$ as well.

For each possible pure request choose a witnessing tuple at either site
realizing it. Assign disjoint ordinary binary prefixes to the requests.
For each relation constant at negative splice $Y$ on the negative
requests' subtrees and $V$ on their $j$-images, otherwise empty. For
its one positive tail $z$ use positive splicing in $T$. At $j$-images
of negative request prefixes prescribe the negative witnesses' tails.
At the spare positive request prefixes prescribe the inverse $l$-images
of the positive witnesses. Use bottom for missing entries. This gives
the required whole negative values after local shifts and positive values
after return and the prescribed shifts. The names within a request are
distinct and the individual is unique. The pure antecedents do not
depend on the interpretation of the names. First-order compactness of
the typed Henkin presentation, retaining C, Pure B and the fixed guarded
arithmetic disagreement, gives Possibly Witnessed Possibility for the
entire set-sized signature.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 26 December 2026.
