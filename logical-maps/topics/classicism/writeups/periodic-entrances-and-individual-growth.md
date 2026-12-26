# Varying the entrance to a periodic site

Use the [periodic terminal](witness-tree-with-collapsed-periodic-leaves.html)
with natural numbers as individuals, fixed by the integer loops.
The base has one individual, sent to zero. Every basic entrance
$e_f$ has a label $f$, a self-map of a countably infinite set $I$.
The base loops are also all self-maps, with $e_f h=e_{fh}$.
Either keep all translates $n e_f$ distinct, or put $n e_f=e_f$.

At the base give each relation an ordinary extension $E_f$ on the
whole base tuple domain at every $f$ and a whole terminal value
$T_f$ at each basic entrance. Require both to depend on $f$ only
through its restriction to one finite set $P\subset I$.
For a permutation $\pi$ require $E_{\pi f}=\pi[E_f]$, using
transport of tuples. In the free case $T_f$ is one arbitrary
terminal value independent of $f$. In the collapsed case $T_f$
is fixed by all translations but can depend on $f|_P$.
Transport is precomposition. Use top for relation names.

These conditions are preserved under transport, since precomposition
by $h$ replaces the pin by $h[P]$. At every type agreement on the
pin gives identical *whole* transports, by testing all continuations.
For an abstraction take the union of the parameter pins. The parameters
therefore agree on every local argument, and permutation equivariance
follows from the induced bijections of the domains. At the terminal
the parameter list is respectively independent of $f$ or fixed by
translations, so the same holds for the term. Application is by sections,
quantification over all local objects and necessity over all arrows.
Composition gives substitution and the conversions, and agreement at
all observations on every local tuple gives equality of abstracts.
A current singleton at the base is admitted. Extend it by permutation
on restrictions to a pin of its tuple that agree with a permutation,
and use empty rows elsewhere, including at entrances. This separates
literal objects and completes the check of C.

At the terminal apply the [periodic coordinate lemma](periodic-integer-entrance.html#periodic-coordinates)
to the integer index. Every nonempty scalar splits.
An occupied ordinary row splits by testing equality of images of two
fresh indices. This also works at a collapsed entrance. With free
translates split the terminal part by doubling its period, keeping
the same value at all basic entrances. Thus Atomlessness holds
necessarily. The terminal supplies all finite individual sizes,
while the base fails the instance asking for two. The
[period test](witness-tree-with-collapsed-periodic-leaves.html)
refutes Weakly Inextensible Comprehension at the terminal in both cases.

## Free translates

Suppose a predicate necessarily accepts every original argument of
a relational type. For an ordinary row $f$, extend its restriction
to the predicate's pin to a surjection with a section. Transport
along this surjection is onto, so the unchanged row accepts every
argument. At an entrance any terminal object lifts by using it,
translated back as needed, at every basic entrance. Terminal loops
are invertible. This gives necessary BF for relational inputs.

## Collapsed translates

Use [amalgamation on pins](symmetric-integer-paired-stages.html).
For a family pinned by $P$, take at $f$ the union of member rows at
maps agreeing with $f$ on $P$, separately for ordinary and entrance
rows. The latter remain translation invariant. For the leastness
test move the contributor's extra pin off the proposed bound's pin
by a permutation fixing $P$, then amalgamate the two prescriptions
on the pins by an arbitrary map. The same argument applies to both
kinds of rows. This gives Boolean Completeness.

For Inextensible Comprehension take a current field $E$ pinned by $P$.
As for [paired stages](symmetric-integer-paired-stages.html), use
empty entrance rows and at $f$ include precisely the $ua$ for $a\in E$
where $u$ agrees with $f$ on $P$ and is injective on a finite pin
$M\supseteq P$ of $a$. This is pinned and equivariant. The identity
row is $E$ because an injection on $M$ fixing $P$ extends to a
permutation fixing $P$.

After $h$ let a tester pinned by $Q$ necessarily accept the members
at that row. For $ua$ contributed at $gh$, choose $i$ agreeing with
$h$ on $P$ and sending $M\setminus P$ injectively off $Q\cup h[P]$.
This is injective on $M$ since $gh$ is injective on $P$. Choose $j$
agreeing with $g$ on $Q\cup h[P]$ and with $ji=u$ on $M$. Then
$ia$ belongs to the row at $h$ and passes the test after $j$.
Thus $ua$ passes at $g$. The entrance rows are empty, proving weak
inextensibility after every move.
