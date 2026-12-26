# Shifting markers, labelled entrances and split entrances

Three families of action models give separations involving inextensible comprehension. The distinction between a spelling that is merely inextensible and one that is also persistent is important in the last construction.

## Table semantics

Use the symmetric action construction of **One new individual at the upper point**, with the support conventions specified below. Each site has an individual domain, arrows of individual maps and a group of symmetries among its endomorphisms. Composition is ordinary composition. There is a distinguished individual $d$ preserved by every arrow. Interpret individual constants by $d$ and relational symbols by top.

Recursively, a relation at $W$ is a table assigning to every $f:W\to V$ a subset $F_f$ of the entire appropriate tuple domain at $V$. For propositions use the empty tuple. Require

$$F_{gf}=gF_f$$

for target symmetries $g$, and require an allowed source pin $N$ such that arrows to the same target agreeing on $N$ have identical rows. Current extension is $F_1$; transport is $(fF)_k=F_{kf}$. Individual transport is the given map.

Pins are closed under finite unions and their images are contained in allowed target pins. These facts suffice for the usual closure argument, even when pins are not finite. Agreement on a pin gives equality of whole transports by postcomposition. Transported tables are therefore admitted. Symmetries act bijectively at every type. Evaluate a matrix at each arrow on the transported assignment, with full local domains at binders. The union of the free parameter pins suffices, and equivariance follows by relabelling the bound variables. Abstraction gives an admitted table; application slices rows at transported arguments. These clauses give substitution, both conversions and identity of abstracts of equivalent matrices. Tables with rows $\{fx\}$ separate unequal current values, so equality is literal identity. Necessity tests all outgoing arrows; native entailment is rowwise inclusion. This verifies the interpretation of C, including for the constant arrows used below.

Call a tester $T$ accepting for a current tuple extension $A$ if $fx\in T_f$ for every $x\in A$ and outgoing $f$. Weak inextensibility of $Y$ says that $Y$ lies below every tester accepting for $Y_1$. Weak rigidity adds that $Y$ itself is accepting. Inextensibility and rigidity require the respective weak conditions at all transports.

### A criterion for Boolean completeness

Partition outgoing arrows by target and kind, choosing a representative $b$ of each kind. Suppose allowed pins can be enlarged to distinguish the kinds, and every arrow of a kind agrees on any enlarged pin with some $gb$, for a target symmetry $g$. Suppose also that for every enlarged pin $N$ and target symmetry $g$ fixing $bN$ pointwise there is a source symmetry $u$ fixing $N$ pointwise with $gb=bu$.

A profile of representative rows invariant under the respective stabilizers of $bN$ then determines an admitted table: interpolate on $N$ and translate the representative row. Invariance gives well-definedness, and interpolation on the union of two pins makes order componentwise inclusion. For an admitted family $X$ pinned by $N$, take

$$J_b=\bigcup_{F\in X_1}F_b.$$

Indeed $gF_b=F_{gb}=(uF)_b$, and $u$ permutes $X_1$. Thus this profile has the required invariance and gives the least upper bound. Taking the complement of the join of the complements gives the required greatest lower bound. The complemented family is admitted by abstraction. This argument concerns admitted families at arbitrary relational types, not arbitrary external collections.

## The anterior site of the shifting markers

The upper site $S$ has ordinary individuals $D=\{d\}\sqcup\mathbb N$ and markers $c_0,c_1,\ldots$. Its arrows are injections fixing $d$, mapping ordinary individuals to ordinary individuals, of the following kinds $(m,n)$ for $m,n\geq0$:

$$f(c_i)\in D\quad(i<m),\qquad f(c_{m+j})=c_{n+j}\quad(j\geq0).$$

These maps compose: a tail shift followed by a tail shift again takes an initial segment into the ordinary part and translates the remaining tail onto a tail. Symmetries are all permutations of $D$ fixing $d$, extended by fixing every marker. Allowed pins contain all markers, $d$, and finitely many further ordinary individuals. The image of such a pin is contained in another such pin, since only finitely many markers become ordinary.

Adjoin $R=\{d\}$ with its identity and the unique entrance into $S$, and no return. Designate $R$. Its pins can be the whole singleton.

For each upper kind choose $b$ mapping $D\sqcup\{c_i:i<m\}$ bijectively onto $D$, fixing $d$, and having the prescribed tail. The marker pin distinguishes the kinds. Interpolation requires only a finite partial permutation on $D$: the entire marker tail already agrees. If $g$ fixes $bN$, its restriction to $D$ conjugates along the displayed bijection to a permutation fixing every deleted marker and the pinned ordinary individuals. Extending by the identity on the remaining markers gives the required $u$. The unique anterior arrows satisfy the criterion immediately. Thus Boolean completeness holds necessarily.

### The two tail shifts

The following argument also covers [the model with separate slots](marked-tail-shifts-with-universal-exits.html#marked-tail-shifts).
Use the kind $(m,n)$ when exactly the first $m$ markers become ordinary
and the tail maps onto the markers from $n$ onwards. A second kind
$(u,v)$ gives composite kind
$$
(m+\max(u-n,0),\ v+\max(n-u,0)).
$$
This follows by counting further deletions or the remaining gap.
A return to kind $(0,0)$ is therefore impossible for $m>0$ and
otherwise requires exactly $(n,0)$.

Suppose each kind interpolates by target symmetries on every allowed
pin. Then all propositions are constant on each kind. Suppose further
that the event $w$ of kind $(0,0)$ alone, false at any exits, is
admitted. Every transport of $w$ is bottom or a single kind,
since exits cannot return. Thus $w$ is a true strong atom.

In both versions the shift $h$ of kind $(0,1)$ misses the first marker.
For the [missing-marker lemma](one-new-individual-upper-point.html#missing-marker-lemma)
use a tester excluding this marker at $h$ while accepting all images.
The second tester excludes the image of the first marker under each
core arrow. By injectivity it accepts every other individual. Give both
testers full exit rows. A return of kind $(1,0)$ after $h$ yields kind
$(0,0)$, hence agrees with a symmetry on any pin. Whenever these tests
are admitted, Inextensible Comprehension fails at the shift site.

Here the pin of all markers allows $w$, the first test allowing just
ordinary individuals and the marker tail in the image, and the second
test as stated. Interpolation was proved above. At $R$ the identity
event becomes impossible on entry. Thus we obtain necessary Strong
Actuality and Vanishing Actuality at $R$, with failure of necessary
Inextensible Comprehension. The application to Strong Actuality here
is by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 26 December 2026.

Every anterior proposition transports to a constant proposition at $S$, since every composite entrance is the same entrance. For a current anterior truth the identity-only proposition witnesses ND-necessity: it is impossible after entering $S$. For a truth transported to $S$, top witnesses ND-necessity there. This proves the entailment schema at $R$. A current truth at $R$ is either identity-only or top; in either case the identity itself witnesses the Grzegorczyk requirement.

## Marker-detecting entrances and permanent codes

Here all pins are finite. Use sites $E_j,O_j$ for $j\in\mathbb N$, with common ordinary part $D=\{d\}\sqcup\mathbb N$ and one additional marker $*$ at each $O_j$. All upper maps fix $d$ and are injective. Into any $E_j$ allow all such maps. Into $O_j$ allow all such maps avoiding $*$, and additionally all bijections from any $O_i$ fixing $*$. Symmetries are the full permutations fixing the distinguished points at the site. These arrows compose.

The designated site $R$ has domain $D$, only its identity endomorphism, and all injections fixing $d$ into every upper site, including those hitting the marker. There are no returns to $R$; its symmetry group is trivial. Postcomposition preserves the permitted entrances.

### Strong atomicity at the anterior site

The following events at $R$ are admitted:

- the identity alone;
- ending at $E_j$, for each $j$;
- ending at $O_j$ and mapping a specified $a\in D\setminus\{d\}$ to $*$, for each $j,a$.

Each is an atom. Within each event any two arrows agree up to a target symmetry on any prescribed finite pin, enlarging it by $a$ in the third case. Thus no admitted proposition splits the event.

The identity event transports to bottom along every entrance. The $E_j$ event transports to the event of ending at $E_j$ at either kind of upper source, again an atom by finite interpolation. The marker event transports either to bottom or, when the entrance maps $a$ to the marker, to the event of a marker-preserving bijection into $O_j$. This too is an atom by interpolation. Consequently every one of the listed atoms is strong: its transports are atoms or bottom and so decide every local proposition.

Every nonempty anterior proposition contains one of these events. The only case needing more than interpolation is an occupied entrance into $O_j$ avoiding $*$. Change that entrance off the proposition's finite pin to hit $*$ at a fresh source individual. The resulting occupied entrance belongs to a listed marker atom. This proves strong atomicity at type $t$.

### Rigid analysis at the relational types

We give a cardinal bound together with permanent codes attaining it. Put $\kappa_e=\aleph_0$. For $\tau=\bar\sigma t$ put

$$\kappa_\tau=2^{\max(\{\aleph_0\}\cup\{\kappa_{\sigma_i}:i\})}.$$

Every domain at type $\tau$ has size at most $\kappa_\tau$. Indeed there are countably many finite pins, and for a fixed pin only countably many target-and-restriction pairs. Each row is a subset of the target tuple domain, giving the bound inductively, including for the empty tuple.

At each relational type construct $\kappa_\tau$ distinct values $c_s^W$ at every site $W$, indexed by the same set at every site, with

$$f c_s^W=c_s^V\qquad(f:W\to V).$$

For types with only individual arguments, including propositions, use subsets of $\mathbb N$: the row is full or empty according to membership of the target label, assigning $R$ label zero. Every site reaches every upper label. For the other types choose a relational argument of maximal cardinal bound. For each subset of its code index set, use the table testing membership of that argument in the indicated codes at the target, ignoring other arguments. These tables are equivariant and need no pin, transport as asserted, and are distinct already by their current extensions in this latter construction. This proves the induction.

At every relational type choose continuum many of these codes to carry a standard copy of the real number structure, including its natural numbers. Interpret each constituent relation by its prescribed extension on these codes at every target, empty elsewhere. Each constituent is admitted and rigid: at every arrow its extension is exactly the direct image of the current extension. In particular this argument establishes weak inextensibility using only admitted testers, and works at every transport.

For each finite arity take all external subsets of the corresponding power of the chosen carrier and spell them by the same permanent-row prescription. These relations are rigid, distinct, and transport to their corresponding spellings. The property whose instances are exactly these spellings at each target is itself admitted and rigid, again by the direct-image criterion. Necessarily every local relation agrees on the carrier with one of them. All ordinary relations on the copy are therefore represented at each site, so the standard real structure satisfies the second-order requirements there. This supplies the witnesses simultaneously for every required finite list of powers.

At type $e$ there is no possible real number structure. At an upper site, a proposed structure has a common finite pin for its constituents. A transposition outside that pin preserves the structure, precluding a linear ordering of an infinite carrier: any infinite invariant carrier contains two such interchangeable individuals. At $R$ every external relation on individuals is a current extension, by using empty entrance rows. Thus the second-order requirements there have full individual semantics, and a countable domain cannot contain a complete real ordered field. The individual instance is consequently vacuous. This proves second-order analytic necessitism at $R$.

For the same [lemma](one-new-individual-upper-point.html#missing-marker-lemma) use $E_0\to O_0\to E_0$. The first tester has full $E_j$ rows and ordinary-only $O_j$ rows. The second is $x\ne\ast$. The injections fix $d$, so the composite agrees on each finite pin with a permutation fixing $d$. Thus the universal individual extension has no inextensible spelling at $E_0$.

## An intermediate marker with and without returns

Use $R=\{d\}$ and successive sites $A,B,C$ with ordinary part $D=\{d\}\sqcup\mathbb N$ and an additional marker $*$ at $B$ only. Ordinary endomorphisms are all injections fixing $d$ and, at $B$, fixing $*$. Ordinary forward arrows are all injections fixing $d$ from $A$ to $B$ avoiding $*$, from $B$ to $C$, and from $A$ to $C$. There are no ordinary backward arrows. In both versions add one arrow from $R$ to each upper site. In the split version only, add also the returns to $R$ and the constant map with value $d$ between every pair of upper sites. These arrows compose, since any composite involving a constant is constant. Symmetries are the ordinary permutations; pins are finite. Designate $R$.

The Boolean completeness criterion applies. Distinguish constant arrows by pinning a movable ordinary individual, and include the marker at $B$. Use identity representatives for ordinary endomorphisms, the ordinary inclusion for $A\to B$, and bijections onto $C$ for the other ordinary forward kinds. Finite interpolation and restriction followed by conjugation give the two hypotheses; at $B$ the marker pin ensures that conjugation fixes the marker. Constant and singleton arrows have symmetry-fixed images. Thus Boolean completeness holds necessarily.

In the split case the [section argument for supported stages](functional-choice-over-supported-stages.html) applies. Each entrance $h$ has a left inverse at every type and is fixed by every target symmetry. For chosen whole outputs $v(x)$ prescribe the section $v(x)_h$ at $hx$ and empty sections off this image. This gives Functional Choice.

In both cases the [common entrance argument](an-omitted-individual-visible-only-at-the-middle-object.html) gives rigid spellings and Weakly Rigid Power at $R$. At an upper site take any admitted table and retain only its ordinary endomorphism rows, making all other rows empty. This is admitted and coextensive. At an ordinary endomorphism its transport equals a symmetry transport by interpolation on its pin. At all other arrows its transport is zero, since no continuation restores an ordinary endomorphism. The spelling is weakly inextensible: on ordinary endomorphisms interpolate by a symmetry on the union of its pin and the accepting tester's pin, and use acceptance at that symmetry. The same argument applies to symmetry transports. Hence inextensible comprehension holds necessarily.

At $A$ take the individual property $Y$ full on ordinary rows to $A,C$, ordinary-only on ordinary rows to $B$, and $\{d\}$ on constant and singleton rows. This admitted table is accepting for its universal current extension. Every accepting tester contains it: on an ordinary row, any desired ordinary target individual can be put in the range of an injection agreeing with the given arrow on the tester's finite pin, and on constant rows acceptance forces $d$. Thus $Y$ is weakly rigid.

Here the [missing-marker lemma](one-new-individual-upper-point.html#missing-marker-lemma) applies just to $Y$ itself. Use $Y$ as first tester at the inclusion $i:A\to B$. At $B$ exclude $k(\ast)$ on ordinary rows $k$ and use full rows otherwise. Pin $\ast$ and one movable ordinary point to distinguish ordinary and constant rows. The test accepts $Y_i$ by ordinary injectivity, but $Y_{ki}$ contains $k(\ast)$ for ordinary $k:B\to C$. Thus $Y$ is not rigid. This refutes necessary tame rigidity at $R$, without asserting failure of local tame rigidity there.
