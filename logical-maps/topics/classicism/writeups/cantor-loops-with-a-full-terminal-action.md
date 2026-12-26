# Cantor loops with a full terminal action

The [[modal-b-and-necessary-rigid-comprehension-imply-atomicity|transfer of Atomicity]]
uses B at the root. Even with full necessary Rigid Comprehension, necessary
.3 cannot replace B, already at type $t$.

## Two sites

Let $K=2^{\mathbb N}$ with addition modulo two. Take sites $r,z$, with loops
$K$ at each, one copy of $K$ from $r$ to $z$, and no arrows back. Compose by
adding labels. Use singleton individuals with the unique maps, and take all
relational names to denote top. Evaluate at the identity of $r$.

Use the [[models|action semantics]] with full tables at $z$. At $r$ an object
$X$ of relational type gives two tables of extensions on target tuples,
one for loops and one for exits. Require a finite set of coordinates $S$
such that in each table labels agreeing on $S$ give identical extensions,
uniformly over all argument tuples. On the loop table also require
$$
 X(g)=g[X(0)] ,
$$
where $g$ acts on tuples by transport. There is no such requirement on
the exit table. The conditions are recursive in the argument types,
including the empty tuple for propositions.

Translation preserves finite dependence. After transport along a loop
$h$, the loop condition holds since $X(g+h)=g[X(h)]$. Transport along
an exit always lands in the full terminal domains. At $r$ singleton
tests are available. For a current tuple use the singleton of its
transport at each loop and empty exit rows. The union of the finitely
many coordinate sets of the arguments suffices, since agreement on
these coordinates remains agreement after adding any further label.

Loop transports at $r$ are bijections preserving current application by
the loop condition. They preserve satisfaction by induction, using those
bijections for quantifiers and the permutation of outgoing arrows by
precomposition for the modal clause. Thus an abstraction, evaluated
at every arrow on all target arguments, satisfies the loop condition.
It also has finite coordinate dependence. For two labels with the same
target, agreement on the union of the coordinate sets of its parameters
gives identical transported parameters as **whole objects**, since any
continuation adds the same label to both. This includes continuations at
$z$. The body therefore yields the same extension at the two arrows.
These checks give closure under application and abstraction and the
usual action interpretation of C with literal identity.

## Rigid images and atomless exits

Let $A=X(0)$ be the current extension of any root relation. At every
arrow $f$ out of $r$, prescribe the row $Y(f)=f[A]$. A loop $h$ zero on
$S$ preserves $A$ since $h[A]=X(h)=X(0)$. Two arrows to the same site with
labels agreeing on $S$ differ by precomposing with such a loop. Thus $S$
suffices for $Y$, and the loop condition holds by definition.

These images compose exactly. At every observation the next image contains
the transports of all present members, giving persistence. Every member
at the next observation also comes from a present member, so a tester
necessarily accepting each present member accepts every later member.
This gives inextensibility throughout. At $z$ the same image prescription
is unrestricted. Hence Rigid Comprehension holds necessarily.

Any two arrows out of either site are comparable by postcomposition,
using addition of the difference of their labels. A failure of .3 would
give one arrow with $\Box p\land\neg q$ and another with
$\Box q\land\neg p$, contrary to either comparison. This proves necessary .3.

Finally take the proposition false on all loops at $r$ and true on all exits.
Any nonempty part of it contains an exit cylinder fixed by finitely many
coordinates. Testing one further bit gives two nonempty parts, both
admitted. Thus there is no atom below this proposition.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026.
