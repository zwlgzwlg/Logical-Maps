# A return forest with mates and converging entrances

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026.

We combine the exact observations of the [return forest](return-forest.html)
with the individual maps of [paired and unpaired priorities](paired-and-unpaired-priorities.html).
The complication is that some individual maps miss a point, which
jeopardizes Barcan. At the root we approximate each such observation
by surjective ones. Inside the positive levels we keep the maps exactly
as they were. Work in ZFC.

## Individuals and entrances

Use the same countable set $D$ at all heights. There are infinitely
many unpaired individuals $E$, including a distinguished $o$, and
infinitely many disjoint pairs. Write $x\sim y$ for distinct mates.
At positive heights let $M$ consist of the maps $h:D\to D$ satisfying
$$
 h(o)=o,\qquad h(x)\sim h(y)\ \Longrightarrow\ x\sim y.
$$
This is a monoid with composition $gh=g\circ h$. For instance one
may replace the value of any point other than $o$ by any unpaired
point. If an unpaired point maps to a paired point, the mate is
missing from the image. A row indexed by $h\in M$ has pin $S\subset D$
when it depends only on $h|S$.

Take primary labels $i<\omega_1$ and close under adjoining fresh labels
$\alpha(h,n)$ for $h\in M$ and $n\in\mathbb N$, in a free tree of arbitrary finite
depth. Each label $\alpha$ carries an individual map $u_\alpha$ from
the root into height one. Primary maps are identity. Make
$u_{\alpha(h,n)}$ agree with $hu_\alpha$ on the first $n$ individuals
of a fixed enumeration, fix $o$, and send the remaining unpaired points
other than $o$ onto $D$. Thus every $u_\alpha$ is onto and
$E\subseteq u_\alpha[E]$. These entrance maps need not belong to $M$.
The return and numerical lifts on individuals are identities. Individual
names denote $o$ and relation names denote top.

## Exact root tables

Work by type, simultaneously over heights. For a relational type let $A_m$
be the already constructed product of argument domains at height $m$,
a singleton in the nullary case. The root has exact tables of extensions
$$
 B^x(w)\subseteq A_0,\qquad
 U^x(w,\alpha,h,s)\subseteq A_{1+|s|},
$$
where $w$ is a finite word of pairs $(\beta,g)$ and $s$ a finite numerical
word. Write $x_w$ for restriction by prefixing $w$. At each $w$ let
$$
 C^x_{w,\alpha}(h)=
 \left(x_{w(\alpha,h)},(U^x(w,\alpha,h,s))_{s}\right).
$$
These expressions only refer to raw tables on finite words. Require:

1. $x_{w(i,1)}=x_w$ for all but countably many primary $i$.
2. For each $\alpha$, the function $C^x_{w,\alpha}$ has a finite pin,
   including for its **whole** residual table.
3. For each $\alpha,h$ and all sufficiently large $n$,
   $C^x_{w,\alpha(h,n)}(g)=C^x_{w,\alpha}(gh)$ for every $g$.

Use literal equality, with current extension $B^x(\epsilon)$. The
individual action of a letter $(\alpha,h)$ is $hu_\alpha$.

## Positive stacks

At height one a relation has a finitely pinned function
$h\mapsto b(h)$ into root entities of its type. At higher heights it
has a single parent in the preceding height. In either case the new
layer consists of a current table $L(h)\subseteq A_m$ and a forecast
$G(s,h)\subseteq A_{m+|s|}$ for nonempty numerical $s$. Use a single
finite pin in $h$ for the whole layer. Identify forecasts agreeing for
**all** $h$ on one broad tree, a prefix-closed tree containing the
empty word and cofinitely many children at each of its nodes. Use whole
extension equality there. The actual extension is $L(1)$.

The action of $g\in M$ replaces the argument $h$ by $hg$ throughout
the stack, including $b$. This takes a pin $S$ to $g[S]$. Return $j$
drops the last layer, using $b(1)$ at height one. Thus return from any
height above one commutes with $M$. To lift along a numerical word $s$,
at each successive nonempty prefix $v$ add the layer
$(G(v,-),[G(vu,-)]_{u\ne\epsilon})$. Denote this lift by $H_s$.
Coherent representatives give $jH_n x=x$ and commute with the action
of $M$. A change of representatives preserves the resulting whole
stacks on a broad tree uniformly in $g$, since the subtree at every
retained node is broad.

At the root the exact observation $a_{\alpha,s}x$ has height $1+|s|$.
Give it $b(h)=x_{(\alpha,h)}$. Use the indicated current rows and
suffix forecasts from $U^x(\epsilon,\alpha,h,-)$ at all prefixes of
$s$, **including** the empty prefix. Thus
$j g a_{\alpha,\epsilon}x=x_{(\alpha,g)}$. On individuals $a_{\alpha,s}$
acts by $u_\alpha$.

## Terms

At the root use all word restrictions and all $g a_{\alpha,s}$ on
each restricted assignment. At a positive height use the ordinary
$M$-images of every positive ancestor, including the present height,
and their numerical lifts modulo broad trees. Include all root
observations on returning from each height-one image. Use the current
semantic clauses on each observed assignment. This gives the extension
of the result at that row. In particular application slices the
operator extension at the observed argument, and abstraction uses the
body over the entire target argument domain. For the height-one function
$b$ use the whole term evaluation on the returned assignment for each
$h$. Boolean truth functions, diagonal equality and quantifier tests
have their ordinary current clauses.

Here are the closure and coherence checks.

* Whole assigned residuals at root words are unchanged under cocountably many primary returns as in condition 1. At an entrance
  a common finite pin for the assignment fixes the entire transported
  tuple, also after further ordinary moves since equality on a pin
  persists under postcomposition. Take singleton pins for the already
  entered individuals. Thus condition 2 holds for all resulting rows
  and the complete returned table. For condition 3, the assigned
  relational tables already agree in the displayed sense, and the
  individual images agree eventually by definition of $u_{\alpha(h,n)}$.
  A common threshold works for every subsequent $g$, every path, and
  all arguments of an abstraction.
* At positive heights take a common finite pin of the finitely many
  representatives. It works at all numerical extensions, and protects
  the returned root entities. Changes of representatives give the same
  shifted assignments on a common broad tree for all ordinary maps.
  Hence the resulting forecast class is well defined even for a whole
  abstraction.
* The term computation commutes with word restriction and ordinary
  maps by prefixing and composition. It commutes with return by
  deletion of rows and the clause for $b$. For an exact entrance, use
  the prescribed $U$ suffixes as forecast representatives at each
  prefix. The transported output and the output on transported inputs
  then have the same layers and forecast classes, even at exceptional
  numerical words. At positive heights the same concatenation argument
  with chosen representatives gives commutation on a broad tree
  simultaneously for all ordinary maps.

As in the full return forest this yields substitution under a binder:
first transport the substituted free term, with a common broad tree
independent of the new bound arguments. Slicing proves beta and eta
at all rows. Any current extension is available at the root, for example
by repeating it at all words and leaving the exact trees empty. At
positive heights take constant current tables. Thus current singletons
separate entities. These facts give H, and H-equivalent bodies agree at
every observed assignment and every bound tuple, giving Logical
Equivalence. Thus C holds. Necessity means top on all the indicated
observations, using one broad tree for all ordinary maps at each
forecast. Inclusion has the analogous reading. Current finiteness is
ordinary finiteness by current fullness.

## Barcan at the root

At each fixed $\alpha,s$, $a_{\alpha,s}$ is onto. On individuals this is
the definition of $u_\alpha$. For a prescribed relational stack, take
its height-one function as the returned residuals at $\alpha$. Start
at the empty prefix with the required current table and a representative
of its forecast. At each next letter of $s$ graft the next prescribed
layer and its representative forecast, changing a single immediate
subtree, which preserves the previous forecast class. All these data
together use a finite pin.

To complete this prescription to a root entity, use a repeating
initial record with empty current extension. At primary entrances use
this same record for every return and empty tree rows. Fill each
successive generation of new entrance labels by the exact rule
$C_{\beta(h,n)}(g)=C_\beta(gh)$, except that the one selected label
$\alpha$ gets the prescribed data instead, whether primary or secondary.
For a secondary label the single exception is allowed. For a primary
one it costs at most one exception to stabilization. This describes
ordinary tables on finite words: follow the repeating record until
a prescribed residual is entered and then read its given table. Each
finite shift of a pinned function still has a finite pin. This proves
the assertion.

Let all original arguments necessarily pass a predicate $X$. At the
initial record every target argument passes at every $a_{\alpha,s}$ by
surjectivity. For fixed $\alpha,h$, condition 3 on $X$ gives
$$
 a_{\alpha(h,n),s}X=h a_{\alpha,s}X
$$
for all sufficiently large $n$, so the universal passes at the right
side as well. To check **all** root words, we need the hypothesis
again on $X_{(\alpha,h)}$. At $a_{\alpha(h,n),\epsilon}$ every
target argument passes necessarily, by commutation of the exact
observation with terms, surjectivity, and the original necessary
instances. Its return is onto, since to lift an arbitrary root relation
one can use a constant function $b$, and on individuals return is identity.
For large $n$ the returned predicate equals $X_{(\alpha,h)}$.
Thus every argument necessarily passes this latter predicate. Iterate
along each finite word. This proves that the universal is top.

## An infinite inextensible property

Let $F$ have extension $E$ everywhere, including on every word and at
every layer. Every observation gives this same constant prescription.
We show weak inextensibility at all heights.

At the root suppose every $x\in E$ necessarily passes $X$. For each
$\alpha$ choose a point $z\in E$ such that $u_\alpha(z)$ lies outside
the pin of $C^X_{\epsilon,\alpha}$ and differs from $o$. This is possible
since $E\subseteq u_\alpha[E]$. For arbitrary $h$ and $y\in E$ change
$h$ just at $u_\alpha(z)$ to take value $y$. This preserves membership
in $M$ and leaves the complete prescribed data of $X$ unchanged.
The necessary instance at $z$ shows that $y$ passes at every numerical
row of this entrance at $h$, and passes **necessarily** at the
returned root $X_{(\alpha,h)}$. Iterating on words gives $F\le X$.

At positive height choose $z\in E$ away from $o$ and from a common pin
of a representative of $X$, including its lower layers and its
height-one function. On a broad tree for the necessary instance at $z$,
simultaneously for all ordinary maps, change $h(z)$ to an arbitrary
$y\in E$. Thus all those rows accept every $y\in E$. The same change
gives necessary acceptance of every $y\in E$ by every returned root
predicate, where the root argument applies. This proves inclusion at
positive heights as well. The constant prescription is consequently
inextensible, and its field is infinite.

## Finiteness for rigid relations

First, at positive height a weakly rigid relation $P$ with current
field $U$ has a common finite pin **for its members**. Take a pin $S$
for a representative of $P$, closed under mates and containing $o$.
If $g$ fixes $S$ pointwise then $g[U]\subseteq U$ by weak persistence.
For $b\notin S$ let $d_b$ send $b$ to $o$ and otherwise be identity.
We claim $d_b y=y$ for every $y\in U$.

For paired $b$ take fresh unpaired $z\notin S$. Use the tester omitting
$y$ just on the current rows where $h(z)$ is the mate of $b$, with
all other data full. Every such $h$ misses $b$ so $d_b h=h$. If
$d_b y\ne y$, all transported tuples necessarily pass the tester.
But there is such an $h$ fixing $S$, so inclusion fails, contrary to
weak inextensibility.

For unpaired $x\notin S$ take a finite tuple pin $T$ for $y$ including
$S,x$. Send $x$ to a paired $b$ outside $T$ with mate outside $T$,
fix $T-\{x\}$ and send everything else to $o$. This is an allowed $f$,
so $fy\in U$. The paired case gives $fy=d_b fy=d_x y$ by agreement
on $T$. Changing just $b$ back to $x$ restores $y$ on the left and
fixes the right side. This proves the claim. Applying the deletions
on the finitely many points of any tuple pin outside $S$ shows that
the map fixing just $S$ and sending the rest to $o$ fixes every member.
In particular each member is fixed by **every** $g$ fixing $S$.

We can now use the [weak-persistence part of the return test](descending-star-returns.html)
directly. At positive height let $B_n=G(n,1)$ be the extension of the
$n$th numerical lift. Each $a\in U$ lifts into $B_n$ for cofinitely many
$n$ by weak persistence. Use a table full except at the direct child
rows $(n,h)$ with $h$ fixing $S$, where it omits the chosen lift
$b_n$. This has the single required pin $S$. For any $a\in U$ the
parent of $hH_na$ is $ha=a$ when the omission is active. Consequently
$a$ passes except on the finitely many first branches where $jb_n=a$,
whereas inclusion fails at the identity on cofinitely many branches.
This already proves Finite Weak Rigidity at positive heights. It says
nothing about arbitrary inextensible fields, since the common pin used
weak persistence.

Finally at the root choose a primary $i$ with $P_{(i,1)}=P$.
The exact first lift is rigid, so its field is finite. By weak
inextensibility it entails the finite union of its members'
haecceities. Return gives the same finite bound on the original field.
Thus Finite Rigidity holds at every height and necessarily at the root.
