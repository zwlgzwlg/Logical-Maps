# Self-atoms, recurrence and recovery

## 1. A recurrent action category

We construct a single countermodel for five implications. The starting component is the two-return category of **Descriptor entrance to the two-return category**. Denote it by $D$. Its objects are $w,v$, with arrows $f:w\to v$ and $l_0,l_1:v\to w$ satisfying $l_i f=1_w$. The endomorphisms at $w$ consist of the identity, and those at $v$ are $1_v,fl_0,fl_1$.

For $b\in D$, let $L_b$ be the finite set of subsets of the outgoing arrows of $D$ at $b$. An internal arrow $h:b\to c$ acts by
$$
h_*U=\{k:c\to d:kh\in U\}.
$$
Write $M_b=L_b^{\mathbb N}$, with the coordinatewise action.

Adjoin an object $r$. Give $r$ phase zero and $w,v$ phase one. Arrows have nonnegative integer lengths, changing phase by their length modulo two. The length-zero arrows are exactly the arrows of $D$ and $1_r$. At every compatible positive length, from any given source there is one arrow into $r$, and the arrows into $b\in D$ are indexed by $M_b$.

Lengths add under composition. If the second arrow has positive length, retain just its index, if any. Postcomposition by an internal arrow $h$ transforms the index by $h_*$; postcomposition by an identity does nothing. On length-zero arrows use the original composition. These rules are associative: the index of a composite of positive length is that of its last positive-length factor, acted on by the subsequent internal composite. In particular there are no additional identifications of internal arrows.

Every object can reach every other object. Unlike a collection of separate terminal copies, this category permits repeated returns to the entrance.

## 2. Typed domains and comprehension

Use a singleton individual domain with identity transfers. Inductively, a relation at $a$ has an extension on the appropriate target tuples for every outgoing arrow of $a$. Transport is restriction by precomposition: the extension of $h_*F$ at $k$ is that of $F$ at $kh$. Impose the following condition on the profiles admitted at every relational type:

* For each positive length $j$ and target $b\in D$, the **whole transported entity** along the arrow indexed by $s\in M_b$ depends on only finitely many coordinates of $s$.

The finite set may depend on the entity, length and target. This condition is preserved by transport: precomposing a positive-length family leaves its index unchanged. The definition is well-founded by type, since equality of the transported profiles is agreement of their extensions at all continuations and all lower-type tuples. In particular, it need not be defined by quantification over a previously constructed domain of the same type.

Here and below a profile supported just at the identity, with an arbitrary extension there, is admitted. Indeed no positive-length arrow has an identity composite. Thus every external set of current tuples is an admitted current extension, although its identity-supported representative need not be rigid.

For lambda closure, give a lambda at each outgoing arrow the extension computed by its body with the transported parameters and the target arguments. Its restriction along an arrow is the lambda computed at the target with the transported parameters. This is the usual simultaneous term and satisfaction induction: application uses the extension at the current identity, quantifiers range over the target domains, and modal evaluation uses all continuations, with their specified composition. Equality compares entire entities. For a positive-length indexed family, fix the union of the finite coordinate sets for the finitely many free parameters. Agreement there gives identical target parameters, hence identical lambda profiles, including at all further continuations. This proves admission, not just finite dependence of the current extension. The induction works for arbitrary higher quantifiers. It supplies the typed action semantics of C with literal profile identity. Interpret every relational signature constant by top, coherently at all objects.

## 3. The modal verdicts

At $r$, let $P$ be a nonzero proposition. If it holds along an arrow into $r$, the singleton of that arrow is admitted and is a self-atom: there is only the identity at length zero at its target. This includes the identity of $r$ itself.

Otherwise choose a positive length $j$, a target $b\in D$ and an index $s$ witnessing $P$. Take a coordinate $i$ outside a finite support for the transports of $P$ in this family. At length $j$ into either object $c\in D$, define $Q$ by
$$
Q(u)\quad\Longleftrightarrow\quad P(u)\ \land\ u_i=\{1_c\},
\qquad u\in M_c,
$$
and give it empty extension elsewhere. This is an admitted profile: for the internal continuations the additional test uses only coordinate $i$, and positive-length continuations either overshoot the specified level or have indices independent of the preceding index. Changing $s_i$ to $\{1_b\}$ shows that $Q$ is possible.

Whenever $Q$ holds, its transport is supported exactly at the target identity. In fact a nonidentity internal arrow $h$ sends $\{1_c\}$ to a set not containing the new identity, and all positive-length continuations leave the specified level. Thus $Q$ is a self-atom below $P$. This proves Self-Atomicity at $t$.

At $w$ the identity singleton is the unique true atom, since it is admitted and is below every truth. Its transport along $f$ holds at both $l_0,l_1$. The proposition at $v$ supported just at $l_0$ is admitted and splits that transport. The unique true atom is therefore not strong. Since $w$ is accessible from $r$, necessary Strong Actuality fails there.

For every closed sentence true at $r$, every accessible object has an arrow back to $r$, where the same closed sentence is true. The signature interpretation respects all transfers. This proves both Pure B and Signature B, as schemata rather than just their instances for the displayed principles.

## 4. Cardinality and analysis

At each object there are infinitely many admitted propositions: take the singletons of the positive-length arrows into $r$ at distinct compatible lengths. The ordinary finite Frege numerals have their usual current counting extensions, by induction using removal of one member. All the finite sets needed in that induction are admitted current extensions. The external set of these numeral denotations itself has an identity-supported representative at each object, giving an inductive test that excludes every other candidate for finite cardinality. Consequently every canonical natural number at every object counts some current property of propositions. This gives necessary Potential Infinity at $t$.

For the stronger analytic supply, choose continuum many binary sequences pairwise differing at infinitely many positions, for example by repeating each input digit on its own infinite set of positions in a partition of $\mathbb N$. At $r$ code a sequence by the proposition whose truth on an arrow of length $j$ is its $j$th digit. At any relational type use instead the full or empty extension according to that digit. These are admitted profiles. Their transports along a length-$k$ arrow are the corresponding shifted profiles, independent of the index. Distinct codes remain distinct along every arrow.

At any relational carrier type assign disjoint codes to the standard natural numbers and their full powerset. At each arrow give the number and real predicates, successor and membership exactly the extensions on the transported codes specified by these standard structures. These profiles are admitted: their transports depend on length alone. They are persistent and inextensible at every target. Indeed every later member or tuple is the image of a current one, so any tester necessarily accepting each current member accepts every later member. This verifies the leading boxes in rigidity as well. At every target every external subset of the number codes is an admitted current extension and has its designated real code. The standard structure therefore satisfies the full real-number conditions there, including the higher-order tests. This proves Analytic Necessitism; at the singleton individual carrier its antecedent is impossible.

Finally use the one-individual ordinal bound stated in **An actual S5 point with Rigid Comprehension and no necessary Transversal**, in its verification of revised Mathematical Possibilism: the inexact individual ordinal benchmark is bounded by the three closed well-order thresholds. The bound uses the singleton individual carrier, permanently singleton here too. At $r$ every actual injection, subset and coding graph on current entities is available by identity support. If a Boolean carrier were infinite, take a countably infinite subset $Y$. Then $H<Y$, and any admitted subset strictly smaller than $Y$ is finite, since every external bijection of an infinite subset with $Y$ is admitted. Its full finite power can be coded in a finite subset of $Y$ by the ordinary membership graph, covering all current extensions, not just rigid ones. Thus $Y$ is power-closed. Small carriers are consequently finite.

A finite Boolean algebra with $k$ atoms is represented by the interval below the union of $k$ distinct singleton arrows from $r$ into $r$. Every subset of this finite support is admitted, and there are no other propositions below its union. The ordinary Boolean representation by subsets of the atoms gives an admitted current isomorphism graph. For the trivial algebra use bottom. This proves Forcing Possibilism at every admitted carrier type.

## 5. Irrecoverability and the two-hat comparison

Assume Irrecoverability and Self-Atomicity at $t$. Use $N=\Box_{\ne}$,
$D=\Diamond_{\ne}$ and the notation $L,\Theta$ of the
[[irrecoverability-and-barcan-t-imply-necessary-irrecoverability|common proof, (1) and (2)]].
Self-Atomicity gives [[self-atomicity-t-implies-necessary-actuality|a true atom]]
$w$ and [[self-atomicity-t-implies-two-hat-implies-nd|the local comparison]] $H$.
Hence $w$ is [[actuality-and-two-hat-implies-nd-imply-strong-actuality|strong]].
Also $N D w$ by $H$, so $\Box(\Diamond w\to D w)$, since $w$ entails
any true witness to $N D w$.

**Excluding later failures on original propositions.** Suppose $L(p)$
holds somewhere for an original $p$. By (1), $w$ is possible there,
hence $D w$ holds there. Take a local truth $q$ which becomes impossible
after a loss and recovery of $p$, as given by failure of $G(p)$. At the
recovery $L(p)$ holds again, so $w$ is possible again by (1).
Thus from the first $L(p)$ we can reach $w\land\neg\Diamond q$.
But $D w$ applied to $q$ also lets us reach $w\land\Diamond q$.
This splits $w$ by the local test $\Diamond q$, contrary to strength.
This proves $\Theta$ even though $q$ may be new.

**Covering a possible failure of the comparison.** If $\Diamond\neg H$,
take a self-atom $a\le\neg H$. Wherever $a$ holds it is a true atom,
and $N D a$ holds there by (2) since $a$ is an original proposition.
For every truth $b$ there, $a\le b$, so $N D b$ by monotonicity.
This gives $H$, a contradiction. We have proved $\Box H$.

In particular we obtain [[necessary-strong-actuality|necessary Strong Actuality]] by
[[self-atomicity-t-implies-necessary-actuality|necessary Actuality]] and the
[[necessary-actuality-and-necessary-two-hat-implies-nd-imply-necessary-strong-actuality|boxed implication from the two-hat comparison]].
The [[central-entrance|central entrance]] shows that the hypotheses allow
failure of necessary Irrecoverability.
