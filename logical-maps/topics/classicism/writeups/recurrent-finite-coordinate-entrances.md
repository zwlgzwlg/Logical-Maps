# Recurrent finite-coordinate entrances

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026.
Represented powers by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 26 December 2026.

Every site can return to the entrance, which gives Signature B.
A fresh coordinate picks out a self-atom at the entrance. Two returns
at a later site prevent necessary Strong Actuality.

## A recurrent action category

Start with the [[descriptor-entrance-to-two-returns|two-return category]]. Denote it by $D$. Its objects are $w,v$, with arrows $f:w\to v$ and $l_0,l_1:v\to w$ satisfying $l_i f=1_w$. The endomorphisms at $w$ consist of the identity, and those at $v$ are $1_v,fl_0,fl_1$.

For $b\in D$, let $L_b$ be the finite set of subsets of the outgoing arrows of $D$ at $b$. An internal arrow $h:b\to c$ acts by
$$
h_*U=\{k:c\to d:kh\in U\}.
$$
Write $M_b=L_b^{\mathbb N}$, with the coordinatewise action.

Adjoin an object $r$. Give $r$ phase zero and $w,v$ phase one. Arrows have nonnegative integer lengths, changing phase by their length modulo two. The length-zero arrows are exactly the arrows of $D$ and $1_r$. At every compatible positive length, from any given source there is one arrow into $r$, and the arrows into $b\in D$ are indexed by $M_b$.

Lengths add under composition. If the second arrow has positive length, retain just its index, if any. Postcomposition by an internal arrow $h$ transforms the index by $h_*$; postcomposition by an identity does nothing. On length-zero arrows use the original composition. These rules are associative: the index of a composite of positive length is that of its last positive-length factor, acted on by the subsequent internal composite. In particular there are no additional identifications of internal arrows.

Every object can reach every other object. Unlike a collection of separate terminal copies, this category permits repeated returns to the entrance.

## Typed domains and comprehension

Use a singleton individual domain with identity transfers. Inductively, a relation at $a$ has an extension on the appropriate target tuples for every outgoing arrow of $a$. Transport is restriction by precomposition: the extension of $h_*F$ at $k$ is that of $F$ at $kh$. Impose the following condition on the profiles admitted at every relational type:

* For each positive length $j$ and target $b\in D$, the **whole transported entity** along the arrow indexed by $s\in M_b$ depends on only finitely many coordinates of $s$.

The finite set may depend on the entity, length and target. This condition is preserved by transport: precomposing a positive-length family leaves its index unchanged. The definition is well-founded by type, since equality of the transported profiles is agreement of their extensions at all continuations and all lower-type tuples. In particular, it need not be defined by quantification over a previously constructed domain of the same type.

Here and below a profile supported just at the identity, with an arbitrary extension there, is admitted. Indeed no positive-length arrow has an identity composite. Thus every external set of current tuples is an admitted current extension, although its identity-supported representative need not be rigid.

For lambda closure, give a lambda at each outgoing arrow the extension computed by its body with the transported parameters and the target arguments. Its restriction along an arrow is the lambda computed at the target with the transported parameters. This is the usual simultaneous term and satisfaction induction: application uses the extension at the current identity, quantifiers range over the target domains, and modal evaluation uses all continuations, with their specified composition. Equality compares entire entities. For a positive-length indexed family, fix the union of the finite coordinate sets for the finitely many free parameters. Agreement there gives identical target parameters, hence identical lambda profiles, including at all further continuations. This proves admission, not just finite dependence of the current extension. The induction works for arbitrary higher quantifiers. It supplies the typed action semantics of C with literal profile identity. Interpret every relational signature constant by top, coherently at all objects.

## The modal verdicts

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

## Cardinality and analysis

At each object there are infinitely many admitted propositions: take the singletons of the positive-length arrows into $r$ at distinct compatible lengths. The ordinary finite Frege numerals have their usual current counting extensions, by induction using removal of one member. All the finite sets needed in that induction are admitted current extensions. The external set of these numeral denotations itself has an identity-supported representative at each object, giving an inductive test that excludes every other candidate for finite cardinality. Consequently every canonical natural number at every object counts some current property of propositions. This gives necessary Potential Infinity at $t$.

For both analytic schemas apply the [recurrent colouring argument,
§§1–3](analytic-necessitism-instance-by-instance.html). Partition the lengths
into infinite sets $J_n$, and colour an arrow by $n$ if its length lies in $J_n$.
Every arrow extends to every greater length, hence to every colour.
The proposition $d_A$ for $A\subseteq\mathbb N$ repeats the bit for $n\in A$
at all lengths in $J_n$. Its transport depends only on length and target.

The crucial point for the second-order schema is the support of the powers.
For every $T\subseteq\mathcal P(\mathbb N)^k$ give $\hat T$ at $h$ the tuples
$(h_*d_{A_1},\ldots,h_*d_{A_k})$ with $\bar A\in T$. At a continuation $u$
the same prescription uses $uh$, whose length is the sum of the lengths.
Thus the *whole* $h_*\hat T$ depends only on the length and target of $h$.
The property with row $\{h_*\hat T:T\subseteq\mathcal P(\mathbb N)^k\}$ at
$h$ has the same property, by the same calculation at $uh$. All these tables
are admitted with empty coordinate support. This settles all relational
types. The individual case is vacuous because the domain is a singleton.

## Mathematical Possibilism

Use the [[universal-actual-diagonal-tails|one-individual ordinal bound]] for Mathematical Possibilism. The inexact individual ordinal benchmark is bounded by the three closed well-order thresholds. The bound uses the singleton individual carrier, permanently singleton here too. At $r$ every actual injection, subset and coding graph on current entities is available by identity support. If a Boolean carrier were infinite, take a countably infinite subset $Y$. Then $H<Y$, and any admitted subset strictly smaller than $Y$ is finite, since every external bijection of an infinite subset with $Y$ is admitted. Its full finite power can be coded in a finite subset of $Y$ by the ordinary membership graph, covering all current extensions, not just rigid ones. Thus $Y$ is power-closed. Small carriers are consequently finite.

A finite Boolean algebra with $k$ atoms is represented by the interval below the union of $k$ distinct singleton arrows from $r$ into $r$. Every subset of this finite support is admitted, and there are no other propositions below its union. The ordinary Boolean representation by subsets of the atoms gives an admitted current isomorphism graph. For the trivial algebra use bottom. This proves Forcing Possibilism at every admitted carrier type.
