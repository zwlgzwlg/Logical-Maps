# An isolated entrance with necessary weak rigid comprehension

Vanishing Actuality and necessary Weak Rigid Comprehension do not imply necessary Inextensible Comprehension. The same countermodel works with Truths Are ND-Necessary in place of Vanishing Actuality. Indeed, at the evaluation point both ordinary choice schemas and Inextensible Comprehension itself hold.

The construction uses the upper action of *One new individual at the upper point* (`one-new-individual-upper-point`). The important additional observation about that action is that its representative arrows give weakly rigid coextensions at **every** relational type. We add a source at which the current extensions are unrestricted and the actual point is isolated.

## The action

Use three objects with individual domains
$$
L=\{a\},\qquad E=\mathbb N,\qquad O=\mathbb N\sqcup\{d\}.
$$
Call the members of the displayed copy of $\mathbb N$ in $O$ old. The arrows are as follows.

* The only arrow into $L$ is its identity.
* The arrows into $E$ are all injections, from any of the three objects.
* The arrows into $O$ are all injections with old range, from any object, together with the permutations of $O$ fixing $d$.

Composition is ordinary composition of maps. These classes contain all identities and are closed under composition: in particular a composite ending in an old-range injection has old range, as does a composite of an old-range injection followed by a marker-preserving permutation.

The symmetry groups are trivial at $L$, the full permutation group at $E$, and the permutations fixing $d$ at $O$. We use the symmetric finite-source-pin semantics described in *One new individual at the upper point*.

Explicitly, at a source $W$ an entity $F$ of relational type with argument types $\bar\sigma$ has, at each arrow $f:W\to V$, an extension $F_f$ of tuples of entities of the indicated types at $V$. Require
$$
F_{gf}=gF_f
$$
for target symmetries $g$, and require a finite set $S\subseteq W$ such that arrows into the same target agreeing on $S$ have identical extensions. Take all such profiles. A proposition uses the empty tuple. Individual transport is the given injection, and relational transport is precomposition:
$$
(fF)_h=F_{hf}.
$$
These clauses recursively specify the domains by type. We evaluate at $1_L$ and may interpret all nonlogical relational symbols by top.

For clarity, transport takes a pin $S$ to the pin $fS$, since agreement on $fS$ gives agreement of the composites on $S$. Identity transport and composition are literal identities of the resulting entities. A source symmetry fixing a pin of an entity fixes that entity, not merely its current extension. The same assertions hold for individuals with singleton pins and for finite tuples by taking unions.

The domains satisfy the abstraction requirement. At $f$ evaluate the abstracted matrix at the target on the transported parameters, allowing all target entities as values of the bound arguments. Agreement on the union of the parameter pins gives the same transported parameters: for a relational parameter this follows by postcomposing both arrows with an arbitrary continuation. Thus the whole extension of the abstraction agrees, uniformly in its bound arguments. Target symmetries preserve evaluation, by induction, since they act bijectively on all the type domains and reindex continuations by composition with an invertible arrow. This gives equivariance, including for matrices with higher quantification and modality. The same reasoning applies to partial application. Equality is identity of entities; current coextension need not be identity. This is a symmetric action model of C.

## Weakly rigid representatives at all objects

Here is a direct construction of the requisite representatives. At a source $W$, divide its arrows into kinds according to target, distinguishing also the permutations of $O$ from the old-range endomorphisms of $O$. For $E$ take representatives $1_E$ and the inclusion into $O$. For $O$ take $1_O$, a bijection onto $E$, and a bijection onto the old part of $O$. For $L$ take its identity and one injection to each of the other objects.

Enlarge pins at $O$ to include $d$. Two elementary properties of these representatives will be used.

1. For an arrow $f$ of the kind represented by $b$ and a finite source set $S$, enlarged as above, some target symmetry $g$ satisfies $gb|_S=f|_S$. This is extension of a finite partial bijection on ordinary points, with the marker condition fixed by the kind.
2. If a target symmetry $v$ fixes $bS$ pointwise, then $vb=bu$ for a source symmetry $u$ fixing $S$ pointwise. For the bijective representatives conjugate on the range, which is invariant under target symmetries. In the case of a marked source, inclusion of $d$ in $S$ ensures the conjugate fixes the marker. For the inclusion from $E$ restrict the symmetry to the old part. For the singleton representatives include $a$ in $S$, so that $vb=b$.

Let $A=X_{1_W}$ be the current extension of any admitted relation $X$, and choose its finite pin $S$ with these enlargements. In particular $A$ is invariant under the source stabilizer of $S$. For each representative $b$ set
$$
F_b=b[A]=\{b\bar x:\bar x\in A\},
$$
using actual transport of the typed tuples. By property 2 this set is invariant under the target stabilizer of $bS$. Consequently the prescription
$$
F_f=gF_b\quad\text{when }gb|_S=f|_S
$$
is independent of the witness $g$. It is equivariant and $S$-pinned, since the pin distinguishes the two endomorphism kinds at $O$. Thus it defines an admitted profile, whose current extension is $A$.

For weak persistence, suppose $\bar x\in A$ and let $f$ be arbitrary. Apply property 1 with the union of $S$ and pins of the entries of $\bar x$. The resulting symmetry satisfies $f\bar x=gb\bar x$, so $f\bar x\in F_f$.

For weak inextensibility, let an admitted tester $T$ necessarily accept every tuple in $A$. In particular $b[A]\subseteq T_b$ at each representative. For any $f$ interpolate by property 1 on the union of $S$ and a pin of $T$. We obtain
$$
F_f=gF_b\subseteq gT_b=T_f.
$$
Hence $F\le T$, as required. Notice that the argument tests against admitted profiles and establishes inclusion at every arrow, not just at the current extension.

The construction works equally for empty tuples and for tuples of arbitrarily high types. It applies at each of the three sources, proving necessary Weak Rigid Comprehension.

## The obstruction at the unmarked object

Adding $L$ changed no outgoing arrows or domains at either upper object. The [missing-marker lemma](one-new-individual-upper-point.html#missing-marker-lemma) therefore applies verbatim at $E$, with $d$ the new individual. The inclusion into $O$ misses $d$ and any injection back gives a composite agreeing on each finite pin with a permutation by property 1. Inextensible Comprehension fails at $E$, so its necessity fails at $L$.

## Actuality and choice at the entrance

Let $p$ be the proposition at $L$ true just at $1_L$. This is admitted, and every current truth $q$ satisfies $p\le q$. At any nonidentity arrow from $L$ there is no continuation returning to $L$, so the transported $p$ is impossible. Thus
$$
p\land\forall q\,(q\to p\le q)\land\Box(\Diamond p\to p).
$$
This proves Vanishing Actuality. Moreover for each current truth $q$ the same $p$ witnesses $\exists r\,(r\land\Box(\Diamond r\to q))$, proving Truths Are ND-Necessary.

At $L$ every external set of current typed tuples is the current extension of a profile: use that set at the identity and empty extensions elsewhere, with pin $\{a\}$. Ordinary set-theoretic selection therefore proves both Relational Choice and Transversal Choice there. In fact every such profile is inextensible. At the identity the tester condition gives current inclusion, which already gives entailment because all other extensions are empty. At each nonidentity arrow the profile transports to bottom. This establishes actual Inextensible Comprehension as well.

Finally, Relational Choice fails at $E$. Use the serial relation on individual properties and individuals requiring a member of the property when it is inhabited, with no restriction otherwise. Any current functional subrelation has a finite pin. Choose two distinct individuals outside it and take the property given by the disjunction of their two identity properties. Their transposition fixes this property as an entity and fixes the proposed selector, but exchanges its only two permitted outputs. This is impossible. Thus the choice verdict at the entrance is genuinely local.
