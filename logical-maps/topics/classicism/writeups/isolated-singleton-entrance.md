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

The pinning rule at $L$ allows any current row and any equivariant
family of rows at the entrances. Indeed the single point $a$ determines
the whole arrow once its target is given. Use $1_L$ for evaluation and
top for each nonlogical relation.

## Weakly rigid representatives at all objects

Use the representatives and the two interpolation facts of
[Boolean Completeness at both objects](one-new-individual-upper-point.html),
including $d$ in pins at $O$. At $L$ use the identity and one entrance
to each other site, with pin $\{a\}$. Every other entrance of its kind
differs by a target symmetry, since the ordinary points form one orbit.
A symmetry fixing the image of $a$ fixes the representative itself.

For any source let $A$ be a current tuple extension with pin $S$.
Use the same prescription as for joins, this time with representative
rows $F_b=b[A]$. A target symmetry $v$ fixing $bS$ satisfies $vb=bu$
for a source symmetry $u$ fixing $S$. Thus $vF_b=F_b$, and setting
$F_f=gF_b$ whenever $gb$ agrees with $f$ on $S$ gives a well-defined
admitted table. Its identity row is $A$.

For $x\in A$ interpolate on $S$ enlarged by a pin for $x$. This gives
$f x=gbx\in F_f$. If an admitted tester $T$ necessarily accepts every
member of $A$, then $F_b\subseteq T_b$ at every representative.
Interpolating instead on $S$ enlarged by a pin for $T$ gives
$F_f=gF_b\subseteq gT_b=T_f$. This proves weak persistence and weak
inextensibility at every site and every type.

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
