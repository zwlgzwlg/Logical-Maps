# Permuted infinite blocks with finite losses

There is a model of C satisfying necessary Grz and necessary Weakly Rigid Weak Rigidity in which Transversal fails. The construction uses a single distinguished point to which members of otherwise freely permutable blocks can be lost. The crucial feature is that every finite restriction of an arrow extends to a surjection with a section, although an arrow can erase all the information about a block carried by any prescribed finite list of its members.

## The action model

Let the base be
$$
D=\{*\}\mathbin{\dot\cup}\bigcup_{i\in\mathbb N}C_i,
$$
where the $C_i$ are disjoint countably infinite sets. Call the points other than $*$ regular. An arrow $f:D\to D$ satisfies the following conditions:

1. $f(*)=*$, and its loss set $L_f=\{x\ne *:f(x)=*\}$ is finite.
2. On the regular points outside $L_f$, the map $f$ is injective.
3. There is a permutation $\pi_f$ of the block indices such that $f(C_i\setminus L_f)\subseteq C_{\pi_f(i)}$ for every $i$.

The permutation is unique since every block has survivors. These arrows form a monoid $M$: in a composite $kf$, the additional losses are preimages of finitely many regular points under a map injective on its survivors, survivor injectivity is preserved, and the block permutation is $\pi_k\pi_f$. Take as symmetries the group $G$ of all permutations fixing $*$ and permuting the blocks. These belong to $M$.

Use the one-object symmetric ideally-full construction of *Boolean Completeness does not imply Rigid Comprehension*, Definitions 15–18 and Proposition 20, as in **symmetric-class-reflecting-surjections**. Individuals are $D$ with the indicated action, and evaluation is at the identity $1$.

For clarity, at each relational type the domain consists of all profiles $R$ of extensions $R_h$ on the corresponding tuple domain, satisfying
$$
R_{gh}=gR_h\quad(g\in G),\qquad
h|_N=k|_N\ \Longrightarrow\ R_h=R_k
$$
for some finite pin $N\subseteq D$. The symmetry condition acts on whole tuple entries, not merely their current extensions. Transport is $(fR)_k=R_{kf}$. Propositions have empty argument tuple, so their profiles are equivalently sets of arrows. Transport respects composition and the identity, and $fN$ pins $fR$ when $N$ pins $R$. In particular, agreement on a pin of $R$ implies equality of the transported entities, since agreement survives postcomposition.

These domains have the required closure at every type. Evaluation with transported parameters is equivariant under symmetries, which act bijectively on every domain. A union of pins of the finitely many parameters pins the profile of a lambda abstract: agreeing arrows transport those parameters to identical entities. Application uses the current extension of the transported relation; quantifiers range over the entire appropriate domain at the single object. Modal evaluation uses all postcompositions, so the same transport and equivariance rules apply under the modal operators. Equality is identity of entities, with the diagonal interpreted accordingly; in particular, coextension at $1$ need not be identity. This is the symmetric ideally-full model construction, and the monoid and subgroup checks above give its hypotheses for C. No additional signature resources are needed; any unneeded nonlogical names can be interpreted by $*$ or empty profiles at their respective types.

## Surjective extensions and sections

Every arrow agrees on any prescribed finite set with a surjective arrow. Keep its block permutation and the specified losses and survivor values. In each block, extend the prescribed survivor injection to a bijection from the block minus its specified losses onto its target block. Both remaining complements are countably infinite. This introduces only finitely many losses in total.

Every surjective arrow $f$ has a section $s\in M$. Send $*$ to $*$ and each regular point to its unique regular preimage. This is an injection on regular points with block permutation $\pi_f^{-1}$, and $fs=1$. The omission of an onto requirement in the definition of $M$ is important here.

## Necessary Grz

Suppose $p$ is true and pinned by $N$. Among the arrows $h\in p$ choose one maximizing $|N\cap L_h|$. Two arrows with identical losses on $N$ agree there up to postcomposition by a symmetry: their surviving finite lists have identical equality and block patterns, and the prescribed partial block isomorphism extends to a member of $G$. Consequently membership in $p$ depends only on the losses on $N$.

Losses cannot be reversed by postcomposition. If $kh\notin p$, its losses on $N$ must therefore strictly include those of $h$. Every further composite has too many losses on $N$ to belong to $p$, by maximality. Thus $h$ witnesses
$$
\Diamond\bigl(p\land\Box(\neg p\to\Box\neg p)\bigr).
$$
This works for every proposition at the single object. The closed universal axiom consequently holds necessarily.

## Exact images at surjective arrows

For a relation $R$ of arbitrary arity write $A=R_1$. Weak persistence says that $hA\subseteq R_h$ for every arrow $h$. Weak inextensibility says that every admitted tester $B$ necessarily covering each actual member of $R$ satisfies $R_h\subseteq B_h$ at every $h$. In the former condition and in the covering condition, tuples are transported componentwise as whole entities. These conditions together constitute weak rigidity.

Suppose $R$ is weakly rigid and pinned by $N$. We claim that for every surjective $f$,
$$
R_f=fA.
$$
For any finite $S\supseteq N$ use the tester
$$
(B^S)_h=\{tz:z\in A,\ t\in M,\ t|_S=h|_S\}.
$$
This is an admitted profile: it is pinned by $S$, and left composition by a symmetry bijects the two corresponding sets of witnessing arrows. Taking $t=h$ shows that it necessarily covers every actual member of $R$. Hence $R_f\subseteq(B^S)_f$.

Choose $S$ by adjoining to $N$ one point surviving under $f$ in each block meeting $N$. Given $y\in R_f$, obtain $z\in A$ and $t$ agreeing with $f$ on $S$ such that $y=tz$. The added survivors ensure that $\pi_t$ and $\pi_f$ agree on every block meeting $N$.

Let $s$ be the section of $f$ constructed above. Modify $st$ on $N$ to fix $N$ pointwise, calling the result $u$. This is an arrow. Indeed, the only changes needed are at regular $n\in N$ lost by $f$, since on a surviving $n$ we already have $st(n)=sf(n)=n$. Each restored point lies outside the regular image of $s$, so no collision is introduced. Its block is fixed by $\pi_f^{-1}\pi_t$, as required, and the loss set remains finite. Moreover $fu=t$, including at the restored points.

Weak persistence now gives $uz\in R_u=R_1$, the equality following from the pin $N$. Thus $y=f(uz)\in fA$. The reverse inclusion is weak persistence. This argument also applies to the empty tuple.

## Necessary Weakly Rigid Weak Rigidity

First, transporting any weakly rigid $R$ along any arrow leaves it weakly rigid. For surjective $f$ we have, at every surjective $k$,
$$
(fR)_k=R_{kf}=kfA=kR_f.
$$
For arbitrary $k$, replace it by a surjection agreeing on a finite pin of $fR$ and on finite pins of the entries of any tuple being transported. This gives weak persistence of $fR$. For weak inextensibility, let $B$ be an admitted tester necessarily covering the actual members of $fR$. At every surjective $k$ the displayed equality gives $(fR)_k\subseteq B_k$. At an arbitrary $k$ choose a surjection agreeing on the joint finite pins of $fR$ and $B$; the same inclusion follows. Finally, an arbitrary $f$ agrees on a pin of $R$ with a surjection $f'$, so $fR=f'R$ as entities. This proves the transport claim in full generality.

Fix any relational type and put $W=\lambda X.\operatorname{WeaklyRigid}(X)$, with $U=W_1$. The closed abstract has $W_h=U$ at every arrow. The transport claim proves weak persistence of $W$.

Let $B$ be an admitted tester necessarily covering every member of $U$, and let $h$ be arbitrary. Choose a surjection $f$ agreeing with $h$ on a pin of $B$, and a section $s$ of $f$. For any $R\in U$, the transport claim gives $sR\in U$, whence
$$
R=f(sR)\in B_f=B_h.
$$
Thus $W_h\subseteq B_h$, proving weak inextensibility. This proves the whole schema, including the proposition instance. Again the single object gives its necessity.

## Failure of Transversal and Relational Choice

Suppose a transversal $F$ at $\sigma=e$ is pinned by $P$. Choose a block $C$ disjoint from $P$. This is a realizable current extension: for $a\in C$, the profile giving the block of $ha$ when $ha$ is regular and the empty extension otherwise is equivariant and pinned by $\{a\}$.

Let $Y$ be the unique entity selected by $F_1$ with $Y_1=C$. Every symmetry fixing $P$ pointwise and preserving $C$ setwise fixes $Y$ as a whole entity, by equivariance, pinning of $F$, and uniqueness. Let $N$ pin $Y$.

Choose a permutation $g$ within $C$ moving $N\cap C$ entirely off $N$, and acting identically elsewhere. Let $f$ send the finitely many points of $g(N\cap C)$ to $*$ and fix everything else. Then $f$ fixes $N$, and $gY=Y$, so
$$
Y_{fg}=Y_f=Y_1=C.
$$
Choose a block $C'$ distinct from $C$ and disjoint from $N$. A symmetry $k$ interchanging $C$ and $C'$ and fixing all other points satisfies $kfg|_N=fg|_N$: all the relevant points from $C$ have been lost. Pinning and equivariance now give $C=Y_{kfg}=kY_{fg}=C'$, a contradiction.

For Relational Choice, use the constant extension binary profile relating each regular point to every other point of its block, and $*$ to itself. It is invariant under $G$, has empty pin, and is serial. Any functional subrelation with finite pin would give a current function commuting with all symmetries fixing that pin. In a block disjoint from the pin, a transposition fixing the input and moving its selected distinct output contradicts this requirement.

Both failures are local, so reflexivity also refutes their necessary versions. In particular the same interpretation refutes each of the three implications from a combination of Grz or necessary Grz with necessary Weakly Rigid Weak Rigidity to Transversal or necessary Transversal.


## An unrestricted predecessor

The following projection argument also applies to the [predecessor over overlapping blocks](overlapping-block-maps.html#an-unrestricted-predecessor-to-the-paired-site). Take the finite-loss site $S$ and a new isolated root $R$ with the same individuals and a basic entrance $h$ acting identically on them. Other forward arrows are precisely the composites $fh$ for ordinary loops $f$. At $R$ use an arbitrary current extension and an independent whole $S$ object. Projection $h$ reads the latter. It is onto at every type, including on tuples. Current term evaluation is unrestricted, with the entire second coordinate computed on the projected parameters. Thus projection respects application and abstraction, arbitrary bound tuples being available at their own sites. Composition gives the term laws, and current singleton tests separate whole values. Use the fixed point and empty relations for names.

The current-only bit gives Vanishing Actuality. Grz is preserved. If a root truth still holds somewhere beyond the entrance, apply Grz there. Otherwise loss is already permanent at departure. All successors have Grz, so the necessary form holds as well. The failures at $S$ immediately refute the necessary forms at $R$.

For any weakly rigid $X$ at $R$ let $E$ be the image of its current members under $h$. Persistence puts $E$ in the current field of $hX$, with all later images in the corresponding rows. Every $S$ tester necessarily accepting $E$ bounds $hX$: pair it with a full current row at $R$ and apply weak inextensibility. This proves weak inextensibility of $hX$ because its current field contains $E$. It also proves persistence by taking as tester $\lambda\bar x\,.\,\Box((hX)[\bar x])$, which necessarily accepts $E$ by transitivity. Thus $hX$ is weakly rigid. Nothing here assumes that $E$ itself is admitted.

Conversely, for weakly rigid $Y$ at $S$ pair $Y$ with the full inverse image of its current field. This is persistent. A tester necessarily accepting the inverse image projects to one necessarily accepting all current members of $Y$ by surjectivity. Thus the lift is weakly rigid. Consequently the property of weak rigidity persists from $R$ by the first direction and persistence at $S$. A tester accepting all its current members necessarily projects to one necessarily accepting all weakly rigid objects of $S$ by the converse direction. Weak inextensibility of the property there gives the required inclusion. This proves necessary Weakly Rigid Weak Rigidity.

Predecessor calculation by GPT-6.3 Astra (OpenAI) in New R-to-T, prompted by Daniel Kodsi, 25 December 2026.
