# Finite supports, free theory boundaries and narrower necessities

## 1. Principal sites

Use the arrow semantics of Classicism. Write $F_h$ for the extension of a relation at an outgoing arrow $h$, and $(hF)_k=F_{kh}$ for transport. Literal identity of relations is equality of intensions, order is inclusion at every outgoing arrow, and current coextension compares just the identity extensions.

The paired principal site is that of **symmetric-paired-sites-at-w**. The individuals of $W$ form countably many pairs; $V$ adds a singleton $*$. Arrows are all block-respecting maps between these objects. The symmetry groups are the full block-permutation groups. Admissible principal profiles are precisely the finitely source-pinned, target-equivariant profiles:
$$F_{gh}=gF_h$$
for target symmetries $g$. A pin $S$ means that arrows to the same target agreeing on $S$ have identical extensions. Enlarge pins to finite unions of blocks containing the singleton if present, called saturated pins. Every block-respecting prescription on finitely many whole blocks extends to an arrow.

The retract principal site has objects $A,B$, with arrows $1_A,1_B,f:A\to B,g:B\to A,d=fg:B\to B$, where $gf=1_A$ and $d\ne1_B$. Use a singleton and a two-point set, an inclusion and the unique return. Principal profiles are unrestricted and symmetries trivial.

We use the paired site both alone and with the following boundary, and the retract site with the boundary.

## 2. Adjoining a free theory boundary

Take a permitted signature $\Sigma$ without individual constants. The individual parameter used at the exits below is auxiliary.

Extend the pure language by a stock $L$ of arbitrary parameters, including distinct $d_c$ matching the constants $c\in\Sigma$ and an individual parameter $b$. Take $\kappa$ parameters at each type for an infinite cardinal $\kappa\ge|\Sigma|$. Write $D_\tau$ for closed terms of type $\tau$ modulo C-provable identity in this language.

Boundary objects are complete, Boolean-consistent witnessed theories $U$ containing the C theorems. Their domains are closed terms modulo the identities in $U$. Arrows $U\to U'$ are substitutions of closed terms for parameters preserving every identity of $U$ in $U'$, identified by their induced maps. Composition is substitution.

Here consistency is finite Boolean consistency with the C theorems. Any consistent diagram can first be renamed into a substock leaving $\kappa$ fresh parameters at each type, then completed by deciding sentences successively and adjoining fresh existential witnesses. Preservation of consistency at a witness step follows by generalizing the fresh parameter. This construction uses only sets and works for arbitrary $\kappa$ as above.

Truth at $U$ is membership after substituting representatives for assigned variables. To verify that relational identity really is equality of intensions, suppose $F,G$ are unequal in $U$. The positive identity diagram of $U$ together with $\neg(F\equiv G)$ is consistent. Otherwise C proves $I\to(F\equiv G)$ for a finite conjunction $I$ of diagram identities. By the C rule identifying provably equivalent formulas, the abstractions obtained by conjoining $I$ to the respective matrices are provably identical. But C proves $I\to I=\top$, by substitutivity for the constituent identities. Thus substitution and eta give $I\to F=G$, a contradiction. The argument includes propositions.

Renaming and completing the consistent diagram supplies an outgoing substitution arrow separating the extensions. Conversely an identity in $U$ gives identical extensions after every arrow. Application and abstraction are interpreted by term formation and substitution, and the witness condition gives quantification over the entire term domain.

From each principal object add an exit to each $U$ for every assignment $s$ of the parameters to entities of $U$. Postcomposition acts on assignments; precomposition by principal arrows leaves them unchanged. There are no arrows back. Every principal individual goes to $s(b)$ along this exit.

At a principal object a relational entity is now a pair consisting of an admissible principal profile and an arbitrary coordinate in $D_\tau$. Define domains by type recursion, using the enlarged argument domains in the profiles. Principal transport shifts the profile and keeps the coordinate; exit transport specializes the coordinate by $s$. These prescriptions respect composition. Distinct coordinates are separated by exits, since a nonprovable identity can be denied in a witnessed completion. Together with boundary separation this establishes literal identity of the pairs as intensions.

For closure, associate to each principal assigned individual the term $b$, and to each assigned relation its coordinate. A lambda abstraction has principal extensions obtained by evaluating its matrix with transported assignments and boundary coordinate obtained by substituting the associated terms into the abstraction. Partial application uses the corresponding sections of the principal extensions and term application in the coordinate. These prescriptions commute with transport by induction, including at exits by substitution. Quantifiers use the entire current domains; their coordinates are the corresponding quantified terms.

On the paired site, agreement on the union of the free arguments' pins gives identical transported arguments, hence identical extensions. Target symmetries act bijectively on all argument domains, leave coordinates unchanged and preserve evaluation, giving equivariance. The singleton test of any entity has the singletons of its transports as principal extensions and the corresponding identity abstraction as coordinate. Thus identity tests are admitted as well. Omitting coordinates gives the same closure checks for the unaugmented site.

## 3. Signature consequences

In the augmented sites interpret $c$ by the top principal profile with coordinate $d_c$. A closed signature identity not provable in C remains nonprovable under this parameter translation, by conservativity of adjoining arbitrary parameters. A witnessed completion denying it gives an exit where it fails. Hence it is false at the evaluation identity, establishing Maximalism.

If a pure $\exists\bar x P$ holds anywhere accessible, C cannot prove $\neg P(\bar d)$ for distinct matching parameters: generalization would contradict that witness. Complete $P(\bar d)$ consistently and use the corresponding exit. This proves Possibly Witnessed Possibility, and hence Witnessed Possibility by T.

There is also a necessary limitation. Let $\chi$ be Weakly Inextensible Comprehension at type $(t)t$. The unrestricted finite-pin countermodel of **paired-individuals-two-object**, §3, refutes $\chi$. Its current extension consisting of the tests $p_n$ is admitted without target symmetry; moving a point outside a proposed representative's pin and applying the admitted hull test $B_{\{n\}}$ contradicts weak inextensibility. Interpret the signature constants there by tops. Thus C does not prove $\chi=\top$. Maximalism requires $\chi\ne\top$, precisely $\neg\Box\chi$. Both necessary comprehension schemas therefore fail in both augmented sites, the stronger one implying $\Box\chi$ by T and normality.

## 4. Boolean completeness on the unaugmented paired site

At either object let $X$ be a property of relational entities, with current extension $E$ and saturated pin $S$. Define
$$y_h=\bigcap_{w\in E}\ \bigcap_{f|_S=h|_S}w_f,$$
where $f$ has the target of $h$, and empty intersections are universal. This profile is pinned by $S$ and equivariant by composing the indexing arrows with target permutations. Taking $f=h$ shows that it is a lower bound.

Let $z$ be any admitted lower bound with saturated pin $T$. Fix $h,f,w$ in the intersection and a saturated pin $M\supseteq S$ of $w$. Choose a block permutation $u$ fixing $S$ and moving $M\setminus S$ outside $T\cup S$. Prescribe $j=h$ on $T\cup S$ and $ju=f$ on $M$. The prescriptions agree on $S$ and extend. Equivariance and pinning of $X$ give $uw\in E$, so
$$z_h=z_j\subseteq(uw)_j=w_f.$$
Consequently $z\le y$. This proves the full GLB equivalence at every relational type, at both objects, hence necessarily.

## 5. Inextensible representatives

On either paired site let $X$ have current extension $E$ and saturated pin $S$. Define the principal profile
$$Y_h=\{ra:a\in E,\ r|_S=h|_S,\ r\text{ injective on some saturated pin }M\supseteq S\text{ of }a\},$$
with $r$ having the target of $h$. Tuple pins are unions of entry pins. Use bottom boundary coordinate when applicable. This is an equivariant profile pinned by $S$. At the identity every witnessing injection on $M$ extends to a block permutation fixing $S$, since any source singleton is already fixed. Invariance of $E$ and the identity witness give $Y_1=E$.

Fix a principal $h:A'\to B'$ and a relation $Z$ at $B'$ with saturated pin $T$ necessarily holding of every member of $Y_h$. For $b\in Y_{kh}$ take witnesses $r,a,M$. Since $kh=r$ on $S$, $h$ is injective there. Define $i$ to agree with $h$ on $S$ and send the remaining pairs of $M$ bijectively onto fresh distinct pairs outside the blocks meeting $T\cup h[S]$. Define $j$ to agree with $k$ on those latter blocks and satisfy $ji=r$ on $M$, using the inverse of $i$ on the fresh pairs. Complete both prescriptions. Then
$$ia\in Y_h,\qquad b=ra=j(ia)\in Z_j=Z_k.$$
Inclusions at exits are automatic, and after an exit $Y$ is permanently empty. This proves weak inextensibility at every transport, including for empty tuples, hence inextensibility. On the unaugmented site the construction works at every reachable object, giving both necessary schemas. On the augmented site it gives local comprehension for arbitrary principal relations.

At $A$ of the retract site simply put $Y_h=hE$ on principal arrows and use bottom coordinate. Then $Y_{kh}=kY_h$ for principal composites, which directly gives weak inextensibility after every principal transport; exits again cause no difficulty.

## 6. The modal tests

Write $N=\Box_{\ne}$ and $Dq=\neg N\neg q$. We use two [general facts about 5-necessity](../index.html#background/varieties).
First, $Np$ implies $\Box_5 p$. Indeed, if $q$ witnesses $Np$, then B
gives $\Box_5\Diamond_5 q$, and $\Box(\Diamond_5 q\to p)$ follows from
$\Box(\Diamond q\to p)$ by N. Second, Prior's Barcan argument gives
$\forall x\,\Box_5(Fx)\to\Box_5\forall x\,Fx$.

At $W$ take the property $F$ of propositions with principal extension all propositions at $W$, and at $V$ those admitting a pin omitting $*$. This is equivariant and empty-pinned; use bottom coordinate if applicable. For each proposition $z$ at $W$ take the true guard of ending at $W$ injectively on a saturated pin of $z$, false on the boundary. Any arrow seeing this guard is principal and injective on that pin, whose image therefore consists of ordinary pairs. Hence $N(Fz)$. The two facts make $p=\forall z Fz$ 5-necessary.

At the inclusion $W\to V$, $p$ fails: the proposition testing whether an endomorphism fixes $*$, false elsewhere, has no pin omitting $*$, as witnessed by the identity and a map moving just $*$. The inclusion has a left inverse, so sees every true guard. Thus $\neg Np$.

For the two-hat comparison let $q$ be any true guard at $W$ with saturated pin $S$. Use the same injectivity guard on $S$. If $h:W\to B'$ sees it, $h$ is principal and injective on $S$. For every true guard $R$ at $B'$ with saturated pin $T$, choose $k:B'\to W$ inverting $h$ on $S$ and injective on the blocks meeting $T\cup h[S]$, using fresh pairs and a fresh point for a singleton. There is $j:W\to B'$ with $jk$ fixing $T$, collapsing a pair if needed to recover the singleton. Thus $q$ holds at $kh$ and $R$ at $jk$. This proves $Dq$ at $h$. The injectivity guard converts any two-hat witness into an ND witness, with or without the boundary.

## 7. Strong actuality on the retract

Let $a$ be supported just at $1_A$, with bottom boundary coordinate. Its transport along $f$ is supported just at $g$, and its exit transports are bottom. At every accessible object the transported support has at most one arrow, so for every proposition $q$ there it is below $q$ or below $\neg q$. This proves strong actuality with its outer necessity.

Take $F$ with principal extensions all propositions at $A$ and the image of proposition transport along $f$ at $B$, and bottom boundary coordinate. Every actual $Fz$ is ND-necessary using guard $a$. Thus $\forall z Fz$ is 5-necessary by §6. It fails along $f$, since every transported proposition agrees at $1_B$ and $d$, whereas an unrestricted principal profile can distinguish them. Since $gf=1_A$, no true guard excludes $f$ from its possibility region. This refutes the five comparison.

Finally $Da$ fails at $f$: the true guard at $B$ supported just at $1_B$ is not possible after $g$, the only arrow there at which the transported $a$ holds. At exits $a$ is permanently false. Hence $a$ itself witnesses two-hat necessity of $a$, although $Na$ fails along the split inclusion $f$. This also refutes the two-hat comparison on the retract.
