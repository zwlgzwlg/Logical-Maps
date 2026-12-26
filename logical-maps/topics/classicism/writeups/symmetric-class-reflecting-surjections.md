# Symmetric ideally-full model: class-reflecting surjections of infinitely many infinite classes

Cian Dorr proposed this model on 16 October 2026. He wanted a model of C in
which each individual is contingently distinct from some other, but no
functional relation takes each individual to one contingently distinct from
it. Claude Opus 5.5 (Anthropic) fixed the arrows and wrote this
verification the same day. No Lean verification is claimed.

## The model

It is a symmetric ideally-full intensional action model in the sense of
Dorr's draft *Boolean Completeness does not imply Rigid Comprehension*
(Definitions 15–18, p. 8). By its Proposition 20 it is a model of C; for one
object, that needs only a monoid of maps on the base and a group of
permutations inside it.

- **Base.** One object, $\mathbb N$, with an equivalence relation $E$ that has
  infinitely many classes, each infinite. Write $[x]$ for the class of $x$.
- **Arrows.** The surjections $h$ that *reflect* $E$: $hx\mathrel E hy$ only if
  $x\mathrel E y$. So an arrow identifies two points only if they lie in one
  class.
  - These are closed under composition: if $kh\,x\mathrel E kh\,y$ then
    $hx\mathrel E hy$, so $x\mathrel E y$.
  - Merely "collapsing only within a class" would not be closed under
    composition. One map could send two classes into one class, and a second
    could then collapse across them.
- **Symmetries.** $\operatorname{Aut}(E)$, the permutations mapping classes
  onto classes. They are arrows, and they form a group.
- **Domains.** Each relational domain holds the intensions that are symmetric
  and pinned down by a finite set. The individuals are the base, acted on
  identically.
- **Evaluation point.** The identity arrow.

Two facts are used throughout:

- **Extension.** A finite partial isomorphism of $(\mathbb N,E)$ extends to a
  member of $\operatorname{Aut}(E)$, because there are infinitely many classes
  and each is infinite.
- **Contingent distinctness.** $x$ and $y$ are contingently distinct iff they
  are distinct and $x\mathrel E y$.
  - If $x\mathrel E y$ and $x\ne y$, a surjection of $[x]$ onto itself that
    identifies them, extended by the identity on the other classes, is an
    arrow.
  - Arrows identify only points in one class, so points in different classes
    stay distinct at every world.

## Every truth is ND-necessary

For finite $N$, let $\delta_N$ be the set of arrows that are injective on $N$
and preserve the pattern of $E$ on $N$:
$n\mathrel E n'\leftrightarrow hn\mathrel E hn'$ for $n,n'\in N$. Reflection
holds for every arrow, so only preservation is a restriction.

- **$\delta_N$ is a true proposition.** It is symmetric, pinned down by $N$,
  and contains the identity.
- **$\Diamond\delta_N=\delta_N$.** Suppose $kh\in\delta_N$. Then $h$ is
  injective on $N$. If $n\mathrel E n'$, then $kh\,n\mathrel E kh\,n'$, so
  $hn\mathrel E hn'$, because $k$ reflects $E$. So $h\in\delta_N$, and the
  other inclusion takes $k=1$.
- **Every truth pinned down by $N$ contains $\delta_N$.** Let $p$ be such a
  truth and $h\in\delta_N$. Then $h|_N$ is a finite partial isomorphism of
  $E$, so it extends to some $\sigma\in\operatorname{Aut}(E)$. By symmetry
  $\sigma=\sigma\circ 1\in p$, and $h$ agrees with $\sigma$ on $N$, so $h\in p$.

So $\Box(\Diamond\delta_N\to p)$ holds, with $\delta_N$ true, and $p$ is
ND-necessary: Truths are ND-necessary holds.

In symmetric-infinite-classes the arrows are all surjections, and this fails.
There, a surjection injective on $\{0,1\}$ can separate the classes of the
images of $0\mathrel E 1$, and nothing undoes that.

## Modalized Relational Choice fails

Let

$$U:=\lambda xy\, .\,(x\ne y\land\Diamond x=y)\lor\forall z\, .\,(z\ne x\to\Box z\ne x).$$

$U$ is necessarily serial by a theorem of C. If some $y$ is contingently
distinct from $x$, then $Uxy$. Otherwise $Uxx$ holds through the second
disjunct.

In this model the second disjunct is false of every individual, at every
arrow, because every class is infinite. Now suppose $S\le U$ were necessarily
functional. At the identity $S$ is then a function $f$ with $f(x)\ne x$ and
$f(x)\mathrel E x$.

1. Let $N$ be a finite set pinning $S$ down, and let $g\in\operatorname{Aut}(E)$
   fix $N$ pointwise. From $\langle x,f(x),1\rangle\in S$, symmetry gives
   $\langle gx,g f(x),g\rangle\in S$. Since $g$ agrees with $1$ on $N$,
   pinning gives $\langle gx,gf(x),1\rangle\in S$. So $f(gx)=g(f(x))$.
2. Take $x$ in a class $C$ disjoint from $N$, and $y'\in C\setminus\{x,f(x)\}$.
   Let $g$ be the transposition of $f(x)$ and $y'$. It fixes $N$ and $x$, so
   $f(x)=f(gx)=g(f(x))=y'$, a contradiction.

So the closed pure sentence

$$P:=\forall x\,\exists y\,(x\ne y\land\Diamond x=y)\land\neg\exists F\,\bigl(\operatorname{Functional}(F)\land\forall x\,y\,(Fxy\to x\ne y\land\Diamond x=y)\bigr)$$

is true at the evaluation point: the first conjunct by the classes being
infinite, the second by the argument above. This is the consistency premise
of maximalism-incompatible-with-modalized-relational-choice.

## Other verdicts

- **No Pure Contingency holds:** the model has one object (general argument).
- **BF holds at every type:** the arrows are surjective (the group's argument
  barcan-surjective).
- **Relational Choice and Transversal fail:** these arguments use only the
  symmetry group, which is that of symmetric-infinite-classes.
- **Intensional Choice fails at type $e$**, by a different witness from
  symmetric-infinite-classes, whose arrows can merge classes.
  - Take $F:=\lambda y\, .\,y\ne n_0\land y\mathrel E n_0$.
  - Use the arrow that collapses $N\cap[n_0]$ onto $n_0$ within its class.
  - A transposition inside $[n_0]$ that avoids the image of the pinning set
    then moves the supposed unique instance.
- **Atomlessness holds.** Split a possible proposition by whether two fresh
  points of one class are sent into one class.
- **The Axiom of Infinity at type $e$ holds**, by the group's argument.

## Weakly Inextensible Comprehension fails

Added later on 16 October, at Cian Dorr's request to see whether the
arguments for Boolean Completeness and Inextensible Comprehension in
symmetric-all-surjections (Base 1) carry over. They do not.

- **Boolean Completeness.** Base 1 gets it from Dorr's hull conditions, and
  (B1) fails here.
- **Inextensible Comprehension.** Base 1's argument needs a transversal lemma:
  an arrow $g$ fixing $S$ pointwise has, for the points of a finite $T$,
  preimages that a symmetry can move them to. When $g$ splits one class over
  two target classes, the preimages of points in both lie in one class, and no
  automorphism of $E$ does the job.

In fact both principles fail, through Weakly Inextensible Comprehension at
type $e\to t$.

Let $X:=\lambda x\, .\,\neg\, x\mathrel E n_0$. It is in the domain, since
$E$ is. Suppose $Y$ is weakly inextensible, coextensive with $X$, and pinned
down by a finite $N$.

1. **$Y\le Z^m$ for each $m\in[n_0]$.** Put
   $Z^m:=\lambda x\, .\,\neg\, x\mathrel E n_0\land\neg\, x\mathrel E m$. Its
   extension at an arrow $k$ is $\mathbb N\setminus([kn_0]\cup[km])$. If $y$ is
   an instance of $Y$, so $y\notin[n_0]$, then $ky\notin[kn_0]\cup[km]$ at
   every arrow $k$, because $k$ reflects $E$. So $Z^m$ holds necessarily of
   every instance of $Y$, and weak inextensibility gives $Y\le Z^m$.
2. **An arrow sending part of $[n_0]$ into a fresh class.** Take a class
   $D\ne[n_0]$ disjoint from $N$, and $m\in[n_0]\setminus N$. Let $k$ be:
   - on $[n_0]$, a map onto $[n_0]\cup D$ that fixes $N\cap[n_0]$ and sends
     $m$ into $D$;
   - the identity on the other classes that meet $N$;
   - on the remaining classes, which are infinitely many, a map onto the
     remaining classes other than $D$, class by class.

   Then $k$ is a surjection, the preimage of each class lies in a single
   class, and $k$ agrees with the identity on $N$.
3. **The contradiction.** By pinning and step 1,
   $Y_1=Y_k\subseteq Z^m_k=\mathbb N\setminus([n_0]\cup D)$. But
   $Y_1=\mathbb N\setminus[n_0]\supseteq D$.

So Weakly Inextensible Comprehension fails. So do Inextensible Comprehension,
which implies it, and Boolean Completeness, since Boolean Completeness implies
it too.

The recorded proof of that last implication takes the least upper bound of the
haecceities of the instances of $X$. That family is not countable in this
model, so the argument says nothing about Countable Boolean Completeness.

## Weak rigidity gives exact images

Write $A$ for the actual extension of a weakly rigid relation $F$, and $N$ for a finite pin. At every arrow $f$, we claim $F_f=fA$ (transport the whole tuple, including any relational entries). Weak persistence gives $fA\subseteq F_f$. For a finite $S\supseteq N$, use the auxiliary profile
$$
B_S(A)_f=\{tz:z\in A,\ t|_S=f|_S\}.
$$
It is $S$-pinned and left equivariant by composing with target permutations. It necessarily contains each current member of $F$, so weak inextensibility gives $F\le B_S(A)$. Conversely $F_f$ contains each $tz$ in the displayed set by weak persistence at $t$ and pinning of $F$. Thus this is also a description of $F_f$ for every larger $S$.

Take $y\in F_f$ and let $T$ be a finite pin of its tuple entries. Include an individual entry itself when it is from the moving base. Each target $E$-class has a unique source ancestor under $f$: surjectivity supplies one, and reflection prevents two. Every source class is the ancestor of some target class. Put $D=T\cup fN$ and, for each $d\in D$, choose $x_d$ with $f(x_d)=d$. Use the preceding description with $S=N\cup\{x_d:d\in D\}$ to obtain $y=tz$, where $z\in A$ and $t|_S=f|_S$. Let $L$ include $N$ and a finite pin of $z$.

Choose a target permutation $v\in\operatorname{Aut}(E)$ fixing $D$. Move the finitely many classes of $t(L)$ disjoint from $D$ to classes whose $f$-ancestors are pairwise distinct and avoid the ancestors of all classes meeting $D$. The infinitely many available source classes allow this choice. For $l\in L$ choose $u(l)$ with $f(u(l))=v(t(l))$, taking $u(l)=l$ on $N$. This finite prescription reflects $E$. Indeed, if $u(l)$ and $u(l')$ are in one class, then the classes of $vt(l)$ and $vt(l')$ share an ancestor. For the moved classes this forces the classes to coincide, and $t$-reflection gives $l\mathrel E l'$. In the other case choose $d,d'\in D$ in the two classes. The preimages $x_d,x_{d'}$ lie in one source class. Since $t(x_d)=d$ and $t(x_{d'})=d'$, reflection gives $l\mathrel E x_d\mathrel E x_{d'}\mathrel E l'$.

Every such finite prescription extends to an allowed surjection. Assign each already mentioned target class to its forced source class, allocate fresh target classes to the remaining source classes, and map each infinite source class onto the assigned target classes respecting the finitely many specified points. Thus $u$ is an arrow fixing $N$, and $uz\in F_u=F_1=A$. On $L$ we have $fu=vt$. The tuple pins give $f(uz)=v(tz)=y$, since $v$ fixes $T$. This proves the claim. Exact image extensions persist under composition and give weak inextensibility after every arrow, since every later member comes from a current member. Hence Tame Rigidity holds necessarily. The argument works in both individual-domain variants.

## Countable joins

A whole entity fixed by all symmetries fixing a finite $N$ pointwise is pinned down by $N$. To prove this for a relational entity, start with any finite pin $S$. Given $f,g$ agreeing on $N$, extend their common restriction to an arrow $h$ under which each source class is ancestor to only finitely many target classes: assign the finitely many target classes that meet $fN$ as required, then allocate remaining classes bijectively to the unassigned source classes. Map onto each assigned range, respecting the finitely many prescribed values.

Compare $f$ with $h$. For the extra points of $S$ in a class meeting $N$, choose pairwise distinct target values in $[f(n)]_E=[h(n)]_E$ for one $n$ of that class, avoiding $fN$. Preimages under $f$ and $h$ both belong to the original source class. For each class of $S$ disjoint from $N$, choose a target class whose $f$- and $h$-ancestors respectively avoid the source classes of $N$ and the previously chosen ancestors. This is possible: infinitely many different $f$-ancestors remain, and the finitely many prohibited $h$-ancestors exclude only finitely many target classes. Choose distinct target values there. The resulting lists of preimages under $f$ and $h$ have precisely the equality and equivalence pattern of the original $S$, including their relations to $N$. They extend to permutations $a,b\in\operatorname{Aut}(E)$ fixing $N$ pointwise, with $fa$ and $hb$ agreeing on $S$. Since the whole entity is fixed by $a,b$, its extensions at $f$ and $h$ coincide. Comparison of $g$ with the same $h$ proves the pin claim.

For an internally countable current family of relations, take a common finite pin $N$ of the family and its numerical indexing graph. At any index type the standard Frege numeral terms give an invariant extension that can be used at every arrow, with empty pin. The extension is inductive, so all actual Frege numbers are standard numeral denotations and are fixed by every symmetry. A symmetry fixing $N$ preserves the indexing and the family; distinct members cannot receive the same numerical label. Each member is consequently fixed as a whole entity. By the pin claim, $N$ pins every member. Their rowwise union is left equivariant, is pinned by $N$, and is their least upper bound. This proves necessary Countable Boolean Completeness for all admitted index types and relation types.

These two proofs are due to OpenAI Codex (GPT-6.2 Astra) at Daniel Kodsi's direction, 27 November 2026, with independent checks by two other Codex agents. The model construction and the earlier local Boolean refutation retain their original attributions.

The truth-collapse argument above applies at the single object for every proposition parameter there. The box of the closed truth-collapse schema therefore holds too. Combined with necessary Tame Rigidity and the original failure of Transversal, this separates the conjunction of the two necessary schemata from Transversal.

## Failure of Weakly Rigid Weak Rigidity

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.
The separate check by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi,
supplied the shorter lifting step using a finite pin.

Take the individuals to be the moving base. The proof uses no signature
constants, so it applies both to the independent pair and to the top
interpretation. At type $\rho=eettt$ we show that
$W=\lambda X^\rho\, .\,\operatorname{WeaklyRigid}(X)$ fails weak
inextensibility at the identity.

Write $M$ for the monoid. The proposition $[x=c]=\{h\in M:hx=hc\}$
is symmetric and pinned by $\{x,c\}$, and $h[x=c]=[hx=hc]$. It is
nonbottom exactly when $x\mathrel E c$. We use the finite extension
fact above throughout. Every finite prescription reflecting $E$ extends
to an arrow.

**A weakly rigid relation.** For marks $c_0,c_1$ in different classes
define $A(c_0,c_1)$ on tuples $(x,y,p,q)$ as follows. If
$x\mathrel E c_i$, the label $p$ is either $\bot$ (bit $r=0$) or
$[x=c_i]$ (bit $r=1$). Outside both classes $p$ must be $\bot$ and
has no bit. Use the same rule for $y,q$ with index $j$ and bit $s$.
Whenever both bits exist impose
$$
                        r+s=ij\pmod 2.
$$
For every $k\in M$ we have the direct-image identity
$$
                     kA(c_0,c_1)=A(kc_0,kc_1).
$$
Indeed reflection prevents a coordinate from entering a marked class
from outside it. Leaving one sends its equality label to bottom.
Surviving bits are preserved. Conversely take any preimages of the
two target individuals. Retain every surviving bit. If the source
equation applies but a bit is lost, choose the lost bits to solve
the equation. This always works, even when the two individuals
coincide, since their labels are separate arguments.

Fix marks $a_0,a_1$ in different classes. Put $R_h=A(ha_0,ha_1)$.
This is symmetric and pinned by the marks. The identity just proved
gives $R_h=hR_1$. Hence $R$ is weakly persistent and any tester
necessarily covering its actual members includes it at every arrow.
Thus $R$ is weakly rigid.

**A tester for $W$.** Write $U=W_1$. The closed pure term $W$ has
$W_h=U$ at every arrow since the model has one object. For distinct
$u_0,u_1$ in one class put $S=\{u_0,u_1\}$ and
$$
             Z_h=\{tF:F\in U,\ t\in M,\ t|_S=h|_S\}.
$$
This profile is pinned by $S$ and symmetric by left composition with
automorphisms. It necessarily covers each actual member of $W$ by
taking $t=h$. Extend $u_i\mapsto a_i$ to an arrow $f$. We show
$R\notin Z_f$, although $R\in W_f$.

Suppose $R=tF$ with $F\in U$ and $tu_i=a_i$. Enlarge a finite pin
$N$ of $F$ to include $S$. Take distinct $x,y\in[a_0]$ outside $tN$.
Then $(x,y,\bot,\bot)\in R_1=F_t$. Apply the earlier tester
$B_N(F_1)$ to $F$. Weak inextensibility supplies an arrow $\ell$
agreeing with $t$ on $N$ and a tuple $(v,w,P,Q)\in F_1$ mapping
under $\ell$ to $(x,y,\bot,\bot)$. Thus $v,w$ are distinct, outside
$N$ and in the class of $u_0,u_1$ by reflection.

**The four equations.** Take $L$ to be $N\cup\{v,w\}$ together with
finite pins of $P,Q$. Choose four distinct fresh points $x_i,y_i$
in $[a_i]$ for $i=0,1$, all outside $\ell L$. For each $i,j$ extend
the prescription agreeing with $\ell$ on $L\setminus\{v,w\}$ and
sending $v,w$ to $x_i,y_j$ to an arrow $h_{ij}$. It reflects $E$
because all prescribed values in the marked classes have sources
in the class of $u_0,u_1$. Pinning gives $F_{h_{ij}}=F_t=R_1$.
Weak persistence of $F$ therefore puts
$(x_i,y_j,h_{ij}P,h_{ij}Q)$ in $A(a_0,a_1)$. Write its bits as
$r_{ij},s_{ij}$.

Fix $i$. For each $j$ choose a continuation $k_j$ fixing
$\ell(L\setminus\{v,w\})$, sending $x_i$ to $a_i$ and $y_j$ to a
common point $d$ in a fresh class. These prescriptions reflect $E$,
even for $i=j$, since an arrow may split a class. The composites
$k_0h_{i0}$ and $k_1h_{i1}$ agree on $L$, so their transports of
$P$ agree. This reads out the bit, giving $\top$ for $1$ and $\bot$
for $0$. Hence $r_{i0}=r_{i1}$. Fixing $j$ and sending $y_j$ to
$a_j$ and $x_i$ to $d$ gives $s_{0j}=s_{1j}$. Thus the equations
would read $r_i+s_j=ij$ for all four pairs. Adding them modulo two
gives $0=1$.

This proves $W\not\le Z$, refuting Weakly Rigid Weak Rigidity.
The argument uses moving individuals and leaves the singleton
variants untreated.
