# Realizability: two stack bottoms with word parameters

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.

The [version with conditional instructions](two-stack-paths.html) uses the
machine and the universal test below. It gives all the following conclusions
and necessary Weakly Rigid Weak Rigidity together, with the same two
alternative interpretations of the signature. This proof treats the simpler unrestricted words.

**Theorem.** In one model of C, [[necessary-barcan-r|□BF]],
[[necessary-relational-choice-r|□Relational Choice]] and
[[necessary-modalized-relational-choice-r|□Modalized Relational Choice]]
hold at all applicable types. At **each** type the negations of
[[transversal-choice-r|Transversal Choice]] and [[transversal-r|Transversal]]
both hold necessarily. The same model satisfies [[necessary-atomlessness]] and [[necessary-truths-are-nd-necessary]].

We use the auxiliary model of [Realizability: two stack bottoms](realizability-two-stack-bottoms.html),
by Branden Fitelson with Claude Opus 5.6 (Anthropic) and GPT-6.3 Astra (OpenAI),
23 December 2026. Section numbers below refer to that write-up. We use a code for the program witnessing a truth. Its standard decoder
continues to work whenever the code is still possible. This gives ND-necessity.
The other change is to the interpretation of the types.

An object can respond to a finite word of instructions. Each property ignores instructions at or
above some ordinal. Given a property, we can therefore append a fresh instruction without changing
it. This will make a single object simulate a potential counterexample. We need only one candidate
per standard program and there are countably many such programs. We can put the fresh instruction
above the bounds of all of them.

## Encoding the program

Work in ZFC. Keep §1 except for the tokens and testers, which we remove. Add standard constants $L,D,H$ and inert standard constants $s_{nj}$ for natural $n$ and bits $j$. Programs and stacks are finite syntax trees, including the stacks stored in continuation constants. There are countably many standard programs and $\aleph_1$ programs in all.

Replace all bottom symbols in the tree of a program $t$ by one symbol. Fix an injective coding of these erased trees by binary sequences starting with 0. Write $c(t)$ for the code. Set
$$
 A_l(t)=\{s_{n,c(t)(n)\mathbin{\mathrm{xor}}l}:n\in\omega\}.
$$
If two such sets are disjoint, their subscripts are opposite and their trees after erasure are identical. Use syntax with bound variables coded canonically. The coding exists since
there are just $\aleph_1$ trees and $2^{\aleph_0}\ge\aleph_1$. Put $u_s=\lambda x.xs$ and $w_s=\lambda z.z u_s$.

As before, processes containing both bottoms succeed. For a process with only bottom $b_b$ use the least success relation with the remaining clauses of §1 and the following three. Premises may involve either bottom or both. Brackets push programs on a stack.

* $L\star[t,s]\pi$ succeeds if $s\in A_b(t)$.
* $D\star[d,v]\pi$ succeeds if for some bit $l$ and some program $t$ with **no occurrence** of $b_{1-l}$, all the following succeed
  $$
  d\star b_{1-l},\qquad
  v\star[w_s]b_b\quad(s\in A_l(t)),\qquad
  t\star\pi.
  $$
* $H\star[d_0,d_1,g,t,f]\pi$ succeeds if for some $l$ both $d_l\star b_b$ and $g\star b_{1-l}$ succeed and, **if** $l=b$, so does
  $$
    f\star[\lambda x.k_\pi(L\,t\,x),\ \lambda z.zD]\pi .
  $$

These clauses are positive in success. Two processes obtained from the same erased tree by filling every bottom uniformly with 0 and uniformly with 1 cannot both succeed. Induct on the generation of the first success, against any success of its mirror. For steps, majority, limits and the two old bottom constants use §1. For L the same tag would have to be in two disjoint sets. For D a common tag gives two mirrored successful premises involving $v$. Without a common tag the two choices of $l$ are opposite and the erased trees of the two witnesses $t$ agree. If each $l=b$, the last premises are pure mirrors by the restriction on $t$. If both $l\ne b$, the first premises are pure mirrors. For H equal choices of $l$ give mirrored $d_l$ premises. Opposite choices either give mirrored $g$ premises, or require both final premises, which are mirrors even inside the saved continuations. Each case contradicts induction. In particular no standard program realizes absurdity.

Sections 2–6, 8 and 10 use the retained instructions, backward success, consistency and these two size bounds. In particular §6 still quantifies over **all** standard programs, including the new ones. The auxiliary model still has four Boolean elements, the listing and least-representative lemmas and no definable selector for the bounded-set codes, even with parameters.

Use $M$ for an auxiliary model of the resulting validity theory and
$D(S)$ for its interpretation of a ground sort $S$. Include the sorts
$I=\omega_1$ and $K=(I\times\omega\times\mathcal C)^{<\omega}$ of indices
and words with the ground functions on them. The listing in §5 enumerates
programs, regardless of the cardinality of a sort. Ground equations hold in
every $M$. Use $\mathbf T$ for truth on $D(\mathcal P(\Pi))$.

## A witness for ND-necessity

Use the notation $\Box_0$ of §6, $\Diamond_0 A=\neg\Box_0\neg A$, and $\operatorname{Side}(l)=\mathbf T(C_l)$ where $C_l$ consists of stacks with only bottom $b_l$. Write
$$
 G(o)=(o\ne0\land o\ne1\land\operatorname{Side}(\bar o)),\qquad
 B(o,q,p)=\Box_0(\operatorname{Side}(\bar o)\to(\Diamond_0\mathbf T(q)\to\mathbf T(p))).
$$
The following is valid with free $o,p$
$$
 G(o)\land\mathbf T(p)\quad\Longrightarrow\quad
 \exists q\;(\mathbf T(q)\land B(o,q,p)).
$$

Use the curried form with the three hypotheses of G separately, then $\mathbf T(p)$, then $\forall q(\mathbf T(q)\to B(o,q,p)\to\bot)$, concluding absurdity. H realizes this form. At a ground assignment $o=l$, let $d_0,d_1,g,t,f$ realize these hypotheses, respectively. The argument $d_l$ realizes absurdity and $g$ succeeds on $b_{1-l}$. For a pure process with bottom $b_b$ the only remaining case is $b=l$. Take the ground test set
$$
 q=\{[s]\rho:s\in A_l(t),\ \rho\in\Pi\}.
$$
The program $\lambda x.k_\pi(L\,t\,x)$ realizes $\mathbf T(q)$ by restoring $\pi$ and applying L. For each of its tags, $u_s$ is a standard realizer of $\neg\mathbf T(q)$, hence $w_s$ realizes $\Box_0\neg\mathbf T(q)$ by §6. Now D realizes the implication inside B. Indeed, if $d,v$ realize its two hypotheses and $\tau\in p$, then $d$ succeeds on $b_{1-l}$, $v$ succeeds on every $[w_s]\rho$, and $t$ succeeds on $\tau$. Use the original $l,t$ as witnesses in D, which is legitimate since $t$ came from the pure H process at $b_l$. The bottom of $\tau$ may be either one. Thus $\lambda z.zD$ realizes B at these parameters by the definition of the auxiliary box. The final premise of H follows from $f$.

### Keeping the orientation fixed

In each $M$ use the parameter $o$ satisfying $G$, available by §3.
Write $[G]A$ for $\Box_0(G(o)\to A)$ and $\langle G\rangle A$ for
$\neg[G]\neg A$. At these assignments $[G]$ obeys S4. If $P$ is
persistent under $[G]$ and $P\to Q$ holds in every such assignment,
so does $P\to[G]Q$. Indeed necessitate the valid
$G(o)\to(P\to Q)$ using §6, then distribute. This works with free
parameters throughout. Ground test functions for formulas may take $o$
as an additional argument. In particular we have
$$
 \mathbf T(p)\ \to\ \exists q\,
 (\mathbf T(q)\land [G](\langle G\rangle\mathbf T(q)\to\mathbf T(p))).
$$
For the implication inside the box, $G(o)$ gives the required side
and relative possibility implies ordinary possibility.

Equations persist by §7. Disequalities also persist under this guard.
If $x\ne y$, the characteristic value $[x=y]$ equals $0$, $o$ or
$\bar o$ by §3. That equation persists, and $G$ keeps its right side
distinct from $1$.

## Testing a universal formula

By §6,
$$
\Box_0 A \quad\longleftrightarrow\quad
\exists n\in D(\omega)\;(N(n)\land[\theta_n\Vdash A]=1).
$$
Here $\theta_n$ enumerates the standard programs in the ground, the brackets denote the Boolean
characteristic function of realizability, and $N$ is the fixed predicate of §6. The indices
satisfying $N$ in $M$ need not be standard.

Given an auxiliary formula $B(u,v)$, include $o$ in $u$ and choose in the ground $f(u,n)$ witnessing failure of
$\theta_n\Vdash (G(o)\to B(u,v))$ if possible, with a default otherwise. We have
$$
 [G]\forall m\,B(u,f(u,m))\quad\Longrightarrow\quad
 [G]\forall v\,B(u,v). \tag{1}
$$
Indeed the ground characteristic functions satisfy
$$
 [\theta_n\Vdash(G(o)\to\forall m\,B(u,f(u,m)))]
 \le [\theta_n\Vdash(G(o)\to\forall v\,B(u,v))]
$$
by the union clause for universal tests. A failed test after the guard
has the form $[d]\rho$ with $d$ realizing the guard and $\rho$ testing
one instance. At $m=n$ the chosen counterexample supplies such a test
whenever one exists. The inequality transfers as an
equation in the Boolean sort, and the same $N(n)$ witness works. Tuples are allowed. The whole list
on the left must be **inside one box**.

We also use three facts from the construction. Every definable inhabited row admits a definable
selection uniformly in its parameters (§§4–5). For a partial equivalence of the form $\Box_0 A$,
each class has a definable least raw representative (§8). This includes comparisons of the form $[G]A$. On the individual codes $D(\mathcal C)$
equality of the bounded sets $X_z$ of §10 is a definable equivalence with no definable transversal,
even with parameters.

## Objects that respond to words

Write $(j,m)$ for the letter $(j,m,z_*)$ with a fixed default code $z_*$.
Except in the injection of codes below, the parsers can ignore the third
coordinate. Thus a test for a letter $(j,m)$ looks only at the first two
coordinates.

Write $kl$ for concatenation, $\epsilon$ for the empty word, and $k|a$ for the word keeping exactly
the letters whose ordinal is strictly below $a$, in order. We use these ground functions also in
$M$. In particular $(kl)|a=(k|a)(l|a)$.

At a relational type $\sigma=\sigma_1\ldots\sigma_r t$ take raw codes $F$ in the ground function
space with arguments a word and a tuple of raw codes of the indicated lower types, and values in
$\mathcal P(\Pi)$. Use the interpretation of this space in $M$. This includes $r=0$ at type $t$. At
$e$ use the same format with one auxiliary argument $z$ of sort $\mathcal C$, compared by actual
equality. Write $F[k;u]$ for $\mathbf T(F(k,u))$. Put
$$
 (T_kF)(l,u)=F(kl,u).
$$
Thus $T_lT_k=T_{kl}$.

Inductively, with $u\sim v$ denoting componentwise relatedness of valid arguments, put
$$
 E(F,H)=[G]\forall k,u,v\;
 (u\sim v\to(F[k;u]\leftrightarrow H[k;v])).
$$
At $e$ use the same $z$ on both sides. Say $F$ is **valid with bound $a$**, written $V_a(F)$, if $E(F,F)$ and
$$
 [G]\forall k,u\;(u\sim u\to(F[k;u]\leftrightarrow F[k|a;u])).
$$
Take the domain to consist of codes valid with some bound in $D(I)$, modulo $E$. Write $F\sim H$ for
valid codes related by $E$.

Each domain is nonempty by constant profiles. The relation $E$ is symmetric and transitive by
induction and the box rule of §7. For transitivity apply the two comparisons at $u\sim v$ and $v\sim v$.
A code $E$-related to a valid one inherits its bound by applying the comparison at both words.
Relatedness and validity persist under $[G]$, since a witness to the bound persists. Shifting
preserves comparisons and bounds by the concatenation equation. For $V_a(F)$,
$$
 T_k F\sim T_{k|a} F
$$
since $kl$ and $(k|a)l$ have identical restrictions below $a$. Bounds can always be enlarged by
ground maximum. All the word laws here are ground equations, including truncation at a maximum
followed by truncation at one constituent.

## Interpretation of C

Truth is read at $\epsilon$. Application has the code
$$
 (F x)(k,u)=F(k,T_k x,u).
$$
It preserves relatedness, has the maximum of the two bounds, and commutes with shifts. These claims
follow from the preceding closure facts. In particular at a common bound $a$ we may replace
$T_k x$ by $T_{k|a}x$ and then restrict the word of $F$. The logical
constants at each word give the tests of their usual local clauses on the supplied arguments,
including $\sim$ for identity. At each word the universal quantifier on a property $P$ gives the
tests of $\forall x\,(x\sim x\to P[\epsilon;x])$.

A term with parameters $p$ observed at $k$ is thus read with parameters $T_k p$. For abstraction,
the code at $(k,x,u)$ reads the body at the empty word with shifted parameters, argument $x$, and
remaining tuple $u$. It respects related inputs by induction, and any common bound of the free
parameters works by $T_k p\sim T_{k|a}p$. Auxiliary validity under related assignments can be boxed
because relatedness persists. Concatenation gives commutation with shifts for abstraction too.
Consequently applying an abstraction to an argument shifts both its parameters and its argument by
$k$, exactly as evaluation of the substituted body does. This gives substitution and $\beta$. For
$\eta$ use $(T_k F)(\epsilon,x,u)=F(k,x,u)$. Give each individual constant the same fixed
word-independent individual and each relational constant of the signature the top of its type.
Together with the empty-word truth clauses this gives a BBK-model as in §7.

If two formulas agree under every assignment in this class of models, their auxiliary truth clauses
agree validly on valid inputs. Apply this also to shifted parameters and related tuples, then the
auxiliary box rule. This gives $E$ of the abstractions, so in particular Logical Equivalence holds
for H-equivalent formulas as in §7. This is a model of C. Its box on a proposition
$p$, namely identity with truth, reads
$$
 [G]\forall k\;p[k].
$$

**Boxing a closed instance.** More generally, for a formula $A(p)$ with parameters
$p$, let $A^*(p)$ be its auxiliary truth clause at the empty word. By commutation
with shifts, the clause for $\Box A(p)$ is
$$
 [G]\forall k\, A^*(T_k p).
$$
If $A$ is closed and true in the model obtained from every $M$, then its truth
clause holds validly. It is unchanged by every shift. Generalizing over $k$ and
applying the guarded box rule proves $\Box A$ in all the models. The same
argument works for a code given by a fixed ground function of $o$ if every shift fixes
it and the instance holds for that code in every $M$.

## ND-necessity for truths

Let $p$ be true with bound $a$. Apply the auxiliary result to $p(\epsilon)$
and take the resulting $q$. Use the proposition $Q$ whose value at $k$ is
the test set for
$$
 k|a=\epsilon\ \land\ \mathbf T(q).
$$
It has bound $a$ and is true now. Work under $[G]$ at any word $k$.
If $Q$ is possible there, $k|a=\epsilon$. Indeed a disequality persists,
and the ground characteristic value of $(kl)|a=\epsilon$ is bounded by
that of $k|a=\epsilon$, for every $l$. A nonempty prefix would therefore
exclude the witness at all continuations. Also $\langle G\rangle\mathbf T(q)$,
since $[G]\neg\mathbf T(q)$ would exclude $Q$ on every continuation.
The boxed implication for $q$ now gives $\mathbf T(p(\epsilon))$, and
the persistent bound gives $p[k]$. This proves $\Box(\Diamond Q\to p)$.
The closed ND principle holds in every guarded model, hence necessarily.

## One membership selector for every row

Every auxiliary definable relation invariant on valid inputs has a name with that current extension.
For a defining formula $J(z,u)$ use at every word the tests of
$$
 \exists u'\,(u\sim u'\land J(z,u')).
$$
This saturation gives a valid constant profile, even if invariance was asserted only at the
current point.

Fix an output type $\tau$. We construct a single $K_\tau$ of type $(\tau t)\tau t$
whose graph selects a member of each inhabited property of $\tau$-objects. Write
$\operatorname{Mem}(K_\tau)$ for
$$
 \operatorname{Functional}(K_\tau)\ \land\
 \bigl(\forall P\,y\,.\,\bigl((K_\tau P)y\land(\exists z\,.\,Pz)\bigr)\to Py\bigr).
$$
Here functionality requires exactly one output even on the empty properties.

For a valid predicate $P$, take the least raw representative $c$ of its $E$-class
as in §8, Lemma 4. That proof applies to the boxed partial equivalence $E$ itself.
All members of the class inherit validity. Apply §§4–5 to
$$
 J(c,y):=(y\sim y\land c[\epsilon;y]).
$$
Use the output at the lexicographically least successful listing index in $D(W)$
if there is one, and otherwise a fixed ground code that is valid in every $M$.
The same representative is used for related predicates. Closing the chosen
output under relatedness therefore defines an invariant graph. On an inhabited
property it selects a member, since $P$ and $c$ agree on all valid arguments.

This definition needs no parameters of $M$. In particular the listing function,
the order used for canonical representatives and the default are fixed in the
ground. The naming construction gives a single ground function of $o$ giving a code $K_\tau$ independent
of the word. Thus $T_k K_\tau=K_\tau$ literally. Since
$\operatorname{Mem}(K_\tau)$ holds for that code in every $M$, we have
$\Box\operatorname{Mem}(K_\tau)$ by the preceding boxing argument.

For an arbitrary relation $R$ of type $\sigma\tau t$ put
$$
 S=\lambda x\,y\,.\,(K_\tau(Rx))y\land(Rx)y.
$$
The definition gives $S\le R$. The membership law and seriality of $R$ imply
functionality of $S$ by the ordinary truth clauses. The same implication holds
at every word for the shifted parameters, since formation of $S$ commutes with
shifts. Apply the box rule with validity of $R$ as the persistent hypothesis.
By distribution, $\Box\operatorname{Serial}(R)$ gives
$\Box\operatorname{Functional}(S)$. This proves Modalized Relational Choice.
With actual seriality the same $S$ gives Relational Choice, including for
requests defined using other selectors. Both closed instances hold in every
model and hence necessarily.

## Failure of both transversal principles

For each type $\sigma$ we have a definable injection of $D(\mathcal C)$ into
the domain of type $\sigma$.

- At $e$ take the profile giving the tests of $z'=z$ at auxiliary argument $z'$,
  independently of the word. Evaluation at $\epsilon$ proves injectivity.
- At every relational type use the profile, ignoring the arguments, that
  tests equality of $z$ with the third component of the first letter of
  ordinal zero. Use a fixed default $z_*$ if there is no such letter.
  This has bound $1$. Instantiate the comparison at the one-letter word
  $(0,0,z)$ and a tuple of fixed valid arguments to see that related
  profiles have equal codes. This uses the ground reading equation,
  so applies also to internal codes in $M$.

On the image identify codes when their bounded sets $X_z$ of §10 are equal.
Give every object outside the image a singleton class. This defines an
invariant equivalence on valid codes and hence has a name. Its definition is
uniform, so the name can again be taken constant in the word. Any transversal
would pull back along the injection to a definable set selecting exactly one
code for each coded bounded set, contrary to §10, Lemma 6.

For the same $\sigma$, Transversal would select one property in each coextension
class of properties of $\sigma$-objects. Apply this to the cells of the
equivalence just constructed. Relational Choice at $(\sigma t,\sigma)$ can
choose one member from each selected nonempty property. Coextensive cells give
the very same selected property and hence the same member. This would give
a transversal, by [[transversal-and-relational-choice-imply-transversal-choice|Christopher Sun's argument]].
Thus both principles fail at every type in every model. Applying the boxing
argument to the negation of each closed instance proves both necessary failures.

## One object for the entire list

Fix a valid property $X$ of objects of any type $\sigma$, with bound $a$. The premise of Barcan
gives, for every valid $F$ separately,
$$
 [G]\forall l\;X[l;T_lF]. \tag{2}
$$
We want
$$
 [G]\forall k,x,b\; (V_b(x)\to X[k;x]). \tag{3}
$$
Indeed, at word $k$ the universal quantifier tests $T_k X$ on every valid argument. This is where
the argument of $X$ in (3) differs from that in (2). Use (1) on the matrix of (3), with parameters
$o,X,a$. Write the ground counterexample list as $(k_m,x_m,b_m)$. In the ground choose
$j=j(o,X,a)<\omega_1$ strictly above $a$ and all $b_m$, possible by regularity. In particular the
equations $(k|a)|j=k|a$ and $(v|j)|b_m=v|b_m$ hold in every auxiliary model. The choice of $j$ is a
ground function, before passage to $M$. No internal countability assumption is needed.

Define a code $F$ as follows. In a word $w$ locate the first letter $(j,m)$ with ordinal $j$. Read
its number $m$ and the suffix $v$ after it. Use $0,\epsilon$ as the two defaults if there is no such
letter. These are two total ground functions. Define $F[w;u]$ by taking tests for
$$
 \exists u'\;(u\sim u'\land x_m[v|j;u']).
$$
At type $e$ this is simply $x_m[v|j;z]$ at the given auxiliary argument $z$.
Saturation ensures respect for arguments even for an invalid candidate $x_m$. The code has bound $j+1$, since filtering out letters above $j$ leaves
both the chosen number and the filtered suffix unchanged.

Now let
$$
 l_m=(k_m|a)\,\langle(j,m)\rangle .
$$
It agrees with $k_m$ below $a$. The two parsing functions on $l_m v$ return $m$ and $v$ for every
$v$. These are unconditional ground equations, so they hold also for internal indices and words.
Whenever $V_{b_m}(x_m)$ holds we have
$$
 T_{l_m}F\sim x_m.
$$
Indeed at every later word $v$ the code reads $x_m$ at $v|j$, which agrees with $x_m$ at $v$ by its
bound. Saturation preserves these values on valid tuples. The argument holds under $[G]$ by
persistence of the bound. Reading the **suffix** allows the earlier word to affect $X$ without
imposing that same past on the counterexample.

Since $l_m|a=k_m|a$, we can now change $l_m$ to $k_m$ in the test of $X$.
Consequently, in every auxiliary model, given $V_a(X)$,
$$
 (\forall l\;X[l;T_lF])\ \to\
 \forall m\;(V_{b_m}(x_m)\to X[k_m;x_m]).
$$
The implication is uniform in $X,a$, and $V_a(X)$ persists. Box this implication before applying (2)
to the single code $F$. This yields the entire right side under one auxiliary box. Equation (1) now
gives (3), proving Barcan at every type. Each closed instance holds for every
$M$. The boxing argument therefore gives □BF at every type in the same model.

## Splitting a proposition

Let $p$ have bound $a$. Give $q_a$ the empty set of tests if its word contains
the letter $(a,0)$ and all of $\Pi$ otherwise. This ground function of $a$
has bound $a+1$. For any word $k$ put
$$
 l_0=k|a,\qquad l_1=(k|a)\langle(a,0)\rangle.
$$
The ground equations give $l_0|a=l_1|a=k|a$, $q_a(l_0)=\Pi$ and
$q_a(l_1)=\varnothing$. Thus under $[G]$ we have, for every $k$,
$$
 \neg q_a[l_0],\qquad q_a[l_1],\qquad
 (p[l_0]\leftrightarrow p[k]),\qquad (p[l_1]\leftrightarrow p[k]).
$$
Here the last two equivalences use the bound, and the first two use the tests
of falsehood and truth. If $p\land q_a=\bot$, instantiate the resulting
boxed universal at $l_1$ to obtain $[G]\forall k\,\neg p[k]$, so $p=\bot$.
The same argument at $l_0$ applies if $p\land\neg q_a=\bot$. Thus both parts
of a nonzero proposition are nonzero.

The same splitting works at every relational type. For a nonzero relation,
its existential closure is nonzero. Split that proposition as above and
conjoin the relation pointwise with each sign of $q_a$. The two existential
closures are exactly the two nonzero parts. These arguments hold for every
$M$, so each closed splitting assertion holds necessarily.

## Infinity

The injections used above also give the necessary Axiom of Infinity by the
argument of §12, due to Claude Opus 5.6 (Anthropic), prompted by Branden Fitelson.
Take a ground injection $s:\mathcal C\to\mathcal C$ missing a code $z_0$.
The equations $[s(z)=s(z')]=[z=z']$ and $[s(z)=z_0]=0$ transfer to $M$.
On each type apply $s$ on the embedded copy of $D(\mathcal C)$ and fix its
complement. This definable invariant graph has a name. Thus each whole domain
is Dedekind infinite. By the induction in the first step of §12 no finite
cardinality holds of it. This works for every $M$ and hence necessarily.

## The signature and the modal laws

Choose a guarded auxiliary model for which B holds for the signature
with the fixed interpretations above. Here is the finite satisfiability
argument. For finitely many closed sentences choose, among all guarded
models, one maximizing how many of them have a decided sign ($\Box A$
or $\Box\neg A$). If B fails for a listed $A$, we have $A\land
\Diamond\Box\neg A$. All the decisions already made persist, so it is
possible to have their conjunction together with $\Box\neg A$.
This conjunction holds in some guarded model. Otherwise its negation
holds in every such model, hence necessarily in all of them by the
closed-instance argument. The extra decision contradicts maximality.
Now apply first-order compactness to the auxiliary theory with $G(o)$ and
the translations of the B instances. This also secures B for pure
sentences before any subsequent change of the nonlogical constants.

Read only the letters $(0,0)$ and $(0,1)$ as bits. Take the value false if
neither occurs. The following profiles are ground functions giving the tests
of true or false and have bound $1$.

* The first bit can be settled either way by a one-letter prefix. Its value
  then stays fixed under all continuations by the ground equations. Thus
  [[modal-dot-two|.2]] fails.
* After any word, appending one letter sets the last bit to either prescribed
  value. Both values remain possible at every word. This refutes
  [[mckinsey|McKinsey]].

Indeed a ground word substitution at which an assertion holds validly gives
its possibility. Otherwise the opposite would hold under the auxiliary box
at all words, in particular at that substitution. For the second test these
substitutions work uniformly for every starting word in every $M$. Thus
both possibilities hold necessarily. The two closed failures themselves
hold in every model and therefore necessarily.

## An alternative interpretation witnessing possibilities

One can instead require [[possibly-witnessed-possibility-r|Possibly Witnessed Possibility]],
preserving the entire **pure** theory of any chosen word model. The changed
signature retains B for pure sentences. B for the full signature is
[[signature-b-and-witnessed-possibility-incompatible|incompatible with this change]].

For each instance write $P_j(\bar x)$ for its pure formula and $\bar c_j$
for its tuple of distinct matching constants. Treat the constants as
parameters. It suffices to arrange
$$
 \Box\neg P_j(\bar c_j)\ \longrightarrow\
 \Box\forall\bar x\,\neg P_j(\bar x).
$$
Here is a simultaneous assignment for any countable list of instances.
In the auxiliary language apply (1) to each matrix
$$
 B_j(\bar x,\bar b)=
 \left(\bigwedge_i V_{b_i}(x_i)\right)\to\neg P_j^*(\bar x),
$$
where the star denotes the empty-word truth clause. Write its ground list
as $(\bar x_{jm},\bar b_{jm})_{m\in\omega}$. It can depend on $o$.
There are only two ground values of that parameter. Choose $\alpha<\omega_1$ above
all bounds in all these lists.

Give each constant a single profile. Its first letter of ordinal $\alpha$
specifies a pair $(j,m)$ by a fixed numerical coding. If the constant occurs
in $\bar c_j$, simulate the corresponding entry of $\bar x_{jm}$, using the
suffix restricted below $\alpha$ and the saturation from the Barcan argument.
Use a constant valid default otherwise, including when there is no marker.
Each symbol has its own ground lookup function in its own sort with parameter $o$. The profiles
have bound $\alpha+1$. A constant can occur in many requests, since the
marker selects the request first. Distinctness within each tuple makes the
coordinate unambiguous.

For each fixed $j$, parsing the one-letter word marked by $(j,m)$ works by
ground equations universal in $m$. It shifts the tuple to codes related to
$\bar x_{jm}$ whenever the displayed validity conditions hold. Thus the
antecedent supplies $[G]\forall m\,B_j(\bar x_{jm},\bar b_{jm})$. As in
the Barcan proof the uniform implication taking all words to all indices
holds inside the box. By (1) we obtain
$[G]\forall\bar x,\bar b\,B_j(\bar x,\bar b)$. Since the quantified
sentence is pure and closed its truth clause does not depend on the word.
This gives the required conclusion.

For an arbitrary signature take the auxiliary theory of the chosen $M$ with $o$ named and
add raw constants for the new parameters, their validity conditions, and the
auxiliary translations of all requested instances. Every finite part is
satisfied by the construction above. First-order compactness supplies an
auxiliary model with all the assignments at once. The interpretation of C
allows these parameters by the substitution argument above, treating the
constants as fresh variables also in proofs of logical equivalence. The
closed pure clauses keep their truth values. In particular this second
interpretation still gives necessary Barcan, necessary Modalized Relational
Choice and necessary failure of every instance of Transversal Choice.
