# Two stack bottoms with word parameters: conditional instructions

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 26 December 2026.

In the [word construction](two-stack-words.html), let an instruction test
its enabling condition at the instant it is used. This gives
[[necessary-weakly-rigid-weak-rigidity-r]] together with all the conclusions
there, including necessary Modalized Relational Choice and necessary failure
of both transversal principles at each type. The two interpretations of
the signature remain alternatives.

The point of testing a condition just once is that a new tuple may appear
afterwards. A relation that necessarily accepts each present member of
another relation might cease to do so. The instruction lets us use this
premise on a tuple **at activation**, then remember the necessary conclusion
about that tuple alone.

## Auxiliary facts

Use the machine, decoder and fixed orientation of the
[word proof](two-stack-words.html) through *Testing a universal formula*.
We work in ZFC. Section numbers refer to Fitelson's
[underlying construction](realizability-two-stack-bottoms.html). Write
$B=[G]$ for the guarded auxiliary box and $\Box$ for the box interpreted
below. All assertions are uniform over guarded auxiliary assignments.
$B$ is S4. Implications valid on such assignments can be put under $B$,
retaining hypotheses implying their own $B$-necessity. Raw equality and
disequality both persist. The ground equations transfer at both Boolean
coordinates.

Recall the test for a universal formula. For any auxiliary matrix $L(u,v)$,
including $o$ among the parameters $u$, choose in the ground one potential
counterexample $v_m=f(u,m)$ per standard program. Then
$$
 B\forall m\,L(u,v_m)\ \longrightarrow\ B\forall v\,L(u,v). \tag{1}
$$
The index sort here is the full $D(\omega)$. For each ground assignment
the list is countable. A ground function of the parameters can therefore
give an ordinal below $\omega_1$ strictly above all listed bounds and
all levels in the finitely many words at each entry. The resulting
inequalities transfer at both coordinates for every internal index.
Below, strict increase of levels always means strict increase at both.

## Paths and the box

Use the ground sort of finite words with letters
$e=(\alpha,m,z,p)\in\omega_1\times\omega\times\mathcal C\times\mathcal P(\Pi)$.
A letter is enabled when $\mathbf T(p)$, written $\operatorname{En}(e)$.
Take $p=\varnothing$ for a freely enabled letter.
A legal step $k$ is literally the empty word $\epsilon$ or the one-letter
word of an enabled letter. Write $we$ for appending one letter and $wv$
for concatenation. For an auxiliary formula $P(w)$ put
$$
 \mathcal B_w P(w)=\exists Q\,\bigl(
 BQ(\epsilon)\land B\forall w\,
 (Q(w)\to(P(w)\land BQ(w)\land
     \forall e\,(\operatorname{En}(e)\to Q(we))))\bigr).
$$
Here $Q$ ranges over the auxiliary interpretation of the ground functions
from words to test sets. In formula position $Q(w)$ means the truth of
that value. Any formula with parameters supplies such a table by §2.

This operator is reflexive, preserves conjunction by intersecting witnesses
and respects valid implication. It implies its own $B$-necessity since
the same witness works by 4. At any word satisfying the invariant $Q$
under its boxed rule, $v\mapsto Q(wv)$ witnesses $\mathcal B_vP(wv)$.
The start follows by $BQ(w)$ and the rule by substitution. This proves
transitivity and permits one enabled step with the entire continuation.
For parameters $u$ acted on by shifts $T_k$, suppose uniformly that
$$
 H(u)\ \longrightarrow\
 B\forall k\,(\operatorname{Legal}(k)\to H(T_ku)). \tag{2}
$$
Then $H(u)$ gives $\mathcal B_w H(T_wu)$ by taking $H(T_wu)$ itself as
invariant. The empty step gives persistence
under $B$. This rule works also with specified parameters held fixed or
with the allowed letters restricted by a specified test.

For parsing use $J$ from the [inductive numbers calculation](two-stack-frege-numbers.html), §1. Induction works with arbitrary auxiliary parameters.
Induction on $BJ(n)$ gives $J(n)\to BJ(n)$ from the boxed base and step.
Having length in $J$ is thus a path invariant. At lengths in $J$ use
positions in $J$ and the usual ground functions for entries, prefixes
and suffixes. Their equations and induction give the ordinary concatenation
laws there. If the two signs of an entry test persist under $B$, so do a
first match and absence of a match. Induct on length for absence, splitting
a successor segment into the preceding segment and its last position.
Apply this to the strict prefix of a first match. This handles a second
match too by taking the suffix. It does not require all future numbers
to be present now.

## Domains and C

Use raw profiles $F$ as in the word construction. At a relational type
take all ground tables on words and tuples of lower raw arguments with
values in test sets, interpreted in the auxiliary model. This includes
zero arguments at $t$. At $e$ use one auxiliary argument $z\in D(\mathcal C)$
compared by equality. Write $F[w;u]$ for the truth of the entry and put
$(T_wF)(v,u)=F(wv,u)$. Thus $T_vT_w=T_{wv}$. Inductively put
$$
 \begin{aligned}
 C_0(F,H)&=\forall u,v\,(u\sim v\to
          (F[\epsilon;u]\leftrightarrow H[\epsilon;v])),\\
 E(F,H)&=\mathcal B_w C_0(T_wF,T_wH),\\
 V_a(F)&=\mathcal B_w\big(C_0(T_wF,T_wF)\land
    \forall e\,(\operatorname{En}(e)\land\alpha_e>a
             \to E(T_wF,T_{we}F))\big).
 \end{aligned}
$$
Take profiles having some bound $a\in D(\omega_1)$, modulo $E$.
The comparison $\sim$ on arguments includes validity at the lower types.
Thus a bound tests **one** high letter at each stage but compares the
**whole** continuations.

Both $E$ and $V_a$ persist under $B$ and pass to shifts by enabled letters.
Symmetry and transitivity follow by local comparison and intersection
of invariants. From $E(F,H)$ and $V_a(F)$ obtain $V_a(H)$ by comparing
before and after each enabled high letter, using transitivity. Bounds can
be enlarged by ground maximum. Constant profiles supply valid defaults.

Read truth at $\epsilon$. Application is $(Fx)(w,u)=F(w,T_wx,u)$.
An abstraction at $(w,x,u)$ reads its body at $\epsilon$ on the parameters
shifted by $w$, argument $x$ and remaining entries $u$. Use the ground tests
of these formulas. Logical constants at each word test their usual local
clauses, with $\sim$ for identity and all self-related arguments for
quantification. First take fixed word-independent signature constants.

For application, related arguments stay related throughout the paths.
At a high step both function and argument agree with their own shifts, so a
common bound works. For abstraction use induction on the body at shifted
parameters and fresh related arguments. At a high step parameter comparison
gives the bound by the same congruence. These implications hold throughout
by (2) on related bounded parameters. Concatenation makes interpretation
commute with shifts, also for abstraction. Substitution and $\beta$ follow
since the argument and all parameters shift together. For $\eta$ use
$(T_wF)(\epsilon,x,u)=F(w,x,u)$. This gives the BBK interpretation.
For an H-equivalence apply agreement at every guarded assignment to shifted
parameters and related tuples. Their relatedness is invariant, so the two
abstracts are $E$-related, giving Logical Equivalence and C. Comparison with
top gives, for the empty-word reading $A^*$,
$$
 (\Box A)^*(u)=\mathcal B_w A^*(T_wu).
$$
For word-independent formulas the path box agrees with $B$, by the start
of the invariant in one direction and taking the $B$-necessity as invariant
in the other. Thus closed instances established uniformly hold necessarily.

## Choice and transversals

Since $E\leftrightarrow BE$, the comparison itself has the boxed form
needed by §8, even with the existential quantifier in $\mathcal B$.
The entire class of a valid predicate inherits its bound. Use its least
raw representative $c$ and apply §§4–5 to $y\sim y\land c[\epsilon;y]$,
defaulting on empty rows. Saturate the selected output under comparison.
As in §7 every invariant definable extension $L(u)$ has a name, by using
the tests of $\exists v\,(u\sim v\land L(v))$ independently of the word.
In particular the resulting membership selector $K$ has a word-independent
name with necessarily correct membership law. At each serial $R$ use
$S(x,y)=K(Rx,y)\land R(x,y)$. It is included necessarily, and seriality
gives functionality uniformly at every shift. This gives Relational Choice
and Modalized Relational Choice, both necessarily.

Embed $D(\mathcal C)$ at $e$ by constant singleton profiles. At a relational
type ignore the arguments and test equality with the third entry of the first
level-zero letter, with a fixed default when absent. A higher letter cannot
change the parse on any continuation, so the bound is zero. A freely enabled
level-zero letter with the given code proves injectivity. As in the word
proof, naming equality of the coded bounded sets on the image and using
singleton classes elsewhere refutes Transversal Choice by §10. Transversal
fails by [[transversal-and-relational-choice-imply-transversal-choice]].
Both failures hold necessarily at each type. Transporting a nonsurjective
injection of the codes to their image and fixing the complement gives
necessary Infinity by §12.

## Carrying weak inextensibility through one step

Say that $D$ **covers** $F$ when it necessarily accepts each current tuple
of $F$ separately. Put
$$
 A(F,D)=\forall x\,(Fx\to\Box Dx),\qquad
 W(F)=\forall D\,(A(F,D)\to F\le D),
$$
where $\le$ is necessary inclusion and $W$ is weak inextensibility.
If $F$ is weakly rigid, applying $W(F)$ to $\lambda x.\Box Fx$
gives full persistence by weak persistence and 4.

Suppose $V_a(F)$, persistence and $W(F)$. We will prove
$$
 B\forall k,D,b\,\big(
 \operatorname{Legal}(k)\land V_b(D)\land A(T_kF,D)
 \to T_kF\le D\big). \tag{3}
$$
Take the list $k_m,D_m,b_m$ from (1) for this matrix. Choose $j$ strictly
above $a$, all listed bounds and all listed step levels. Prescribe a letter
$e_m$ at level $j$ with index $m$, default code and condition given by the
tests of
$$
 V_{b_m}(D_m)\land A(T_{k_m}F,D_m). \tag{4}
$$
It tests current coverage. It need not test that $k_m$ is still legal.

Construct one relation $Y$. While waiting, skip letters above $j$.
Initially remember $k=\epsilon$. At the next unskipped letter switch
if it is $e_m$ with $k=k_m$, using its own index. If no switch occurs,
remember this single letter as $k$ if it was the first unskipped one,
and otherwise stop permanently. The waiting and stopped outputs are top.
On switching read $D_m$ on the whole remaining suffix without skips.

Use the tests of these formulas with arbitrary defaults outside inductive
lengths. Parsing compares raw letters, including the condition as a raw
entry. It never decides (4) retrospectively. The first two unskipped
letters and the resulting states persist by the parsing argument above.
For validity use the following invariant on words $w$ of inductive length.

* While waiting, $T_wF$ is persistent with bound $a$ and related to $T_kF$.
* After switching, with suffix $v$, $T_vD_m$ has bound $b_m$.
* After stopping there is no further requirement.

Skips preserve the first comparison by the bound, and recording a letter
preserves it by shifting the comparison with $F$. At the switch (4) gives
validity. Thereafter only validity of the shifted input is needed.
In each state the current row respects comparison. In the waiting and
stopped states a high letter leaves the same state and the same computation
on every suffix. To see whole comparison use equal states with the displayed
conditions on suffixes as invariant. In the reading state use the bound
of $T_vD_m$. Thus $V_j(Y)$.

For a current member $x$ of $F$, while waiting retain
$\Box(T_wF)(T_wx)$ by persistence. At an enabled switch, $T_{we_m}F$
is related to $T_{k_m}F$ since $j>a$. Thus $T_{we_m}x$ belongs to
$T_{k_m}F$ **in the assignment in which (4) holds**. Condition (4)
gives $\Box D_m(T_{we_m}x)$. Retain this boxed membership on the
subsequent shifts. These states prove $\Box Yx$.

Now $W(F)$ gives $F\le Y$. This inclusion persists under $B$. Whenever
a listed antecedent holds, take $k_m$ and immediately $e_m$ in the same
assignment. The first step, if nonempty, was below $j$. The second switches
$Y$ to $D_m$ and leaves the shifted $F$ unchanged up to comparison. Thus
$T_{k_m}F\le D_m$. From the persistent hypotheses and the **one** inclusion
we obtain the entire list of implications under **one** $B$. Formula (1)
gives (3). We have not assumed persistence of $W(F)$. Now (2) on validity,
persistence and $W$ gives [[tame-rigidity-r]] in every guarded assignment.

## A rigid relation waiting for a trigger

Fix a list of relations $X_m$ and tuples $t_m$ with proposed bounds below
$j$. At level $j$ prescribe a trigger $e_m$ for each $m$ testing validity
within those bounds, rigidity of $X_m$ and membership $X_m(t_m)$.
These facts persist under $B$ once true, the last by rigidity.
Classify letters by raw comparison with the prescribed trigger at their
own index. All other letters are ordinary.

Let $L(a)$ say that throughout the paths using only ordinary letters,
every enabled trigger $e_m$ has $X_m(T_{e_m}a)$. Use the restricted
path box shifting $a$ alone, with the trigger table fixed. Define a
relation $Z$ reading $L$ until the first trigger and $X_m$ on the suffix
after it. On an ordinary letter $Z$ returns to itself. On an enabled
trigger it switches to $X_m$. These are comparisons of whole profiles,
by the same waiting and reading invariants used for $Y$. In particular
$L$ respects relatedness by the invariant for its tuple. The waiting
state ignores letters above $j$ and the reading state has the bound
supplied at activation. Thus $V_j(Z)$. Membership persists while waiting
by $L$, at a trigger by its defining test in $L$, and subsequently by
rigidity of the active input.

Suppose $Y$ covers $Z$. We need two statements under $B$ on all the
indicated arguments.

1. At each ordinary legal step $k$, including $\epsilon$, $T_kY$ covers $Z$.
2. At each enabled trigger $e_m$, $T_{e_m}Y$ covers $X_m$.

For the first, use (1) on
$$
 k\text{ ordinary legal},\quad V_b(a),\quad L(a)
 \quad\Longrightarrow\quad\Box(T_kY)(a).
$$
Write the list $k_n,a_n,b_n$. Choose $l>j$ above the bound of $Y$,
the listed step levels and tuple bounds. Prescribe at $l$ an extra letter
for each $n$ testing $V_{b_n}(a_n)\land L(a_n)$. A single tuple $y$
waits until the first trigger or extra letter. On a trigger it switches to
$t_m$, on an extra letter to $a_n$, in each case reading the chosen tuple
on the remaining suffix. Use fixed valid defaults before switching.
The waiting state ignores higher letters and a switch supplies validity
of the chosen tuple. This proves validity just as for $Z$.

The tuple passes $L$. Until a trigger it is still waiting or has switched
to a shifted tuple satisfying $L$. At a trigger the waiting tuple supplies
$t_m$, and the switched tuple works by $L$. Hence $\Box Y(y)$.
On a listed antecedent take $k_n$ then extra letter $n$ immediately.
This is the first extra letter. The tester ignores it even after $k_n$,
and the tuple becomes $a_n$. Transitivity gives the **boxed** consequent.
Since $\Box Y(y)$ persists under $B$, the list holds under one $B$,
so (1) gives statement 1.

For the second use (1) on
$$
 e_m\text{ enabled},\quad V_b(a),\quad X_m(a)
 \quad\Longrightarrow\quad\Box(T_{e_m}Y)(a).
$$
Choose a fresh higher level for this list. Extra letter $n$ now tests the
antecedent for $m_n,a_n,b_n$. The tuple remembers the first extra letter
but waits until the first trigger before switching. Use $a_n$ if that
trigger is $e_{m_n}$ and $t_m$ otherwise. In the additional waiting state
the certified validity and membership persist under $B$. The reserved
tuple is held unshifted until the trigger. Thus this tuple too passes
$L$. On a listed antecedent take the extra letter immediately **before**
the requested trigger. Both can be taken in one assignment. The tester
ignores the first, and this comparison survives the second. After the
second the tuple is $a_n$. This gives statement 2 by the same argument.

In case 2 weak inextensibility of $X_m$ gives necessary inclusion.
In case 1 the argument applies again to the shifted tester. Formally use
coverage in the waiting state and necessary inclusion in the activated
state as invariant. This gives $Z\le Y$. Thus $Z$ is weakly inextensible
at every waiting state, and at every activated state by rigidity of the
active input. Together with persistence this proves rigidity of $Z$.

## Testing rigidity itself

Suppose $D$ covers the property of being rigid. Apply (1) to
$$
 k\text{ legal},\quad V_b(X),\quad V_c(t),\quad
 \operatorname{Rigid}(X),\quad X(t)
 \quad\Longrightarrow\quad\Box(T_kD)(X).
$$
Use the resulting list in the construction of $Z$, taking $j$ above
the bound of $D$, all step levels and all listed bounds. We have
$\Box D(Z)$. On any listed antecedent take the step followed by its trigger
in the same assignment. This is the first trigger and the shifted tester
ignores it. The boxed consequent follows. Thus (1) gives the result
under $B$ for all legal steps and all nonempty rigid relations.
Empty rigid relations are bottom by weak inextensibility, so are covered
as well. Now (2) propagates coverage throughout, proving weak
inextensibility of rigidity. Its persistence follows from 4.
This works uniformly, including the empty tuple, so we have necessary
Rigid Rigidity and hence [[rigid-rigidity-implies-necessary-barcan|necessary Barcan]].
By necessary Tame Rigidity the two predicates of rigidity and weak rigidity
are identical. Thus we have necessary Weakly Rigid Weak Rigidity too.

## Modal tests and the signature

The following adaptations of the [word proof](two-stack-words.html) work
in the same interpretation.

* **ND-necessity.** For $p$ true with bound $d$, use the decoder there to
  obtain $q$ with $\mathbf T(q)$ and $B(\neg B\neg\mathbf T(q)\to p[\epsilon])$.
  Let $Q$ read $\mathbf T(q)$ until a letter fails to exceed $d$ at both
  coordinates, and false forever afterwards. This has bound $d$. The
  failure flag persists by raw comparison. While clear, the shifted $p$
  agrees with the original by its bound. Possibility of $Q$ implies that
  the flag is clear and $\neg B\neg\mathbf T(q)$, since the contrary box
  would survive every step. Hence $\Box(\Diamond Q\to p)$.
* **Atomlessness.** Choose a freely enabled letter at a level above the
  bound of a nonzero proposition. Take the ground parity of its occurrences
  and read it at one fixed atom. Higher letters preserve parity on every
  suffix and appending the chosen letter flips it, by ground equations.
  If either part were zero, the two evaluations now and one step later
  would force the original proposition false throughout. Split any nonzero
  relation by applying this to its existential closure.
* **First and last bits.** Use two different freely enabled letters of
  level zero. Read their first and last occurrences, defaulting to false.
  These states persist under $B$ by the parsing argument. Either first bit
  can be settled permanently. Either last bit can be set after every word.
  They refute .2 and McKinsey, respectively.

These conclusions hold uniformly and hence necessarily. For the fixed
interpretation use the finite maximization and compactness argument of the
word proof for Signature B. It uses only S4 and necessitation of uniform
closed validities.

For the other interpretation retain pure B. For a countable list of
requests $P_r$ with tuples of distinct matching constants, take (1) on
$\bigwedge_i V_{b_i}(x_i)\to\neg P_r^*(\bar x)$. Give each symbol its
own level above all candidate bounds for every request and both ground
values of $o$. Use a ground table per symbol indexed by request and program
index, with a valid default when absent. Its profile waits for the first
own instruction with that pair of indices and condition testing validity
of the designated candidate within its bound. On activation read that
candidate on the suffix. This has the symbol's level as bound by the
waiting and reading argument. The table and condition use a single fixed
type for each symbol, including at internal indices.

For a fixed request and any listed tuple passing the validity tests, take
the finitely many corresponding letters immediately at the same assignment.
Previously switched candidates ignore each subsequent letter by their
bounds. Thus a boxed denial at the constants gives denial at that tuple.
The boxed denial persists, so the entire list holds under one $B$.
By (1) we get unrestricted denial under $B$, hence under the path box
since the universal assertion is pure and closed. This proves
[[possibly-witnessed-possibility-r]]. For arbitrary signatures apply
first-order compactness to the chosen auxiliary theory with $o$ named,
adding raw parameters, validity and the requested instances. Each finite
part has just been realized. The pure conclusions are unchanged.
