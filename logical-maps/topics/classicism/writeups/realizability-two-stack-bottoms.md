# Realizability: two stack bottoms

Branden Fitelson, with Claude Opus 5.6 (Anthropic) and GPT-6.3 Astra (OpenAI), 23 December 2026.

**Theorem.** There is a model of Classicism in which
[[necessary-modalized-relational-choice-r|□Modalized Relational Choice]], and so
[[necessary-relational-choice-r|□Relational Choice]], holds at every pair of types, while
[[transversal-choice-r|Transversal Choice]] and [[transversal-r|Transversal]] fail at every type.

So in C neither Relational Choice nor □Modalized Relational Choice implies Transversal Choice. This
refutes [[relational-choice-r-implies-transversal-choice-r]] and answers the question that Christopher
Sun's observation raised.

The theorem is verified in Isabelle/HOL for every signature $\Sigma$
([Applications/relational-choice](https://github.com/fitelson/hom-isabelle/tree/ae95a56/Applications/relational-choice)).
Section 14 says exactly what is verified. Sections 1–11 give the proof in ordinary mathematics. They
combine two notes of 23 December 2026,
[Relational Choice without Transversal Choice in C](https://github.com/fitelson/hom-isabelle/blob/ae95a56/Applications/relational-choice/reports/Relational_Choice_without_Transversal_Choice_in_C.pdf)
and
[Modalized Relational Choice without Transversal Choice in C](https://github.com/fitelson/hom-isabelle/blob/ae95a56/Applications/relational-choice/reports/Modalized_Relational_Choice_without_Transversal_Choice_in_C.pdf).
Section 12 shows that the Axiom of Infinity holds necessarily at every type. That section is not part of
the verification.

## Idea

Relational Choice makes one choice for each *entity* of the input type. Transversal Choice has to make
one choice for each class of an arbitrary equivalence relation, no matter which member of the class we
start from. So we look for a model in which every entity has a definable representative, although the
classes of some definable equivalence relation have none.

We adapt a realizability model of Krivine's. Programs realize sentences, and countably many of the
programs are called *standard*. We read $\Box A$ as saying that some standard program realizes $A$. The
entities of our model are classes of elements of an auxiliary first-order model. Two individuals are in
the same class if they are necessarily identical, two propositions if they are necessarily equivalent,
and two functions if, necessarily, they take arguments in the same class to values in the same class. So
if two elements are in the same class, one of the countably many standard programs is a witness of this.
One program can be a witness for many members of the class, but in a fixed well-order there is a first
one among them. This gives a list of members, one for each program that is a witness, and every member
of the class is at or above some member on the list. We can search the list in a definable way, so the
class has a definable least member. Choosing at the least member yields a functional subrelation. One
definition works for all relations and for all auxiliary models, and this is why the boxed and modalized
forms of Relational Choice hold as well.

An arbitrary equivalence relation comes with no such list. Ours relates two codes when they code the
same bounded subset of the auxiliary model's version of $\omega_2$. A transversal would give each of
these sets a strict upper bound that depends on the set alone. Iterating this bound, as in Zermelo's
proof of the well-ordering theorem, would produce a definable chain without a strict upper bound. But
every definable chain has one.

## 1. Programs and stacks

We work in ZFC and adapt Krivine's construction with two stack bottoms (*Realizability algebras III*,
§4). Put $W=\omega_1+1$.

A *program* is a closed untyped $\lambda$-term with the constants listed below. A *stack* is a finite
list of programs on one of two *bottoms*, $b_0$ and $b_1$. We write $[u,v]\pi$ for the stack with $u$ on
top, then $v$, then the stack $\pi$. For programs, $u\,v$ is $u$ applied to $v$, and $f(u,v)$ stands for
$(f\,u)\,v$, and likewise with more arguments. The constants are

$$
\mathsf{cc},\quad k_\pi\ (\pi\text{ a stack}),\quad h_0,\ h_1,\quad \mathsf{maj},\quad \mathsf{lim},\quad
c_\alpha\ (\alpha\in W),\quad t_\beta,\ e_\beta\ (\beta<\omega_1).
$$

We call $t_\beta$ a *token* and $e_\beta$ a *tester*. Programs and stacks are generated together as
finite expressions, and there are $\omega_1$ of each. A constant $k_\pi$ has the stack $\pi$ saved inside
it. When we say that a bottom *occurs* in a program or a stack, we also count its occurrences in saved
stacks.

A program is *standard* if its only constants are among
$\mathsf{cc},h_0,h_1,\mathsf{maj},\mathsf{lim},c_{\omega_1}$. No bottom occurs in a standard program.
There are countably many standard programs, and we enumerate them as $\theta_n$, for $n\in\omega$.

A *process* $u\star\pi$ consists of a program $u$ and a stack $\pi$. Its only possible steps are

$$
\begin{aligned}
(u\,v)\star\pi &\longrightarrow u\star[v]\pi, &\qquad (\lambda x.u)\star[v]\pi &\longrightarrow u[v/x]\star\pi,\\
\mathsf{cc}\star[u]\pi &\longrightarrow u\star[k_\pi]\pi, &\qquad k_\rho\star[v]\pi &\longrightarrow v\star\rho,\\
\mathsf{lim}\star[c_0,u,w]\pi &\longrightarrow w\star\pi.
\end{aligned}
$$

So $\mathsf{cc}$ saves the current stack, and $k_\pi$ restores the stack that it has saved.

**Success.** We now say which processes *succeed*. Every process in which both bottoms occur succeeds.
Among the processes in which only $b_l$ occurs, the successful ones form the least set that contains a
process whenever it contains the result of a step from it, and that satisfies these clauses:

- $h_l\star\pi$ succeeds.
- $e_\beta\star[t_\alpha]\pi$ succeeds when $\alpha\ne\beta$.
- $\mathsf{maj}\star[u,v,w]\pi$ succeeds if at least two of $u,v,w$ succeed on $\pi$.
- For $0<\mu\le\omega_1$, $\mathsf{lim}\star[c_\mu,u,w]\pi$ succeeds if $u$ succeeds on $[c_\alpha]\pi$
  for all $\alpha$ in some final segment $\{\alpha:\gamma\le\alpha<\mu\}$ of $\mu$, where $\gamma<\mu$.

Here "$u$ succeeds on $\pi$" means that $u\star\pi$ succeeds. Steps introduce no new bottom, and in the
last two clauses every bottom that occurs in a premise occurs in the conclusion. So for all processes,
including those in which both bottoms occur, success is preserved by backward steps and the last three
clauses hold. Moreover $h_l$ succeeds on every stack in which $b_l$ occurs.

If steps lead from $u\star\pi$ to $v\star\rho$, we say that $u$, on the stack $\pi$, *runs* $v$ on
$\rho$. In that case $u$ succeeds on $\pi$ if $v$ succeeds on $\rho$.

**Change of bottoms.** *Suppose that $b_1$ does not occur in a process and that all tokens and testers in
it have the same index. If the process succeeds, then changing every $b_0$ to $b_1$ makes it fail.*

*Proof.* We use induction on the generation of success. The head of a process and the top of its stack
determine the one rule that can apply, and this is the same rule for the changed process. Steps commute
with the change and introduce no new tokens or testers, so for steps the induction hypothesis suffices.
The program $h_0$ fails on a stack in which only $b_1$ occurs. The clause for testers does not apply,
since the indices are the same. Suppose the process succeeds by the clause for $\mathsf{maj}$ and the
changed process succeeds too. Two majorities among three programs share a member, so one premise succeeds
both before and after the change, contrary to the induction hypothesis. The clause for $\mathsf{lim}$ is
treated in the same way, since two final segments of $\mu$ have a common member. ∎

In particular, no standard program succeeds on both $b_0$ and $b_1$.

## 2. Realizers, validity and the auxiliary model

Let $\Pi$ be the set of stacks. The *ground sorts* are $2=\{0,1\}$, $\omega$, $W$, $\omega_2$,
$\mathcal P(\Pi)$ and the set $\mathcal C$ of codes defined in section 10, closed under finite products and
full function spaces. We also call their elements, and the functions and relations on them, *ground*, to
distinguish them from their counterparts in the model $M$ introduced below. By "in the ground" we mean:
in the universe of sets in which we work.

We use a first-order language with a sort for each ground sort and a name for each ground function,
including constants and evaluation. Its atomic formulas are $\bot$, $x\ne y$ at each sort, and
$\mathbf T(p)$ for $p$ of sort $\mathcal P(\Pi)$. The other formulas are built with $\to$ and $\forall$, and
we use the classical abbreviations for the remaining connectives. In particular $\neg A$ is $A\to\bot$, and
$x=y$ is $\neg(x\ne y)$.

A formula $A$ with ground arguments has a set $\lVert A\rVert$ of stacks, its *tests*. A program $u$
*realizes* $A$, written $u\Vdash A$, if $u$ succeeds on every test of $A$. We define the tests by
recursion:

$$
\begin{gathered}
\lVert\mathbf T(p)\rVert=p,\qquad \lVert\bot\rVert=\Pi,\qquad
\lVert x\ne y\rVert=\begin{cases}\Pi&\text{if }x=y,\\ \varnothing&\text{if }x\ne y,\end{cases}\\
\lVert A\to B\rVert=\{[u]\pi:u\Vdash A,\ \pi\in\lVert B\rVert\},\qquad
\lVert\forall x\,A(x)\rVert=\bigcup_x\lVert A(x)\rVert.
\end{gathered}
$$

So a realizer of $\bot$ succeeds on every stack and realizes everything, and a formula without tests is
realized by every program. We call $A$ *valid* if one standard program realizes $A$ at every assignment
of ground arguments to its free variables.

**Validity is consistent and closed under classical first-order deduction.** The formula $\bot$ is not
valid, by the change of bottoms. Application and abstraction give the elimination and the introduction of
$\to$, where the realizers supplied for the assumptions may be any programs. A program realizes
$\forall x\,A(x)$ just when it realizes every instance. The program $\mathsf{cc}$ realizes Peirce's law,
since $k_\pi\Vdash A\to B$ whenever $\pi\in\lVert A\rVert$. The identity $I=\lambda x.x$ realizes $x=x$.
Finally, $\lambda d\,u.\,\mathsf{cc}(\lambda k.\,d(k\,u))$ realizes $x=y\to(A(x)\to A(y))$. To see this,
let $d\Vdash x=y$, $u\Vdash A(x)$ and $\pi\in\lVert A(y)\rVert$. The program runs $d$ on $[k_\pi\,u]\pi$,
so it is enough that $k_\pi\,u$ realizes $x\ne y$. If $x$ and $y$ are different, there are no tests. If
they are the same, then on every stack $k_\pi\,u$ runs $u$ on $\pi$, which succeeds.

We shall often use two simple facts. An equation between ground terms that is true at all ground
arguments is valid, by $I$. And two formulas that have the same tests at all arguments are validly
equivalent, by $I$ in both directions.

**The auxiliary model.** By the completeness theorem the valid sentences have a first-order model. Let
$M$ be any such model, with the congruence $x=y$ factored out, so that $=$ is identity in $M$. We write
$D(S)$ for the sort of $M$ that corresponds to $S$, and expressions for ground functions also denote
their interpretations in $M$. *Definable* means definable in $M$ with parameters, unless we say
otherwise. Everything below holds for every such $M$. Again by completeness, a formula that is true at
all arguments in every $M$ is valid.

**Definable sets.** For a formula $G(z,x)$ let $f$ be the ground function with
$f(z)(x)=\lVert G(z,x)\rVert$. Then $\mathbf T(f(z)(x))$ and $G(z,x)$ have the same tests, so they are
equivalent in $M$. Hence the definable subsets of $D(S)$ are exactly the sets $\{x:\mathbf T(p(x))\}$
with $p\in D(\mathcal P(\Pi)^S)$, and so formulas can quantify over them.

## 3. The four elements of $D(2)$

For a ground relation $Q$ let $[Q]$ be its characteristic function, with values in $2$. By the ground
equations $D(2)$ is a Boolean algebra. In $M$ we have $[x=y]=1$ just when $x=y$, since the formulas
$[x=y]\ne1$ and $x\ne y$ have the same tests.

**Some element of $D(2)$ is neither $0$ nor $1$.** The program
$\lambda u.\,\mathsf{cc}(\lambda k.\,u(k\,h_0,k\,h_1))$ realizes

$$\neg\forall x\,(x\ne0\to(x\ne1\to\bot)).$$

To see this, let $u$ realize the universal formula and let $\pi$ be a stack. The program runs $u$ on
$[k_\pi\,h_0,k_\pi\,h_1]\pi$. Choose $l$ such that $b_l$ occurs in $\pi$, and consider the instance
$x=l$. One of the two disequalities is then $l\ne l$. The argument supplied for it is $k_\pi\,h_l$, which
realizes $\bot$, since on every stack it runs $h_l$ on $\pi$. The other disequality has no tests. So
$u$ succeeds.

**There is no chain $0<x<y<1$ in $D(2)$.** The program $\mathsf{maj}$ realizes

$$x\ne0\to\bigl(y\ne1\to(x\ne y\to(x\land y)\ne x)\bigr).$$

The conclusion has tests only if $x\le y$ in $2$. In that case at least two of the three disequalities in
the antecedents are false, so at least two of the three arguments realize $\bot$ and succeed on every
stack.

It follows that every element of $D(2)$ other than $0$ and $1$ is an atom, and so is its complement.
Hence $D(2)$ has exactly four elements, namely $0$, $1$ and two complementary atoms.

**One of the two atoms is definable without parameters.** For $l\in2$ let $C_l$ be the set of stacks in
which only the bottom $b_l$ occurs. Since $l\mapsto C_l$ is a ground function, we have a formula
$\operatorname{Side}(x):=\mathbf T(C_x)$ with $x$ of sort $2$. Write $\bar x$ for the complement of $x$. The
following two formulas are valid.

*The first formula* is $\operatorname{Side}(x)\lor\operatorname{Side}(\bar x)$. The program $\lambda u\,v.\,u(\mathsf{cc}\,v)$
takes realizers $u$ and $v$ of the negations of the two disjuncts to a realizer of $\bot$. For this we
need that $\mathsf{cc}\,v$ realizes $\operatorname{Side}(x)$. On a stack $\rho\in C_x$ it runs $v$ on
$[k_\rho]\rho$, and $k_\rho$ realizes $\operatorname{Side}(\bar x)$, because both bottoms occur in every
process $k_\rho\star\rho'$ with $\rho'\in C_{\bar x}$.

*The second formula* is
$x\ne0\to(x\ne1\to(\operatorname{Side}(x)\to(\operatorname{Side}(\bar x)\to\bot)))$. Let $p,q,r,s$
realize the four antecedents, in this order. We claim that the program

$$\mathsf{maj}\bigl(\mathsf{maj}(p,s,h_0),\ \mathsf{maj}(q,r,h_0),\ \mathsf{maj}(p,r,h_1)\bigr)$$

succeeds on every stack $\pi$. If both bottoms occur in $\pi$, this is immediate. Otherwise
$\pi\in C_l$ for one $l$, and $h_l$ succeeds on $\pi$. If $x=0$ then $p$ realizes $\bot$, and if $x=1$
then $q$ does. If $l=x$ then $r$ succeeds on $\pi$, and otherwise $s$ does. In each case at least two
of the inner majorities succeed, as the following table shows. They are numbered from left to right.

| $x$ | $l$ | succeed on $\pi$ | inner majorities that succeed |
|:-:|:-:|:-:|:-:|
| 0 | 0 | $p,\ r,\ h_0$ | 1, 2, 3 |
| 0 | 1 | $p,\ s,\ h_1$ | 1, 3 |
| 1 | 0 | $q,\ s,\ h_0$ | 1, 2 |
| 1 | 1 | $q,\ r,\ h_1$ | 2, 3 |

So in $M$ exactly one of the two atoms satisfies $\operatorname{Side}$. We call it $i$ and the other one
$j$. Both have definitions without parameters, the same for every $M$.

**Coordinates.** Let $a$ be one of the atoms $i,j$. We say that a ground relation $Q$ *holds at $a$* if
$a\le[Q]$, and we write, for instance, $x=_ay$ and $x<_ay$. Since $a$ is an atom, exactly one of $Q$ and
its negation holds at $a$, and a conjunction holds at $a$ just when both conjuncts do. So every
quantifier-free law that is true of all ground arguments holds at each atom, by the corresponding
equation between characteristic functions. We use three consequences.

- Ground functions respect $=_a$.
- Two elements that agree at both atoms are identical, since $i\lor j=1$.
- Given $x$ and $y$ in $D(S)$, some element agrees with $x$ at $a$ and with $y$ at the other atom. It is
  the value at $(a,x,y)$ of the ground function "$x$ if the first argument is $1$, and $y$ otherwise".

## 4. Least elements of $D(W)$

Given a ground well-order of $S$, we order $D(S)$ *lexicographically*: compare first at $i$, then at $j$.
This is a linear order of $D(S)$, definable without parameters.

**Lemma 1.** *Every nonempty definable subset of $D(W)$ has a least element in the lexicographic order.*

The lemma is special to $W$. By the proof of Lemma 6 its analogue for $\omega_2$ is false. The constants
$c_\alpha$ and $\mathsf{lim}$ are there to make it true for $W$. They let programs carry out induction and
search along the elements of $D(W)$ that satisfy a certain predicate $O$.

*The predicate $O$.* For a program $u$ put $V(u)=\{[u]\pi:\pi\in\Pi\}$, and let $O(\alpha)$ be
$\neg\mathbf T(V(c_\alpha))$, where $\alpha$ is of sort $W$. The program $\lambda k.\,k\,c_\alpha$ realizes
$O(\alpha)$. In particular $O(\omega_1)$ is valid, because $c_{\omega_1}$ is a standard program.

For a formula $B(\alpha)$ let $\forall^c\alpha\,B(\alpha)$ be $\mathbf T$ applied to the set of all stacks
$[c_\alpha]\pi$ with $\alpha\in W$ and $\pi\in\lVert B(\alpha)\rVert$. A realizer of this formula is given
the program $c_\alpha$ and has to pass the tests of $B(\alpha)$. The formula is validly equivalent to
$\forall\alpha\,(O(\alpha)\to B(\alpha))$. From left to right use
$\lambda f\,w.\,\mathsf{cc}(\lambda k.\,w(\lambda x.\,k(f\,x)))$. At a test $\pi$ of $B(\alpha)$ it
supplies $w$ with a program that, on every stack $[c_\alpha]\rho$, runs $f$ on $[c_\alpha]\pi$. From right to left
use $\lambda f\,x.\,f(\lambda k.\,k\,x)$.

*Induction along $O$.* For every formula $B$ the following is valid:

$$\forall^c\mu\,\bigl(\forall^c\alpha\,([\alpha<\mu]=1\to B(\alpha))\to B(\mu)\bigr)\to\forall^c\mu\,B(\mu).$$

Put

$$
L=\lambda x\,f.\,f((x\,x)f),\qquad
E=\lambda p\,h\,x.\,h\bigl(x,\ \lambda y\,v.\,\mathsf{cc}(\lambda k.\,v(k(p(h,y))))\bigr),\qquad P=(L\,L)E.
$$

Then $P$ runs $E$ with $P$ itself as first argument. Let $h$ realize the antecedent. We show by ordinary
induction on $\mu\in W$ that $P$ succeeds on $[h,c_\mu]\pi$ for every $\pi\in\lVert B(\mu)\rVert$. On this
stack $P$ runs $h$ on $[c_\mu,g]\pi$ with $g=\lambda y\,v.\,\mathsf{cc}(\lambda k.\,v(k(P(h,y))))$. So it is
enough that $g$ realizes $\forall^c\alpha\,([\alpha<\mu]=1\to B(\alpha))$. A test of this formula is a
stack $[c_\alpha,v]\rho$ with $v\Vdash[\alpha<\mu]=1$ and $\rho\in\lVert B(\alpha)\rVert$, and there $g$ runs
$v$ on $[k_\rho(P(h,c_\alpha))]\rho$. If $\alpha<\mu$, then $k_\rho(P(h,c_\alpha))$ realizes $\bot$, since on
every stack it runs $P$ on $[h,c_\alpha]\rho$, which succeeds by the induction hypothesis. If
$\alpha\ge\mu$, then $[\alpha<\mu]\ne1$ has no tests, so $v$ succeeds with every argument.

*Search along $O$.* In $M$, if $O(\mu)$ and $[\beta<\mu]\ne0$, then there is $\alpha$ with $O(\alpha)$ and
$[\alpha<\mu]=1$ such that $[\beta<\mu]\le[\beta\le\alpha]$. To prove this, let $\chi$ be the value in $2$
of the ground statement "if $\beta<\mu$ then $\beta\le\alpha$". We claim that
$\lambda x\,v\,u.\,\mathsf{lim}(x,\lambda y.\,u(y,I),v)$ realizes

$$\forall^c\mu\,\Bigl([\beta<\mu]\ne0\to\bigl(\forall^c\alpha\,([\alpha<\mu]=1\to\chi\ne1)\to\bot\bigr)\Bigr).$$

On a test $[c_\mu,v,u]\pi$ it runs $\mathsf{lim}$ on $[c_\mu,\lambda y.\,u(y,I),v]\pi$. If $\mu=0$, then
$[\beta<\mu]\ne0$ is false, so $v$ realizes $\bot$, and $\mathsf{lim}$ runs $v$ on $\pi$. If $\mu>0$, let
$\gamma$ be $\beta$ if $\beta<\mu$, and $0$ otherwise. For $\gamma\le\alpha<\mu$ we have $[\alpha<\mu]=1$,
which $I$ realizes, and $\chi=1$, so every stack is a test of $\chi\ne1$. Therefore $u$ succeeds on
$[c_\alpha,I]\pi$ for all these $\alpha$, which is what the clause for $\mathsf{lim}$ requires.

*Proof of Lemma 1.* Let $Y$ be a nonempty definable subset of $D(W)$, and let $a$ be an atom. Say that
$y\in Y$ is *least at $a$* if $y\le_ay'$ for all $y'\in Y$. We show by induction along $O$ that, for all
$\mu$ with $O(\mu)$, if some $y\in Y$ satisfies $y<_a\mu$, then $Y$ has a member that is least at $a$.
Suppose $y\in Y$ and $y<_a\mu$. Then $[y<\mu]\ne0$, so search gives $\alpha$ with $O(\alpha)$,
$[\alpha<\mu]=1$ and $y\le_a\alpha$. If $y$ is least at $a$, we are done. Otherwise some $y'\in Y$ satisfies
$y'<_ay\le_a\alpha$, and the induction hypothesis for $\alpha$ applies.

Now take $\mu=\omega_1$, the top element of $W$. If no member of $Y$ is below it at $a$, then all members of
$Y$ agree with it at $a$ and are least at $a$. So in every case some member is least at $a$. The set of
members of $Y$ that are least at $i$ is again definable and nonempty, so it has a member that is least at
$j$. This is the lexicographically least member of $Y$. ∎

## 5. Listing

**Lemma 2.** *For each formula $G(z,y)$ there is a ground function $g$ such that, in $M$, if some $y$
satisfies $G(z,y)$, then $G(z,g(z,\nu))$ holds for some $\nu\in D(W)$.*

*Proof.* There are $\omega_1$ programs, so we can index all of them by elements of $W$. For ground
arguments let $g(z,\nu)$ be some $y$ such that the program with index $\nu$ realizes $G(z,y)$, and a fixed
default value if there is no such $y$. Then $\lambda x\,w.\,w\,x$ realizes

$$G(z,y)\to\neg\forall\nu\,\neg G(z,g(z,\nu)).$$

For if $x$ realizes $G(z,y)$ and $\nu$ is an index of $x$, then $x$ also realizes $G(z,g(z,\nu))$. ∎

By Lemma 1 there is a lexicographically least such $\nu$. So we can select an instance of $G(z,\cdot)$ by a
definition in which $z$ is the only parameter.

## 6. Necessity

For a formula $A$ with ground arguments put

$$
\Box A=\mathbf T\bigl(\{[u]\pi:u\text{ succeeds on }[\theta]\rho\text{ for every standard }\theta\Vdash A
\text{ and every stack }\rho\}\bigr).
$$

If $A$ has free variables, then so does $\Box A$, since the displayed set is a ground function of their
values.

**Necessitation.** *If $A$ is valid, then so is $\Box A$, also when $A$ has free variables.* If the
standard program $\theta$ realizes $A$ at all arguments, then $\lambda u.\,u\,\theta$ realizes $\Box A$ at
all arguments.

**The modal axioms.** The following formulas are valid, by the realizers on the right.

$$
\begin{aligned}
&\Box A\to A && \mathsf{cc}\\
&\Box(A\to B)\to(\Box A\to\Box B) && \lambda v\,w\,u.\,v(\lambda x.\,w(\lambda y.\,u(x\,y)))\\
&\Box A\to\Box\Box A && \lambda v\,u.\,v(\lambda x.\,u(\lambda z.\,z\,x))
\end{aligned}
$$

For the first, let $\pi\in\lVert A\rVert$. Then $k_\pi$ succeeds on $[\theta]\rho$ for every standard
$\theta\Vdash A$ and every $\rho$, so $[k_\pi]\pi$ is a test of $\Box A$. For the other two, the programs
passed to $u$ are standard realizers of $B$ and of $\Box A$. They are formed by application and as in
necessitation, respectively.

**Counting.** Let $N(n)$ be $\neg\mathbf T(V(\theta_n))$, where $n$ is of sort $\omega$, and let
$[\theta_n\Vdash A]$ be the value in $2$ of the ground relation "$\theta_n$ realizes $A$" between $n$ and
the arguments of $A$. The following is valid:

$$\Box A\leftrightarrow\exists n\,\bigl(N(n)\land[\theta_n\Vdash A]=1\bigr).\tag{1}$$

The right side is equivalent to $\neg\forall n\,([\theta_n\Vdash A]=1\to\mathbf T(V(\theta_n)))$. From left
to right use $\lambda v\,w.\,v(w\,I)$. If $w$ realizes the universal formula, then $w\,I$ succeeds on
$[\theta]\rho$ for every standard $\theta\Vdash A$. From right to left use
$\lambda f\,u.\,f(\lambda z\,x.\,z(u\,x))$. Let $[u]\pi$ be a test of $\Box A$. We need that
$\lambda z\,x.\,z(u\,x)$ realizes the universal formula. So let $z\Vdash[\theta_n\Vdash A]=1$. On
$[z,\theta_n]\rho$ it runs $z$ on $[u\,\theta_n]\rho$. If $\theta_n\Vdash A$, then $u\,\theta_n$ realizes
$\bot$, by the choice of $u$. Otherwise $[\theta_n\Vdash A]\ne1$ has no tests, and $z$ succeeds with every
argument.

Only the ground enumeration of the standard programs has to be countable. The elements of $D(\omega)$ that
satisfy $N$ need not be standard numbers.

## 7. The model of Classicism

Put $S_e=\mathcal C$ and $S_t=\mathcal P(\Pi)$, and let $S_{\sigma\tau}$ be the set of all functions from
$S_\sigma$ to $S_\tau$. We define formulas $x\approx_\sigma y$ by recursion on types:

$$
\begin{aligned}
x\approx_ey\ &:=\ \Box(x=y),\\
p\approx_tq\ &:=\ \Box(\mathbf T(p)\leftrightarrow\mathbf T(q)),\\
f\approx_{\sigma\tau}g\ &:=\ \Box\,\forall x\,y\,\bigl(x\approx_\sigma y\to f(x)\approx_\tau g(y)\bigr).
\end{aligned}
$$

We omit the subscript when the type is clear. We call $x$ *admissible* if $x\approx x$. The domain of type
$\sigma$ of our model consists of the admissible elements of $D(S_\sigma)$ modulo $\approx_\sigma$. We
first show that this makes sense.

**The box rule.** *Let $\Gamma$ be a conjunction of formulas of the form $x\approx y$. If $\Gamma\to B$ is
valid, then so is $\Gamma\to\Box B$.* By necessitation and distribution $\Box\Gamma\to\Box B$ is valid, and
$\Gamma\to\Box\Gamma$ is valid since each conjunct of $\Gamma$ begins with a box.

**Symmetry and transitivity.** It is valid that $\approx$ is symmetric and transitive, by induction on
types. At $e$ the relation is just identity, since $x=y$ implies $\Box(x=y)$ by substitution in the valid
formula $\Box(x=x)$. At $t$ this follows from the modal axioms. At an arrow type, suppose
$f\approx g$ and $x\approx y$. Then $y\approx x$, so $f(y)\approx g(x)$ and hence $g(x)\approx f(y)$. The
box rule gives $g\approx f$. For transitivity, suppose $f\approx g$, $g\approx h$ and $x\approx y$. Then
$y\approx y$, so $f(x)\approx g(y)$ and $g(y)\approx h(y)$. Hence $f(x)\approx h(y)$, and the box rule gives
$f\approx h$.

At every type some ground element is validly admissible. At $e$ and at $t$ every element is admissible, and
at arrow types a constant function is, if its value is.

**Terms.** We evaluate the terms of the language of C in the full ground spaces $S_\sigma$. The value of a
logical constant is the function that returns the tests of its truth clause. For instance, $\forall_\sigma$
sends $f$ to $\lVert\forall x\,(x\approx x\to\mathbf T(f(x)))\rVert$, and identity sends $x$ and $y$ to
$\lVert x\approx y\rVert$. So $\mathbf T$ applied to the value of a formula gives back its truth clause, in
which the quantifiers range over the admissible elements and identity is $\approx$. A constant of $\Sigma$
of relational type $\tau$ has the value of the closed term $\top_\tau$, and the constants of type $e$ have
one fixed code as value. We write $\llbracket K\rrbracket$ for the value of the term $K$, as a function of
its free variables.

**Lemma 3.** *It is valid that related assignments give related values. That is, if $x_k\approx y_k$ for
all free variables of $K$, then $\llbracket K\rrbracket(\bar x)\approx\llbracket K\rrbracket(\bar y)$.*

*Proof.* We use induction on terms. For an application we drop the box in the clause for arrow types. For an
abstraction we apply the box rule to the induction hypothesis for a new pair of related arguments. For a
logical constant, related arguments give equivalent truth clauses: related properties are true of the
same admissible elements, and symmetry and transitivity take care of identity. The box rule turns the
equivalence into $\approx_t$, and then it applies again to each of the arguments, from last to first. ∎

**The model.** Its domains are as announced. A term denotes the class of its value at representatives of
the assignment, and a proposition is true if $\mathbf T$ holds of its representatives. By Lemma 3 denotation
is well defined and respects application. Values depend only on the free variables, and
$\beta\eta$-equivalent terms have the same value, by ground equations. The truth clauses say that the
quantifiers range over the domains and that identity is identity of classes. So this is a BBK-model
(*Classicism*, Definition 3.1), and every theorem of H is true in it.

**It is a model of C.** Suppose $\varphi\leftrightarrow\psi$ is true under all assignments in all the
models that arise in this way from the different $M$, as it is if H proves it. By completeness it is valid
that the two truth clauses are equivalent whenever the free variables are admissible. Let $\bar v$ be the
variables to be abstracted and $\bar z$ the other free variables. Suppose $\bar z$ are admissible and
$\bar x\approx\bar y$. By Lemma 3, $\mathbf T(\llbracket\varphi\rrbracket(\bar z,\bar x))$ is then equivalent
to $\mathbf T(\llbracket\psi\rrbracket(\bar z,\bar y))$. We use the box rule once to get
$\llbracket\varphi\rrbracket(\bar z,\bar x)\approx_t\llbracket\psi\rrbracket(\bar z,\bar y)$, and then once for
each abstracted variable, from last to first. This gives
$\llbracket\lambda\bar v.\varphi\rrbracket(\bar z)\approx\llbracket\lambda\bar v.\psi\rrbracket(\bar z)$. So
$\lambda\bar v.\varphi=\lambda\bar v.\psi$ is true under all assignments in all these models. Therefore
Logical Equivalence holds, and each of the models is a model of C.

**Necessity in the model.** The proposition $\Box p$ is $p=\top$. Its truth clause is
$\Box(\mathbf T(p)\leftrightarrow\mathbf T(\top))$, which is validly equivalent to $\Box\mathbf T(p)$. So
necessity in the model agrees with the operator of section 6. In particular, if a sentence is true in all
the models that arise from the different $M$, then its truth clause is valid, and so by necessitation the
sentence is necessary in all of them.

**Names.** Let $G(z,x)$ be a formula with $x$ of sort $S_\sigma$, and let $s$ be the ground function that
sends $z$ to

$$s_z\colon\ x\mapsto\lVert\exists x'\,(x\approx x'\land G(z,x'))\rVert.$$

By symmetry and transitivity, $x\approx y$ implies $\mathbf T(s_z(x))\leftrightarrow\mathbf T(s_z(y))$. So by
the box rule it is valid that $s_z$ is admissible. If $G(z,\cdot)$ is invariant under $\approx$ on the
admissible elements, then $\mathbf T(s_z(x))$ is equivalent to $G(z,x)$ for all admissible $x$. Hence every
invariant definable property of admissible elements is the extension of a property in the model. For
relations with several arguments the construction is the same. We say that $s_z$ *names* the property or
relation. It is important for section 9 that $s_z$ is given by a ground function of $z$.

## 8. Canonical representatives

**Lemma 4.** *Fix a ground well-order of $S_\sigma$. In $M$ every $\approx_\sigma$-class of admissible
elements has a lexicographically least member.*

*Proof.* The formula $x\approx_\sigma y$ has the form $\Box A(x,y)$. Let $\operatorname{Wit}(x,n,y)$ be the
ground relation $\theta_n\Vdash A(x,y)$. By (1), $x\approx y$ holds in $M$ just when
$[\operatorname{Wit}(x,n,y)]=1$ for some $n$ with $N(n)$.

In the ground let $f(x,n)$ be the first $y$ with $\operatorname{Wit}(x,n,y)$, or a fixed default if there is
none, and let $d(x,n)$ be $1$ if there is such a $y$ and $0$ otherwise. For a given $x$ there are only
countably many values $f(x,n)$. Let $r(x,n)$ be the rank of $f(x,n)$ among them, in the order of
$S_\sigma$. This is a countable ordinal, so it belongs to $W$. The following laws hold for all ground
arguments:

- If $d(x,n)=1$, then $\operatorname{Wit}(x,n,f(x,n))$.
- If $\operatorname{Wit}(x,n,y)$, then $d(x,n)=1$ and $f(x,n)\le y$.
- $r(x,n)\le r(x,m)$ just when $f(x,n)\le f(x,m)$.

Now let $x$ be an admissible element of $D(S_\sigma)$. We call $f(x,n)$ a *candidate* if $N(n)$ and
$d(x,n)=1$. By the first law every candidate belongs to the class of $x$. Conversely let $y$ belong to the
class. Then $[\operatorname{Wit}(x,n,y)]=1$ for some $n$ with $N(n)$. By the second law, applied at both
atoms, $f(x,n)$ is a candidate and is at most $y$ at both atoms. So below every member of the class there is
a candidate. In particular there are candidates, since $x\approx x$. By Lemma 1 there is a candidate whose
rank is lexicographically least. By the third law ranks compare at each atom as the candidates do, so this
candidate is the least one. Hence it is the least member of the class. ∎

We write $\operatorname{can}(x)$ for the least member of the class of $x$. It is definable from $x$ without
other parameters, and related elements have the same $\operatorname{can}(x)$. The proof uses in an essential
way that there are only countably many standard programs, since this puts the ranks in $W$.

## 9. □Modalized Relational Choice holds

A relation is *serial* if it relates each $x$ to some $y$, and *functional* if it relates each $x$ to
exactly one $y$.

Let $U$ be an admissible element of $D(S_{\sigma\tau t})$. We define a relation that selects from $U$. Apply
Lemma 2 to the formula "$y$ is admissible and $\mathbf T(U(c)(y))$", with $z=(U,c)$, and let
$g(U,c,\nu)$ be the resulting ground function. Let $\operatorname{Sel}(U,x,y)$ say that $x$ is admissible and
that, for $c=\operatorname{can}(x)$, there is $\nu\in D(W)$ such that $g(U,c,\nu)$ is admissible and
$\mathbf T(U(c)(g(U,c,\nu)))$, and that $y\approx g(U,c,\nu)$ for the lexicographically least such $\nu$.

The formula $\operatorname{Sel}(U,x,y)$ has no parameters besides $U$, $x$ and $y$. It is invariant in $x$,
because related elements have the same canonical representative, and it is invariant in $y$. So by the
construction of names there is a ground function $U\mapsto s_U$ such that, in every $M$, $s_U$ is admissible
and $\mathbf T(s_U(x)(y))$ is equivalent to $\operatorname{Sel}(U,x,y)$ for all admissible $x$ and $y$.

Suppose that $U$ is serial in the model. Let $x$ be admissible and $c=\operatorname{can}(x)$. Some
admissible $y$ satisfies $\mathbf T(U(c)(y))$. So the $y$ with $\mathbf T(s_U(x)(y))$ form exactly one class.
They satisfy $\mathbf T(U(c)(y))$ and therefore $\mathbf T(U(x)(y))$, since $U$ is admissible and
$c\approx x$. Hence $s_U$ is functional and included in $U$. All this holds for every $M$. By completeness
the following is valid, where the formulas on the right are read by their truth clauses:

$$
U\approx U\to\Bigl(\operatorname{Serial}(U)\to
\operatorname{Functional}(s_U)\land\forall x\,y\,.\,(s_Ux)y\to(Ux)y\Bigr).\tag{2}
$$

The antecedent has the form that the box rule requires. So we may put a box in front of the consequent and
distribute it:

$$
U\approx U\to\Bigl(\Box\operatorname{Serial}(U)\to
\Box\operatorname{Functional}(s_U)\land\Box\forall x\,y\,.\,(s_Ux)y\to(Ux)y\Bigr).
$$

The last conjunct is $s_U\le U$. Thus, in every model that arises from some $M$, every necessarily serial
relation is entailed by a necessarily functional one. This is Modalized Relational Choice at the types
$\sigma,\tau$. Since it holds in all these models, it is necessary in all of them, by section 7. This proves
□Modalized Relational Choice. Relational Choice and □Relational Choice follow in the same way from (2).

## 10. Bounded chains and coded sets

For $x,y\in D(\omega_2)$ write $x\ll y$ if $[x<y]=1$, that is, if $x$ is below $y$ at both atoms. A *chain* is
a subset of $D(\omega_2)$ any two distinct members of which are related by $\ll$, in one order or the other.
A *strict upper bound* of a set is an element $\xi$ such that $x\ll\xi$ for all its members $x$.

**Lemma 5.** *Every definable chain has a strict upper bound.*

*Proof.* Let $R$ be a definable chain, and let $u$ be the tuple of parameters in its definition. Let $a$ be
one of the atoms and $a'$ the other one. Distinct members of $R$ differ at each atom. So for each $x$ there
is at most one $y\in R$ with $y=_ax$. Apply Lemma 2 to the formula "$y\in R$ and $y=_ax$", with $z=(u,x)$,
and let $g(u,x,\nu)$ be the resulting ground function. In the ground put

$$\delta(u)=\sup_{\nu\in W}\bigl(g(u,0,\nu)+1\bigr).$$

This is below $\omega_2$, because $\omega_2$ is regular and $W$ has only $\omega_1$ elements. Now let
$y\in R$, and let $x$ agree with $y$ at $a$ and with $0$ at $a'$. The only member of $R$ that agrees with
$x$ at $a$ is $y$. So for some $\nu$ we have

$$y=g(u,x,\nu)=_{a'}g(u,0,\nu)<_{a'}\delta(u).$$

Thus every member of $R$ is below $\delta(u)$ at $a'$. The same argument with $a$ and $a'$ interchanged gives
an element that is above every member of $R$ at $a$. The ground maximum of the two is a strict upper bound
of $R$. ∎

**Codes.** Let $\mathcal C$ be the set of all functions $z$ from an ordinal $\operatorname{lh}(z)<\omega_2$,
the *length* of $z$, to $\mathcal P(\Pi)$. We put $z(x)=\varnothing$ for $x\ge\operatorname{lh}(z)$. In $M$ an
element $z$ of $D(\mathcal C)$ *codes* the set

$$X_z=\{x\in D(\omega_2):x\ll\operatorname{lh}(z)\text{ and }\mathbf T(z(x))\}.$$

*Every definable set with a strict upper bound $\xi$ is $X_z$ for some $z$ of length $\xi$.* Let the set be
defined by $G(u,x)$. In the ground there is a function that sends $u$ and $\xi$ to the restriction of
$x\mapsto\lVert G(u,x)\rVert$ to $\xi$. Its value is a code $z$ of length $\xi$, and $z(x)=\lVert G(u,x)\rVert$ if
$x<\xi$. In $M$ this last law applies to all $x\ll\xi$.

**Lemma 6.** *No definable $F\subseteq D(\mathcal C)$ contains, for each $z\in D(\mathcal C)$, exactly one
$z'$ with $X_{z'}=X_z$.*

*Proof.* Suppose that $F$ is such a set. For a coded set $X$ let $\operatorname{bd}(X)$ be the length of the
member of $F$ that codes $X$. This is a strict upper bound of $X$. It depends only on the set $X$, and it is
definable from a code of $X$.

A *tower* is a definable chain $R$ such that every nonempty definable subset of $R$ has a least element in
the order $\ll$, and such that

$$x=\operatorname{bd}(R_x)\quad\text{for all }x\in R,\qquad\text{where }R_x=\{y\in R:y\ll x\}.$$

Here $R_x$ is a coded set, since $x$ is a strict upper bound of it.

*Of any two towers, one is an initial segment of the other.* Let $R$ and $R'$ be towers, and let $J$ be the
set of all $x\in R\cap R'$ with $R_x=R'_x$. If $x\in J$ and $y\in R_x$, then $y\in R'_x$, and $R_y=R'_y$,
since both consist of the members of $R_x=R'_x$ that are below $y$. So $y\in J$. Hence $J$ is an initial
segment of $R$, and likewise of $R'$. Suppose that $J$ is neither $R$ nor $R'$. Let $x$ be the least element
of $R\setminus J$ and $x'$ the least element of $R'\setminus J$. Then $R_x=J=R'_{x'}$, so
$x=\operatorname{bd}(J)=x'$. But then $x\in J$, which is a contradiction.

*The union $R^*$ of all towers is a tower.* It is definable, because formulas can quantify over definable
sets. Any two of its members belong to a common tower, so it is a chain. Every tower $R$ is an initial
segment of $R^*$. So $R^*_x=R_x$ for $x\in R$, and if a definable subset of $R^*$ meets $R$, then the least
element of its intersection with $R$ is its least element.

By Lemma 5 the definable chain $R^*$ has a strict upper bound, so it is a coded set, and
$R^*\cup\{\operatorname{bd}(R^*)\}$ is a tower as well. Hence $\operatorname{bd}(R^*)$ belongs to $R^*$. But it
is a strict upper bound of $R^*$, which is a contradiction. ∎

The proof only uses a definable function that gives each coded set a strict upper bound. So there is no such
function. This is why the analogue of Lemma 1 for $\omega_2$ is false. Otherwise the lexicographically least
strict upper bound would be such a function.

## 11. Transversal Choice and Transversal fail at every type

**Lemma 7.** *For each type $\sigma$ there is a ground function $\iota_\sigma\colon\mathcal C\to S_\sigma$ such
that, in $M$, all its values are admissible and $\iota_\sigma(z)\approx\iota_\sigma(z')$ only if $z=z'$.*

*Proof.* At type $e$ we take the identity function, since $S_e=\mathcal C$ and $\approx_e$ is identity.

At type $t$ we use tokens and testers. Since $\omega_2\le2^{\omega_1}$ and
$(2^{\omega_1})^{\omega_1}=2^{\omega_1}$, there is an injection $z\mapsto A_z$ of $\mathcal C$ into
$\mathcal P(\omega_1)$. Put

$$\iota_t(z)=p_z=\{[t_\alpha]\pi:\alpha\in A_z,\ \pi\in\Pi\}.$$

Let $z$ and $z'$ be different codes in the ground. We claim that no standard program realizes
$\mathbf T(p_z)\leftrightarrow\mathbf T(p_{z'})$. Otherwise there would be standard realizers of both
directions. By symmetry we may assume that there is $\beta\in A_{z'}\setminus A_z$. Let $\theta$ be a standard
realizer of $\mathbf T(p_z)\to\mathbf T(p_{z'})$. The tester $e_\beta$ realizes $\mathbf T(p_z)$, because
$\beta\notin A_z$. So $\theta$ succeeds on $[e_\beta,t_\beta]b_l$ both for $l=0$ and for $l=1$. This contradicts
the change of bottoms, since $\beta$ is the only index of a token or tester in this process. So the law

$$[\theta_n\Vdash(\mathbf T(p_z)\leftrightarrow\mathbf T(p_{z'}))]\le[z=z']$$

is true for all $n$, $z$ and $z'$ in the ground. If $p_z\approx_tp_{z'}$ in $M$, then by (1) the left side is
$1$ for some $n$, and therefore $z=z'$.

At type $\sigma\tau$ let $\iota_{\sigma\tau}(z)$ be the constant function with value $\iota_\tau(z)$. It is
admissible, since $\iota_\tau(z)$ is. If $\iota_{\sigma\tau}(z)\approx\iota_{\sigma\tau}(z')$, then evaluation at
an admissible argument gives $\iota_\tau(z)\approx\iota_\tau(z')$, and so $z=z'$. ∎

**Transversal Choice fails.** Let $\sigma$ be a type. On the admissible elements of $D(S_\sigma)$ consider the
relation that holds between $x$ and $y$ in two cases: there are $z$ and $z'$ such that
$x\approx\iota_\sigma(z)$, $y\approx\iota_\sigma(z')$ and $X_z=X_{z'}$; or neither $x$ nor $y$ is related by
$\approx$ to a value of $\iota_\sigma$. By Lemma 7 this is an equivalence relation. It is definable and
invariant, so it is the extension of a relation $R$ in the model. Suppose that a property $F$ in the model is
a transversal of $R$. Consider the definable set of all $z\in D(\mathcal C)$ such that $F$ is true of
$\iota_\sigma(z)$. Given $z$, there is exactly one class of $\approx_\sigma$ that $F$ is true of and that $R$
relates to $\iota_\sigma(z)$. By Lemma 7 this class contains $\iota_\sigma(z')$ for exactly one $z'$, and
$X_{z'}=X_z$. So the set contains, for each $z$, exactly one $z'$ with $X_{z'}=X_z$, contrary to Lemma 6.

**Transversal fails.** Christopher Sun showed that Transversal at $\sigma$ together with Relational Choice at
the types $\sigma t,\sigma$ gives Transversal Choice at $\sigma$
([[transversal-and-relational-choice-imply-transversal-choice]]). Since Relational Choice holds in the model
and Transversal Choice fails at every type $\sigma$, Transversal fails at every type as well.

These arguments work for every $M$. So the negation of each instance of the two principles is even necessary
in the model.

## 12. The Axiom of Infinity holds necessarily

This section is by Claude Opus 5.6 (Anthropic), prompted by Branden Fitelson. It is not part of the
Isabelle verification. For $\mathbf 0_\sigma$, $\operatorname{Suc}_\sigma$ and
$\operatorname{FiniteCardinality}_\sigma$ see the background page [[arithmetic]]. We write $X-y$ for
$\lambda u\,.\,Xu\land u\ne y$.

**Proposition.** *At every type $\sigma$ it is necessary in the model that no finite cardinality holds of
$\lambda u^\sigma\,.\,\top$. In particular [[necessary-axiom-of-infinity-e]] and
[[necessary-axiom-of-infinity-t]] hold.*

*Proof.* Say that a property $X^{\sigma t}$ is *Dedekind infinite* if there are a relation
$J^{\sigma\sigma t}$ and an instance $m$ of $X$ such that $J$, restricted to the instances of $X$, is a
one-to-one function whose values are instances of $X$ other than $m$.

*First step: H proves that no finite cardinality holds of a Dedekind infinite property.* We use the
induction that is built into the definition of $\operatorname{FiniteCardinality}_\sigma$, for the property of
cardinalities $Z$ that $Z$ holds of no Dedekind infinite property. A Dedekind infinite property has an
instance, so $\mathbf 0_\sigma$ has the property. Suppose that $Z$ has it, and that
$\operatorname{Suc}_\sigma(Z)$ holds of a Dedekind infinite $X$, by means of $J$ and $m$. Then $X$ has an
instance $y$ such that $Z$ holds of $X-y$. If we interchange $m$ and $y$ among the values of $J$, we get a
one-to-one function from the instances of $X$ to instances of $X$ other than $y$, that is, to instances of
$X-y$. Its value at $y$ is an instance of $X-y$ that is not a value at any instance of $X-y$. So $X-y$ is
Dedekind infinite, contrary to the assumption on $Z$.

*Second step: in the model $\lambda u^\sigma\,.\,\top$ is Dedekind infinite.* Since $\mathcal C$ is infinite,
there are a one-to-one function $s\colon\mathcal C\to\mathcal C$ and a code $z_0$ that is not a value of
$s$. The ground equations $[s(z)=s(z')]=[z=z']$ and $[s(z)=z_0]=0$ hold in $M$, so $s$ is one-to-one on
$D(\mathcal C)$ and $z_0$ is not a value of it. Consider the relation on the admissible elements of $D(S_\sigma)$ that holds
between $u$ and $v$ if $u\approx\iota_\sigma(z)$ and $v\approx\iota_\sigma(s(z))$ for some $z$, or if
$u\approx v$ and $u$ is not related by $\approx$ to a value of $\iota_\sigma$. By Lemma 7 it is a one-to-one
function on the domain of type $\sigma$, and the class of $\iota_\sigma(z_0)$ is not a value of it. The relation
is definable and invariant, so it has a name in the model.

By the two steps no finite cardinality holds of $\lambda u^\sigma\,.\,\top$ in the model. Since this is so for
every $M$, it is necessary, by section 7. ∎

## 13. Two earlier obstacles

The [[relational-choice-r-implies-transversal-choice-r|write-up of the question]] and its
[research notes](https://github.com/zwlgzwlg/Logical-Maps/tree/main/logical-maps/topics/classicism/verification/rc-tc-in-c)
record several attempts at a countermodel. Two of the obstacles found there concern constructions like this
one.

- *Krivine's models are not models of C, because provably equivalent formulas denote different propositions.*
  This is also true of the auxiliary model $M$, where different sets of tests can stand for necessarily
  equivalent formulas. The model of section 7 identifies them, and it admits a function only if it necessarily
  respects these identifications. Relational Choice then has to be proved for the classes. That is the purpose
  of Lemma 4.
- *Full ground function tables give Transversal Choice* (the note
  [ground-tables](https://github.com/zwlgzwlg/Logical-Maps/blob/main/logical-maps/topics/classicism/verification/rc-tc-in-c/notes/ground-tables.md)).
  The theorem of that note assumes that the ground sorts contain every function into the ground
  propositions, and that a map from them to the model commutes with the term operations. Here there is no
  such map. A ground function that separates two arguments related by $\approx$ is not admissible and has no
  counterpart in the model. The note uses such functions to show that its map is one-to-one, whereas here
  different ground propositions can belong to the same class. Moreover, a property can hold necessarily of
  each ground individual, by different programs, without holding necessarily of all individuals.

## 14. What is verified

The Isabelle theorem `relational_choice_without_transversal_choice_R` says the following, for the type system
of this map, for every signature $\Sigma$, and for every stock with infinitely many variables of each type.
There is a BBK-model in which every theorem of C is true, every instance of Relational Choice and of
Modalized Relational Choice is necessary, and the negation of every instance of Transversal Choice and of
Transversal is true. The theorem `transversal_choice_not_derivable_R` says that no instance of Transversal
Choice or of Transversal is derivable in C from all instances of the two forms of Relational Choice. The
proofs use Isabelle/HOL with the axioms of HOL-ZF, no other axioms, and no oracles.

The formal proof follows sections 1–11. It differs in some details. For instance, it uses other well-ordered
sets in place of $\omega_1+1$ and $\omega_2$, and codes of another form. The file
[SOURCE_CORRESPONDENCE.md](https://github.com/fitelson/hom-isabelle/blob/ae95a56/Applications/relational-choice/docs/SOURCE_CORRESPONDENCE.md)
matches the steps of the two notes with the formal theorems and lists the differences. Section 12 is not
verified.

**Lean addendum (GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026).**
The [action-model proof](realizability-two-stack-actions.html) independently verifies
the separation in Lean and includes section 12. It uses the ordinals of the informal
proof. In the same model, the failure of each closed instance of Transversal Choice
and Transversal is necessary.
