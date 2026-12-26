# The original two-stack model is atomless

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.

Use the original machine, the standard programs and the notation of §§1–7 of [Fitelson’s two-stack construction](realizability-two-stack-bottoms.html). Work in ZFC.

**Theorem.** In every auxiliary model $M$ of the validity theory, every nonzero proposition in the resulting model of C splits into two nonzero propositions. The same holds necessarily, at every relational type. In particular no restriction whose scalar algebra is the interval below a nonzero proposition can give scalar Atomicity.

Call an ordinal *accessible* if it satisfies the predicate $O$ defined below. We ask how precisely a proposition can locate an accessible ordinal. A single standard program that locates one in two disjoint ordered intervals already refutes the proposition. Countably many programs therefore leave a whole final segment in which no bounded interval can be forced to contain one. But an atom would decide every question about the least accessible ordinal in that segment. We give it one subset test per coordinate that would already locate this ordinal in a bounded interval.

## Parameters and transfer

Write $W=\omega_1+1$, $P=\mathbf T(p)$, and $O(x)=\neg\mathbf T(V(c_x))$, where $V(u)$ consists of the stacks $[u]\pi$. In the ground, $p$ ranges over **all** subsets of the stack set. We first choose $\beta(p)<\omega_1$. Using this function we define the least ordinal test, then choose $S(p)\subseteq\omega_1$ and $\delta(p)<\omega_1$. All choices are made in the ground for all $p$, so they give ground functions in the auxiliary language. When a subset or an interval varies with parameters we use its ground characteristic function with those parameters. We use the same symbols for the interpretations of those functions in $M$. A bracketed ground condition denotes the value of its characteristic function in the Boolean sort $D(2)$. A ground interval or subset is used through that function, so no new sort for sets of ordinals is required.

By §6, in every $M$,
$$
\Box A\quad\longleftrightarrow\quad
\exists n\,\bigl(N(n)\land [\theta_n\Vdash A]=1\bigr),
\qquad N(n)=\neg\mathbf T(V(\theta_n)).
$$
A pointwise ground implication about realizers gives an inequality between characteristic functions, which holds in $M$ by the ground equations. In particular it applies to a witness $n$ above even if $n$ is nonstandard. When changing the realizing program we must also transfer $N$. We do this explicitly below.

Every auxiliary formula with parameters gives a scalar by taking its tests as in §§2 and 7. The requirement on an atom represented by $p$ is that $\Box\neg P$ fails and that for every such formula $D$ one has $\Box(P\to D)$ or $\Box(P\to\neg D)$. All representatives of scalars are admissible. It is enough to produce a splitting test separately for each $p$, with no requirement that the test be independent of the representative.

## A program can locate an ordinal only so far

The self-application of §4 gives a standard program $C$ with the following unfolding.
$$
C\,a\,b \ \leadsto\
\mathsf{lim}\,b\,
  (\lambda b'.\,\mathsf{lim}\,a\,(\lambda a'.\,C\,a'\,b')\,h_0)\,h_1 .
$$
On any stack $\pi$, $C\,c_\alpha\,c_\eta$ succeeds whenever $h_0$ succeeds on $\pi$ if $\alpha<\eta$, and whenever $h_1$ succeeds on $\pi$ otherwise. Only this implication is needed.

Induct on $\eta$ with the assertion for all $\alpha$. If $\eta=0$ the program runs $h_1$. If $\eta>0$ and $\alpha=0$ each outer premise runs $h_0$. For $0<\alpha<\eta$ take the outer tail $\eta'\ge\alpha$. Then every inner $\alpha'<\alpha$ satisfies $\alpha'<\eta'$. For $\alpha\ge\eta>0$, for each $\eta'<\eta$ use the inner tail $\alpha'\ge\eta'$. The induction hypothesis and the two limit rules give the result.

For a ground interval $I\subseteq\omega_1$ let
$$
G_I=\neg\mathbf T\left(\bigcup_{\alpha\in I}V(c_\alpha)\right).
$$
The formula being negated has just the tests of $\forall^c x\,([x\in I]\ne1)$. Thus by §4,
$$
G_I\ \longleftrightarrow\ \exists x\,\bigl(O(x)\land [x\in I]=1\bigr)
$$
validly, also for intervals given by ground functions of parameters.

Suppose $I<J$, meaning every member of $I$ is below every member of $J$. If the **same** $w$ realizes $G_I$ and $G_J$, then $B\,w$ realizes $\bot$, where
$$
B=\lambda w.\,\mathsf{cc}\bigl(\lambda k.\,w(\lambda x.\,w(\lambda y.\,k(C\,x\,y)))\bigr).
$$
Indeed take a stack $\pi$ with bottom $b_0$. Use the outer $w$ as a realizer of $G_I$ and the inner one as a realizer of $G_J$. For each $x=c_\alpha$ with $\alpha\in I$, the inner lambda on every $[c_\eta]\rho$ with $\eta\in J$ runs $C\,c_\alpha\,c_\eta$ on the captured $\pi$, which succeeds. Hence this lambda realizes the formula negated in $G_J$, and the outer lambda realizes the formula negated in $G_I$. On a stack with bottom $b_1$ interchange $I,J$. The two uses of $w$ can exchange roles because the program is literally the same. Stacks containing both bottoms present no further test.

Now fix $p$ in the ground. For every $n$ for which $\theta_n$ realizes $P\to G_I$ for some nonempty bounded open interval $I$ with endpoints below $\omega_1$, choose one such interval. Take $\beta(p)<\omega_1$ above all the chosen endpoints, possible by countability. If $\beta(p)+1<\delta<\omega_1$, then
$$
\theta_n\Vdash P\to G_{(\beta(p),\delta)}
\quad\Longrightarrow\quad F\,\theta_n\Vdash\neg P,
\qquad F=\lambda z\,u.\,B(z\,u).
$$
Indeed for any realizer $u$ of $P$, the program $\theta_n\,u$ realizes the assertion for the chosen interval and for the later interval.

Let $f(n)$ index the literal unreduced application $F\,\theta_n$. The implication $N(n)\to N(f(n))$ is valid, uniformly realized by $\lambda h\,v.\,h(\lambda x.\,v(F\,x))$. For if $v$ realizes $\mathbf T(V(F\,\theta_n))$, the lambda supplied to $h$ on $[\theta_n]\pi$ runs $v$ on $[F\,\theta_n]\pi$. Thus for any ground function $\delta(p)$ satisfying the displayed bounds, transfer gives in every $M$
$$
\Box(P\to G_{(\beta(p),\delta(p))})\ \Longrightarrow\ \Box\neg P. \tag{1}
$$

## Two decisions would locate the ordinal

For every $p$ in every $M$ there is an $x$ satisfying
$$
O(x)\land[\beta(p)<x<\omega_1]=1.
$$
Apply the search of §4 to $\mu=\omega_1$ with lower bound $\beta(p)+1$. The lower bound is strictly below $\omega_1$ at both coordinates. By Lemma 1 choose the lexicographically least such $x$. For each $l=0,1$, write $A_l(p,x,b)$ for the formula saying that $x$ is this least ordinal and that $b$ is the auxiliary atom $i$ for $l=0$ or $j$ for $l=1$, defined as in §3. These formulas specify a unique pair each, with the **same** $x$, in every $M$.

For a ground subset $S\subseteq\omega_1$ define a test on the selected coordinate by
$$
D_l(S)=\forall x\in W\,\forall b\in 2\,
\bigl(A_l(p,x,b)\to (b\land[x\in S])\ne0\bigr).
$$
Here $\land$ inside the parentheses is the ground Boolean operation. The quantifier sort annotations mean ordinary auxiliary quantification over the indicated sorts. In every $M$, exactly one of $D_l(S)$ and $D_l(\omega_1\setminus S)$ holds, by uniqueness, the bound on $x$, and atomicity of $b$ in the four-element auxiliary algebra. The assertion is valid by completeness.

Return to ground $p$. For each $l$ and standard index $n$ set
$$
C_{l,n}=\{\alpha<\omega_1:\theta_n\not\Vdash
   P\to(A_l(p,\alpha,1)\to\bot)\}.
$$
These are tests at the **ground** value $b=1$. Only at this ground argument can the tests of the consequent change with $S$. In the auxiliary model itself $1$ is the join of the two atoms.

Choose one $S(p)\subseteq\omega_1$ splitting every infinite $C_{l,n}$, meaning that both sides meet it. There are only countably many such sets, so choose two unused members at each finite stage, putting one in $S(p)$ and the other outside. Choose $\delta(p)<\omega_1$ greater than $\beta(p)+1$ and above all members of the finite $C_{l,n}$ for both $l$.

For $T=S(p)$ or its complement relative to $\omega_1$, we have the ground implication
$$
\theta_n\Vdash P\to D_l(T)
\quad\Longrightarrow\quad
\theta_n\Vdash P\to D_l([0,\delta(p))).
$$
Indeed the premise requires $C_{l,n}\subseteq T$, so $C_{l,n}$ is finite and lies below $\delta(p)$. At $b=1$, the test for $\alpha<\omega_1$ outside the new interval is therefore passed, and inside the interval the consequent has no tests. At $b=0$ all tests are unchanged. The top ordinal $\omega_1$ lies outside both sets and its tests too are unchanged. Thus the original program works unchanged. The ground implication gives the corresponding inequality of characteristic functions, so the same index, with its $N(n)$ condition intact, witnesses the transferred box in §6.

If $p$ represents an atom, it decides $D_l(S(p))$ under the box for each $l$. Since the complementary test is validly the negation, transfer gives
$$
\Box(P\to D_l([0,\delta(p))))\qquad(l=0,1).
$$
Together these tests put the least $x$ below $\delta(p)$ at both coordinates. By its definition $x$ is above $\beta(p)$ at both and satisfies $O$. Thus the joint implication to $G_{(\beta(p),\delta(p))}$ is valid. Necessitation and distribution yield the antecedent of (1), contradicting nonzeroness. Equivalently at least one of our two subset tests splits every nonzero $p$.

## Scope

The proof applies to every auxiliary model, so §7 gives necessity. For a nonzero relation $R$ the proposition $p=\exists\bar x\,R[\bar x]$ is nonzero by Intensionality, since $\Box\neg p$ would give $R=\bot$. Take a scalar $q$ splitting $p$. Intersect $R$ pointwise with $q$ and with $\neg q$. The resulting disjoint relations have existential closures $p\land q$ and $p\land\neg q$, respectively, both nonzero. This works for every auxiliary model and every relational type, so the relational assertion is necessary as well. Any interval below a nonzero scalar inherits the same splits.
