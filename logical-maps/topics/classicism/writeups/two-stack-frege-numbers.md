# The Frege numbers fail weak inextensibility in Fitelson’s models

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.

Section numbers without “of this note” refer to [Realizability with two stack bottoms](realizability-two-stack-bottoms.html), by Branden Fitelson with Claude Opus 5.6 (Anthropic) and GPT-6.3 Astra (OpenAI). The argument uses the necessary infinity result in section 12 there.

**Claim.** For every type $\sigma$, every auxiliary model $M$ in §2 yields a model of C satisfying
$$
 \Box I^*_\sigma\quad\land\quad
 \exists X^{\nu t}
 \left[
 \big(\forall m^\nu\,(\mathbb N_\sigma m\to\Box Xm)\big)
 \land\neg\Box\forall m^\nu\,(\mathbb N_\sigma m\to Xm)
 \right],
 \qquad \nu=(\sigma t)t .
$$
The whole display holds necessarily, instance by instance. This refutes [[arithmetic-necessitism]]. The same model satisfies [[necessity-of-arithmetic]], which concerns the truth values of sentences.

## 1. An auxiliary copy of arithmetic

Use the §2 abbreviations $x=y:=\neg(x\ne y)$, and $V(u)=\{[u]\pi:\pi\in\Pi\}$ from §4. Let
$$
 \chi_0=\lambda s\,z.z,\qquad S=\lambda n\,s\,z.s(n\,s\,z),
 \qquad \chi_{n+1}=S\,\chi_n.
$$
The last clause is syntactic application, without reduction. Each $\chi_n$ is standard. In the auxiliary language put $J(n)=\neg\mathbf T(V(\chi_n))$ on $D(\omega)$, using the indicated ground function into $\mathcal P(\Pi)$.

* $J(0)$ is valid via $\lambda k.k\,\chi_0$. The analogous term realizes $J(n)$ for each fixed ground $n$.
* $J(n)\to J(n+1)$ is valid via $\lambda v\,w.v(\lambda x.w(S\,x))$. The argument supplied to $v$ on a stack $[\chi_n]\pi$ runs $w$ on $[\chi_{n+1}]\pi$.
* For any auxiliary formula $B$, induction
  $$
   B(0)\to \big(\forall n(B(n)\to B(n+1))\to
          \forall n(J(n)\to B(n))\big)
  $$
  is valid via $\lambda z\,s\,v.\mathsf{cc}(\lambda k.v(\lambda x.k(x\,s\,z)))$. Given the first two realizers, $\chi_n\,s\,z$ realizes $B(n)$ by ordinary ground induction. At any test $\pi$ of $B(n)$, the argument supplied to $v$ on each stack $[\chi_n]\rho$ therefore succeeds by restoring $\pi$.

All of this holds with parameters. Thus $J$ is the least definable inductive domain in $M$, with successor the ground successor, injective and missing zero by §3. In particular this conclusion covers induction with a step restricted to $J$, by intersecting the proposed inductive field with $J$.

## 2. A bit test for which there is no standard uniform proof

For a ground function $f:\omega\to 2$ let
$$
 B_j(n)=(f(n)=j),\quad
 D_f(n)=\neg B_0(n)\to(\neg B_1(n)\to\bot),\quad
 A_f=\forall n\,(J(n)\to D_f(n)).
$$
Here $A_f$ is a closed auxiliary sentence using the ground function symbol for $f$. The displayed encoding of disjunction fixes the exact tests.

**Each standard program realizes $A_f$ for at most one $f$.** For $l,j\in\{0,1\}$ let $b_l$ be the bare stack bottom and let
$$
 U_j^l=\lambda x.k_{b_l}\big(x(k_{b_l}h_j)\big).
$$
If $f(n)=l$ in the ground, then $U_j^l\Vdash\neg B_j(n)$ for both $j$. Given $x\Vdash B_j(n)$, the program runs $x$ on $[k_{b_l}h_j]b_l$, independently of the original test tail. When $j=l$, $k_{b_l}h_j$ realizes bottom since it always restores $h_j$ on $b_l$, as required for the false disequality. When $j\ne l$, the disequality has no tests. Both ways the supplied argument realizes $f(n)\ne j$, as required for $x$.

If the same standard $t$ realized $A_f$ and $A_{f'}$ with $f(n)=0$ and $f'(n)=1$, both processes
$$
 t\star[\lambda k.k\,\chi_n,\ U_0^l,\ U_1^l]\,b_l
 \quad(l=0,1)
$$
would succeed. They differ exactly by replacing each $b_0$ with $b_1$, including in saved stacks. Neither uses any tokens or testers. This contradicts §1.

Choose a ground $f$ missed by all countably many standard programs. In the ground $[\theta_n\Vdash A_f]=0$ identically. This equation holds for **all** $n\in D(\omega)$ in every $M$ by §2, so (1) of §6 gives $\neg\Box A_f$ in every $M$. By completeness for validity and necessitation, $\Box\neg\Box A_f$ also holds in every $M$. This step uses a fixed ground $f$ and does not require a standard enumeration of $M$'s numbers.

## 3. A condition holding necessarily at every present index

Take an atom $i\in D(2)$ as a parameter. For a variable $a\in D(2)$ write
$$
 C(a,n)=(f(n)=0\lor f(n)=1\lor f(n)=a\lor f(n)=\bar a),
 \qquad B(a)=\forall n\,(J(n)\to C(a,n)).
$$
Every $n\in D(\omega)$ satisfies $\Box C(i,n)$ in $M$, because $D(2)=\{0,1,i,\bar i\}$ and each particular true identity is necessary by substitution in the valid $\Box(x=x)$. The parameter $i$ stays free in these modal tests. It is never replaced inside a box by a definition selecting an atom anew.

But $\neg\Box B(i)$. To see this, $\Diamond(i=0)$ holds by §6. In the ground
$$
 [\theta_n\Vdash\neg(x=0)]\le [x\ne 0]
$$
since no standard program realizes the negation of the valid ground equality $0=0$. Transfer to $x=i$, where the right side is $i<1$. Counting excludes $\Box\neg(i=0)$. Now $a=0$ implies $\Box(a=0)$, and $(a=0)\land B(a)\to A_f$ is valid by Boolean complementation and classical logic. So $\Box B(i)$ would imply $\Diamond\Box A_f$, contradicting §2 of this note.

## 4. A correspondence that survives the box

Fix $\sigma$. Use the map’s [Frege definitions](../index.html#background/arithmetic). Write $z,s$ for the §7 ground interpretations of the zero and successor terms at $\nu=(\sigma t)t$. Let $N(m)$ be the auxiliary truth clause for $\mathbb N_\sigma m$ on admissible representatives. Section 12 gives necessary Axiom of Infinity at $\sigma$, hence $\Box I^*_\sigma$ by the [injective successor lemma](../index.html#background/arithmetic). In particular, at every $M$ the current quotient numbers are a Peano system.

In the auxiliary language let $F(m,n)$ be the least relation on admissible representatives at $\nu$ and $D(\omega)$ that contains $(z,0)$, is closed under $m\approx m'$ on the first argument, and is closed under $(m,n)\mapsto(s(m),n+1)$. Use §2 quantification over all definable relations. Thus the formula defining $F$ is the same for every $M$. Section 7 Lemma 3 gives admissibility and congruence for $z,s$.

In every $M$ this pairs exactly the Frege numbers modulo $\approx$ with $J$, bijectively. Indeed both projections lie in the indicated number fields by minimality. The projections exhaust them by induction, using §7 naming for invariant definable predicates on the Frege side and §1 of this note on the $J$ side. The relation equals the saturated zero pair together with the saturated paired successors of its own members, since that union is a closed relation in the definition. Induction gives uniqueness on both sides by injectivity and zero separation. For example a second partner of a successor must arise from a partner of its predecessor by this decomposition. All these claims concern definable formulas, hence are valid by §2.

**Persistence.** $F(m,n)\to\Box F(m,n)$. In each $M$ the definable relation
$$
 (m\approx m)\land\Box F(m,n)
$$
contains the zero pair by necessitation of the valid base clause. It is closed under paired successor by necessitation of the valid step clause and K. It is saturated by necessitating the valid saturation law and using $m\approx m'\to\Box(m\approx m')$ from §7. Hence it contains $F$. The defining clauses of this particular correspondence allow the inference.

## 5. Failure at the exact type

Apply §7 naming to the invariant property
$$
 G(a,m)=\forall n\,(F(m,n)\to C(a,n)).
$$
Write $X_a^{\nu t}$ for its name. Its raw representative is a ground function of $a$, and the truth clause on admissible $m$ is validly equivalent to $G(a,m)$.

For each current Frege number $m$ take its partner $n$. We have $\Box F(m,n)$ by persistence and $\Box C(i,n)$ by §3 of this note. By necessitating the valid functionality law, these imply $\Box G(i,m)$. Admissibility of $m$ is necessary, so the naming law and §7 yield $\Box X_i m$.

Conversely the auxiliary translation of $\forall m\,(\mathbb N_\sigma m\to X_a m)$ implies $B(a)$ validly, since every $J$-index has a Frege partner. Its necessity at $a=i$ would imply $\Box B(i)$, impossible. This is precisely the failure of weak inextensibility, one test $X_i$ on the actual Frege numbers, regardless of the presentation of their elements.

By [the rigidity definitions](../index.html#background/rigidity), rigidity entails current weak inextensibility. The antecedent $\Box I^*_\sigma$ holds, and the consequent of Arithmetic Necessitism fails. This works for every auxiliary $M$, so the closed failure at each fixed $\sigma$ holds necessarily by §7.
