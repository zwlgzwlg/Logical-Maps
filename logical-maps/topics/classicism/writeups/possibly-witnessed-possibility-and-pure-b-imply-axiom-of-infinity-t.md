# Possibly Witnessed Possibility and Pure B imply the Axiom of Infinity at $t$

Suppose $F$, the pure sentence saying that the propositions are finite.
The argument allows infinitely many propositions later. We find a pure
sentence $p$ which is possible and for which a certain drop to $p$
becomes permanently impossible. Two requests on a single signature
constant will force that drop here.

## The last available alternation layer

Count at $t$ and use the notation of §§1–4 of
[[witnessed-possibility-and-no-pure-contingency-imply-necessary-axiom-of-infinity-t|the alternation proof]].
Thus $R(n)$ says that $n$ is realized and $C_n(k)$ says that $k$ is
realized but $n$ does not fit $k$. Restrict all number variables to
Frege numbers. With $n$ realized, the pair $z$ obtained by iterating
$f_x$ from $(\neg x,x)$ for $n$ steps is unique. Test for a nonzero
exact layer of bit $i$ by
$$
H^i_n(x)=\exists z\,(O_x(n,z)\land\Diamond(z_i\land\neg f_x(z)_i)).
$$
The quantifier choosing the pair is **outside** the diamond. Put
$$
P(n)=R(n)\land\exists x\,(H^0_n(x)\lor H^1_n(x)),\qquad
J(n)=F\land P(n)\land\neg P(Sn).
$$
Top gives $P(0)$. By §3(5), $P(n)$ implies $R(Sn)$, so $P(n)$ fails if
$n$ counts the whole field. Induction on $n$ shows that $\neg P(n)$
implies $\exists m\,(P(m)\land\neg P(Sm))$. Thus every $F$ point has a
$J$-number.

There is only one. With $h$ realized, every $k$ in $C_h$ fits $h$ strictly,
by induction using $C_{Sn}=C_n\cup\{n\}$ when $Sn$ is realized. Indeed any
property of size $n$ can then be enlarged by one point, since it cannot
already be universal. Thus any two realized numbers compare. If $k$ fits
$h$ strictly, then $Sk$ fits $h$ by adjunction. By §3(4), $P(h)$ implies
$P(Sk)$ in that case.

Define
$$
D(p)=\exists h\,\bigl(J(h)\land\exists k\,(C_h(k)\land\Diamond(p\land J(k)))\bigr).
$$
This operation is monotone under entailment and always entails $F$.
No possible $p$ entails $D(p)$. For if $p\le D(p)$, go to a $p$ occurrence
and induct on $n$ to prove
$$
\Box\forall k\,(C_n(k)\to\Box\neg(p\land J(k))).
$$
The zero case is empty. At the successor step only $n$ is new. At any
occurrence of $p\land J(n)$, the drop and uniqueness give a $k$ in $C_n$
and a further occurrence of $p\land J(k)$, contrary to the hypothesis.
This proves the induction by 4. At the initial occurrence take $n$ to
be its $J$-number. Its own drop is now impossible.

## A pure description of the last iterate

Let $I(x)$ say that $x$ belongs to every property of propositions
containing $F$ and closed under $D$. The following facts hold at any
point for its local iterates.

* Every iterate entails $F$, and every iterate is $F$ or $D(z)$ for an
  iterate $z$. Each of these tests is inductive.
* $I(x)$ implies $\Box I(x)$ by induction using the necessitated base
  and closure theorems. Both $D$ and $F$ are given by fixed pure formulas.
* Each iterate $x$ satisfies $D(x)\le x$, by monotonicity starting at $F$.
* For iterates $x,y$, either $x\le y$ or $y\le D(x)$. Induct on $x$ with
  $y$ universally quantified. For $x=F$ use the first fact. In the step
  to $D(x)$, either $y=F$ or $y=D(z)$, when the result follows by applying
  monotonicity to the alternative for $x,z$.

The iterates therefore form a chain. Here it is finite. Among those $x$
with $\Diamond\Box\Diamond x$ choose the least $r$. The iterate $F$
qualifies by Pure B. Since $D(r)$ is strictly below $r$, we have
$\neg\Diamond\Box\Diamond D(r)$. Starting at a point with $\Box\Diamond r$,
go on to one with $\Box\neg D(r)$. Throughout its future $r$ is a nonzero
iterate with zero successor. By the last fact it is below every nonzero
iterate and is the unique such iterate with zero successor, even among
new iterates. Hence the pure sentence
$$
p=\exists x\,(I(x)\land x\land\neg\Diamond D(x))
$$
agrees with $r$ throughout this region. Thus $p$ is possible here, but
$D(p)$ is impossible throughout the region.

## Forcing a drop

Fix the present $h$ with $J(h)$. Suppose $\neg D(p)$. Every present
$k$ in $C_h$ satisfies $\Box\neg(p\land J(k))$. The segment $C_h$ is
weakly inextensible by §1 since $R(h)$. Apply it to this boxed test,
using 4. Wherever $p$ and $J(m)$ hold, $h$ fits $m$ and is therefore
realized there, even if $m$ is new.

For each $i=0,1$ request the matrix in $x$
$$
p\land\exists m\,(J(m)\land H^i_m(x)).
$$
For a non-nullary relational slot take its universal closure in place
of $x$. Each proposition is the universal closure of a constant relation.
Both requests have possible witnesses since $p$ is possible, entails $F$,
and complementation exchanges the layers. Thus Possibly Witnessed
Possibility gives both possibilities with the same proposition $c$ supplied
by one relational signature constant.

Use the request whose bit $i$ is opposite to the truth value of $c$ here.
At its witness $h$ fits $m$. By §3(4) the nonzero $i$-layer at $m$
entails both $A_h^i(c)$ and $\Diamond E_h(c)$. Indeed it entails the
bit $i$ and $L_m(c)$, and $L_m(c)\le L_h(c)$. The pair at $h$ agrees
with the pair computed here by §2. Consequently $\Diamond A_h^i(c)$ and
$\Diamond E_h(c)$ hold here by 4. The first gives $L_{h+1}(c)$ by the
recurrence and the present bit $1-i$. The second supplies some $d$ with
$\Diamond E_h^d(c)$. The recolouring of §4 gives $P(Sh)$, contrary to $J(h)$.

Thus $D(p)$ holds here. This is a pure sentence, so Pure B makes it
necessarily possible, contradicting the selected region. Neither $h$ nor
$r$ is a parameter of the witness requests.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 26 December 2026.
