# Drops between atoms

Assume necessary Finite Rigidity. Write $E$ for Potential Infinity at **any**
fixed type $\sigma$. We show that $E$ implies Possible Infinity at $t$.
The map uses $\sigma=t$. Suppose $E$ is true but propositions are finite at
every accessible point. We will order some of the present atoms. They can
split later.

## Drops in the size of the proposition field

Count at $t$, write $U$ for the universal property of propositions, $T(n)$
for $nU$, $R(n)$ for $\exists X.\,nX$ and $S$ for successor. Number
variables range over the Frege numbers. Put
$$
D(p)=\exists n\, (R(Sn)\land\Diamond(p\land T(n))).
$$
In other words, there are at least $n+1$ propositions here and there
could be exactly $n$ where $p$ holds.

Use the [bounded initial segments](witnessed-possibility-and-no-pure-contingency-imply-necessary-axiom-of-infinity-t.html)
$C_n(k)$ of §1. This means that $k$ is realized but $n$ does not fit $k$.
A number fits another if it counts a subproperty of a property counted by
the other. The recursions
$$
C_0(k)\leftrightarrow\bot,\qquad
C_{Sn}(k)\leftrightarrow C_n(k)\lor(k=n\land R(n))
$$
hold necessarily. When $R(n)$, $C_n$ is weakly inextensible. Indeed induct
on $n$ with $R(n)$ as antecedent. At the step the old segment is covered
by induction since $R(Sn)$ gives $R(n)$, and the one extra possible
member $n$ is present now and covered by its own necessary test.

Two facts about [[finite-cardinality-arithmetic|finite counts]] will be useful.

* $T(n)$ and $R(Sk)$ give $C_n(k)$. Removing one instance gives a proper
  subproperty of $U$ counted by $k$. No subproperty of any such proper
  subproperty can have count $n$. Indeed a $k$-counted property with an
  $n$-counted part would have to be $U$, since that part must already be
  $U$, whereas $k$ counts a proper part.
* $R(n)$ and $C_n(k)$ give $R(Sk)$. A property counted by $k$ must omit
  some proposition, since otherwise it would contain a property of size
  $n$. Adjoin an omitted proposition.

**No possible $p$ entails $D(p)$.** Suppose $p\le D(p)$ and go to an
occurrence of $p$. Induct there on $n$ to prove
$$
\Box\forall k\, (C_n(k)\to\Box\neg(p\land T(k))).
$$
At zero this is empty. In the successor step the only new candidate is
$n$. At any occurrence of $p\land T(n)$ the entailment gives $D(p)$,
hence a $k$ with $R(Sk)$ and a further occurrence of $p\land T(k)$.
The first fact gives $C_n(k)$ at that intermediate point, contradicting
the induction hypothesis. This proves the step by 4. Now take $n$
counting $U$ at the initial $p$ occurrence. Its own drop contradicts
the displayed conclusion by the same first fact.

**If $p\le D(q)$, then $D(p)\le D(q)$.** Wherever $D(p)$ holds, take a
witness $n$. At the $p$ occurrence of size $n$ there is a $k$ with
$R(Sk)$ and $\Diamond(q\land T(k))$. Hence $C_n(k)$ there. Back at the
starting point $R(n)$ holds. If every present member $k$ of $C_n$
satisfied $\Box\neg(q\land T(k))$, weak inextensibility applied to that
boxed test and 4 would give the same test at the $p$ occurrence for
every local member. Thus some present $k$ in $C_n$ satisfies
$\Diamond(q\land T(k))$. The second fact gives $R(Sk)$ here, proving
$D(q)$. This step allows the intermediate witness to be a new number.

## Ordering the original atoms

Among the original propositions take the atoms below $E$. They form a
nonempty finite field. Put $p$ above $q$ when $p\le D(q)$. The two
observations make this order strict and transitive. By
[[finite-subrelations-and-minimal-instances|finite minimization]] take an
atom $q$ with none above it. Then $E\land D(q)=\bot$, since otherwise an
original atom below that meet would be above $q$.

At a $q$ occurrence let $n$ count $U$ and let $a$ be the meet of the
truths, a true atom by finite induction. Then $a\le q\land T(n)$.
Wherever $\Diamond a$, $E$ holds by [[potential-infinity-forms]], since
$a\le E$. Realizing $Sn$ there would give $D(q)$, impossible. Thus
$$
\Box(\Diamond a\to\neg R(Sn)).
$$

Now apply the last two sections of
[[necessary-finite-rigidity-and-potential-infinity-e-imply-potential-infinity-t|Splitting on returns]]
with $r=n$. Their only use of the earlier count bound is to rule out
$R(Sn)$ where $\Diamond a$. The rigid representative of all propositions
keeps count $n$ in that region, so must stay full. Hence every atom below
$\Diamond a$ is a self-atom. The two-hat comparison there gives Inextensible
Comprehension at the $q$ occurrence. Finite Rigidity holds there by
hypothesis, so [[inextensible-comprehension-and-finite-rigidity-imply-finitude|Finitude]]
holds there. But $E$ gives an injective successor missing zero on the
$\sigma$-numbers, impossible on a subfield of the finite type $(\sigma t)t$.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 26 December 2026.
