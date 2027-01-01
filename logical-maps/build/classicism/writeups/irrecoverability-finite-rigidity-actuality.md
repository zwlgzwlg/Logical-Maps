# Irrecoverability and a weak copy of the truths

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 1 January 2027.

**Theorem.** The following three local assumptions imply Actuality.

1. Irrecoverability.
2. Some weakly inextensible property \(F^{tt}\) of propositions satisfies \(\forall q(Fq\leftrightarrow q)\) here.
3. For any true proposition p, if the interval \(\{y:y\le p\}\) is rigid, it is finite.

Thus Weakly Inextensible Comprehension and Finite Rigidity need only the indicated instances. In particular **Irrecoverability can replace the two-hat premise in the finiteness implication** of [the earlier proof](guarded-persistent-tests.html). Actuality implies Vicinity, and [Vicinity and Finite Rigidity imply Finite Inextensibility](vicinity-and-finite-rigidity-imply-finite-inextensibility.html). This is a different sufficient hypothesis. No ordering of the modal hypotheses is assumed.

**Proof.** Suppose otherwise. Let \(p\) be the conjunction of failure of Actuality, weak inextensibility of this F, \(\forall q(Fq\leftrightarrow q)\), and the assertion in (3), universally quantified over propositions. Apply Irrecoverability to this single truth. Work from now on at the resulting possible point, where p holds and every truth q there satisfies
\[
                    \Box(\neg p\to\Box(p\to\Diamond q)).
\]
All four conjuncts of p are available here, with the same F. Put \(b=\Diamond(\neg p\land\Diamond p)\).

**If b holds**, it witnesses Vicinity. Indeed, any occurrence of b leads through a loss of p to its recovery, where q is possible. Transitivity gives \(b\le\Diamond q\) for each truth q here. Use Sun's argument. For each true q and each current F-member y, \(q\land y\) is true, so \(b\le\Diamond(q\land y)\). Weak inextensibility yields
\[
                 \Box\forall y\,((b\land Fy)\to\Diamond(q\land y)).
\]
At \(y=\neg q\) this excludes \(b\land F(\neg q)\). Thus the single truth \(b\land p\) entails every true q, contradicting p.

**If b fails**, we have \(\Box(\Diamond p\to p)\). Consider the whole interval \(K(y)\equiv y\le p\), where \(\le\) denotes necessary implication. It is persistent by 4. It is also inextensible. To see this, work at any subsequent point, including the present one.

* Where p fails it stays impossible, so K is permanently the singleton of bottom.
* Where p holds, F is again weakly inextensible and again has precisely the truths as its members. Suppose T necessarily accepts each local member of K. Both \(p\land y\) and \(p\land\neg y\) lie in K for every current y. Apply weak inextensibility of F to the test
\[
                   y\longmapsto T(p\land y)\land T(p\land\neg y).
\]
  At any further point where p holds, for each local \(z\le p\) either \(Fz\) or \(F(\neg z)\) holds. The test gives \(T(p\land z)\) in either case, hence \(Tz\). Where p fails, z is bottom and already necessarily accepted. This proves \(K\le T\).

Thus K is rigid. At the chosen point it is finite by p. The true members have a common true lower bound by finite induction. Every true q has \(p\land q\) among those members, so the bound entails q. This again contradicts p. \(\square\)

The [earlier interval argument](finite-interval-from-two-hats.html) produced a weakly rigid interval and used Finite Weak Rigidity. Here the truth p carries the two facts about F to **every** point where the interval can be nontrivial. That gives full rigidity. Neither necessary comprehension nor necessary finiteness is invoked.
