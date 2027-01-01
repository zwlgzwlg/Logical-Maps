# When all finite counts remain realized

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

In C assume ND at t and the Axiom of Infinity at t. The latter is necessary if the Frege numbers at t are weakly inextensible here. In particular **any one** of Countable Boolean Completeness at relational types, Arithmetic Necessitism and Analytic Necessitism suffices.

Write $N$ for the Frege numbers at t, $R(n)$ for $\exists X^{tt}\,nX$. Every number is realized here by induction, since there is always one more proposition outside a finite field. Moreover
$$
 \forall n\in N\ \forall X\big(nX\to\exists Y(\Box nY\land
  \forall p(Xp\to\Box Yp)\land\forall p(\neg Xp\to\Box\neg Yp))\big).
$$
Induct on $n$. Use the empty property at zero. Remove one instance $a$ at the successor step and apply induction to the remainder. Its copy necessarily excludes $a$, so adjoining the haecceity of $a$ gives necessarily the successor count, by the definition of successor. Every present nonmember stays distinct from $a$ by ND, giving the final conjunct. No joint selection of the copies is needed.

Thus each present number necessarily satisfies $R$. Weak inextensibility gives $\Box\forall n(Nn\to R(n))$, excluding a finite proposition field by considering the successor of its count. Here use the ordinary finite counting facts under the Peano condition. That condition holds necessarily. It holds here by infinity, is necessarily possible by ND at t (any true proposition is necessarily distinct from bottom), and possibility implies the condition by [Goodsell’s Lemma 5](countable-boolean-completeness-implies-necessity-of-arithmetic.html).

* Arithmetic Necessitism now gives the required weak inextensibility directly.
* With Countable Boolean Completeness take the join $P$ of the haecceities of present numbers, indexed injectively by the numbers themselves. Each present $n$ necessarily passes $P$, hence also necessarily passes $\lambda x.P(Sx)$ since $Sn$ is present. Thus this last property bounds every haecceity and therefore $P$. Necessarily $P$ is inductive, so necessarily it contains all numbers. It lies below every test necessarily accepting each present number, as required.
* Under Analytic Necessitism suppose a finite proposition field possible. There a true atom is obtained by meeting all the truths, giving Transversal. Thus Transversal is possible. The [matching argument](analytic-necessitism-and-transversal-imply-arithmetic-necessitism.html), final paragraph, now gives Arithmetic Necessitism at t and the contradiction above.
