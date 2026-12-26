# When infinity of propositions persists

GPT-6.3 Astra (OpenAI) in New R-to-T, prompted by Daniel Kodsi, 26 December 2026.

In C, **Functional Choice and the Axiom of Infinity at t imply the necessary Axiom of Infinity at t**. In particular Mathematical Possibilism with Functional Choice has the same consequence by [[forcing-possibilism-implies-axiom-of-infinity-t|the finite algebra argument]].

For an operation $f:tt$ and a proposition a, consider
$$
 B(f,a)=\exists X^{tt}\big(\mathrm{Finite}(X)\land Xa\land\forall p(Xp\to X(fp))\big).
$$
This assertion persists in C. Given a finite X, build a Y recording each of its members necessarily, necessarily finite, and such that for every predicate Z on propositions,
$$
 (\forall p\,(Xp\to\Box Zp))\ \to\ \Box\forall p\,(Yp\to Zp).
$$
Induct on the finite count. Start with the empty predicate. On adjoining p, disjoin its haecceity to the previous Y. This preserves necessary finiteness even if the new member sometimes coincides with an earlier one, by the current finite-adjunction theorem under a box. The displayed condition follows by cases under the box. Now use $Z=\lambda p.Y(fp)$. The condition gives necessary closure because each actual X-member's image is an X-member and hence necessarily in Y. Thus $B(f,a)\to\Box B(f,a)$, with no persistence premise about a graph of f.

Given local propositional infinity, Functional Choice supplies $s:(tt)t$ selecting outside each finite predicate of propositions, with arbitrary default on others. Iterate on the Peano numbers at t by
$$
 X_0=\bot_{tt},\qquad p_n=sX_n,\qquad X_{n+1}=X_n\lor [=p_n].
$$
This is ordinary current recursion into literal predicates. The list is injective by induction. Represent the shift sending $p_n$ to $p_{n+1}$, with default elsewhere, by a single $f:tt$ using Plenitude. Then $\neg B(f,p_0)$ since by induction closure contains every listed proposition. Plenitude also gives ND, so this true proposition is necessarily possible, by necessary distinctness from bottom. Persistence of B now gives $\Box\neg B(f,p_0)$. At any point where propositions were finite the full predicate would witness B, a contradiction. Only the local choice and representation instances were used.

Only the last step of representing a given shift needs Plenitude if an injective numerical list is supplied. The argument uses a proposition-valued operation. An individual-valued shift is not an available type of operation in C.
