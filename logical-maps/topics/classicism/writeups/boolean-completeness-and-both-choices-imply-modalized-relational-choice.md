# Maximal partial selections

Under Boolean Completeness, **Modal Well-Ordering is equivalent to Relational Choice together with Intensional Choice**. For the converse to the familiar implications, it suffices to prove Modalized Relational Choice. Indeed it yields necessary Relational Choice, hence [necessary Transversal Choice](boolean-completeness-and-necessary-relational-choice-imply-necessary-transversal-choice.html) and necessary Well-Ordering. Intensional Choice now selects a well-order at every point, as in Dorr’s argument.

Fix a necessarily serial $R^{\sigma\tau t}$. Order its necessarily single-valued subrelations by necessary inclusion. For the whole-type formulation of Zorn put all other relations together strictly below these. Boolean Completeness and Relational Choice give Actuality, hence Transversal, then Transversal Choice and Zorn.

The join $J$ of the valid members of a chain lies below $R$. Write $((\Gamma T)x)y$ for $\forall z\,((Tx)z\to z=y)$. For any two valid members $S,T$ we have $S\le\Gamma T$ by comparability. Thus $J\le\Gamma T$, equivalently $T\le\Gamma J$. Taking the join again gives $J\le\Gamma J$, as required. This uses only leastness. The empty join is bottom.

Take a maximal member $M$. If an input is possibly missed, $Py=\exists x\,((Rx)y\land\neg\exists z\,(Mx)z)$ is possibly inhabited. It suffices to find a possibly inhabited $Q\le P$ with necessarily at most one instance. Add all pairs satisfying $(Rx)y\land\neg\exists z\,(Mx)z\land Qy$. This preserves single-valuedness and strictly extends $M$.

Intensional Choice supplies $Q$. Select a predicate which, if $P$ is inhabited, has exactly one instance, belonging to $P$. Such a predicate always exists by singleton abstraction, with the empty predicate as fallback. Take the selected predicate's instances where $P$ is inhabited and none elsewhere. Alternatively take a self-atom below $P$. Wherever instantiated it is an atom, so intersecting it with identity to one instance proves uniqueness. Relational BF also suffices by applying it to singleton predicates.

OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 30 December 2026.
