# Moving analysis through one propositional atom

The map records Bacon's proof from Atomicity and necessary Rigid Comprehension. Here the extra comprehension or completeness premise is only local.

* Atomicity at relational types and Countable Boolean Completeness at relational types give Necessity of Analysis.
* For Necessity of Second-Order Analysis use Atomicity at relational types with either Boolean Completeness at relational types or Weak Rigid Comprehension.

Use the map's [[arithmetic|arithmetic background]] on analysis and weakly inextensible numbers, Lemmas 2–5 of [the arithmetic proof from Countable Boolean Completeness](countable-boolean-completeness-implies-necessity-of-arithmetic.html) and the persistence of sum and product in [the C5 proof of Necessity of Arithmetic](c5-implies-necessity-of-arithmetic.html). Fix the structure type σ. Put N equal to the Frege numbers for σ and ν equal to their underlying type. If there is no possible real structure at σ we are done. Otherwise Potential Infinity holds at the source. The same is true at every visit with a real structure. There the σ domain admits an injection into itself missing zero by shifting its number part, so the local Axiom of Infinity holds.

## Comparison language

Use the usual interpretation with numbers N and reals arbitrary predicates of type νt read only on N, identifying those agreeing there. In second-order analysis take the further relation variables on the indicated tuples of numbers and predicates, requiring invariance under agreement of predicates on N on these tuples. These are ordinary typed translations with a restriction on quantification, no quotient sorts. Where a real structure exists its number part matches N by the least relation matching zero and successors, a bijection by the two inductions. This preserves sum and product by recursion. Each real matches precisely one extension on N, by the structure axioms and abstraction in both directions. Higher relations transfer simply by existentially matching tuples in either direction. Invariance ensures exact recovery on the sorted tuples. Thus this interpretation gives the required verdict at that visit.

Let p be any propositional atom entailing existence of such a structure. Write “on p” for necessary implication from p. A proposition possible together with p holds on p. All source numbers remain numbers and distinct ones stay distinct on p by the arithmetic lemmas. Correct operation values persist, hence incorrect ones remain incorrect on p. The numbers are weakly inextensible by the background lemma. In particular, if on some part of p a number passes any given test with source parameters, some source number passes it on p. Apply weak inextensibility to the test excluding that event.

## Real parameters

Lift a source predicate on N to the join of the haecceities of its member numbers, a countable family. Under Weak Rigid Comprehension take a weakly rigid copy of the restriction to N instead. It too is this join, by weak persistence for the upper bound and weak inextensibility for leastness. The lift is therefore unique and definable jointly in the predicate. It agrees on p on each source number. For an excluded number n use the upper bound λm.(p → m≠n). Equal source reals have identical lifts and different ones stay different by a witnessing number.

Suppose a test of a predicate X is possible together with p. The test may use other fixed source parameters. Assume that on p it respects agreement on N. By Atomicity at the type of predicates of X choose a nonzero atom A below λX.(p ∧ test(X)). The occupancy of A is possible and entails p, hence holds on p. Define a source real by

$$
S(n)\quad\text{iff}\quad \Diamond\exists X\,(A(X)\land X(n)).
$$

For each source number n the atom A decides λX.X(n). Thus on p every member of A agrees with the lift of S at n. A possible difference at any local number would give a source number witnessing the possible difference by weak inextensibility, using the test “some member of A differs here from the lift of S.” Hence on p the lift passes the test. This step uses the source atom only. Its later instances need not be atoms or singletons.

In particular any possible test on p of a finite tuple of numbers and reals, invariant in the reals, can be witnessed on p by a tuple of source numbers and lifted source reals. Take the variables in succession with the rest existentially bound. This proves the required existential step for first-order analysis.

## Relation parameters

For a sorted tuple use the source numbers and the unique lifts of the reals as its addresses. For an invariant source relation R take the join of the haecceities of the address tuples that it accepts. This is a current family by abstraction using the defining formula for the unique lifts. Under Weak Rigid Comprehension the weakly rigid copy of that family of tuples again gives exactly the join. Here full Boolean Completeness, if used instead, is needed only at the source.

Read this join on sorted arguments after closing under local agreement on N in all the real slots, by existentially quantifying related sorted tuples. This saturated relation agrees with R on p on each address tuple. For an accepted tuple this follows from the upper bound. For a rejected tuple every accepted address tuple is inequivalent to it on p, by the number and real comparisons. The predicate excluding all equivalent sorted tuples on p is therefore an upper bound, and the join stays below it. This also covers nullary relations using the unique empty tuple.

Finally suppose some invariant relation passes a translated test on a possible part of p. Take a source atom below the property of being such a witness on p. As above it is occupied on p. Define the source relation R by possible acceptance of the address tuple by some member of this atom. It is invariant since equivalent inputs have identical addresses. The atom decides acceptance separately on every address tuple. Thus on p every member agrees with the saturated lift of R on every such tuple. A local counterexample on a sorted tuple would give one on an address tuple by the preceding finite-tuple result, applied to the invariant test “some member disagrees with the saturated lift on this tuple.” Hence the lift itself passes the translated test, since relation variables occur only by application on sorted tuples.

Induction now gives equality of the source verdict and the verdict on p. Atomic cases were checked above, Boolean operations use the atom dichotomy, source witnesses lift and possible witnesses reflect by the three existential steps. Invariance of translated tests follows syntactically from the sorted semantics. If the opposite verdict were possible at a real structure, propositional Atomicity would give just such a p below that event. This proves the stated schemes.

For clarity, if the address tuple has slots ν or νt and τ is its relation type, the last join is at τ and the atom at τt. Explicitly use

$$
R(u)\quad\text{iff}\quad \exists a\,(\operatorname{Address}(u,a)\land\Diamond\exists Q\,(A(Q)\land Q(a))).
$$

The address is taken outside the possibility operator. The defining test for A includes invariance of Q. The only construction performed locally at the visit is saturation of the transported join, with no need to recompute the address map.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.
