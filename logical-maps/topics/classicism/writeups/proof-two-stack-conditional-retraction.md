# A two-stack retraction with a condition at each entrance

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

At the root we get necessary Modalized Relational Choice, both Analytic Necessitisms, Finite Weak Rigidity and necessary individual Infinity, with failure of Arithmetic Necessitism. Finite Weak Rigidity gives Rigid Power by the map's internally finite bound lemma.

Use the ticket machine from [two-stack arithmetic](two-stack-arithmetic.html), without its final projection. Keep the tokens and testers. Section numbers refer to [the underlying construction](realizability-two-stack-bottoms.html). We write B for §6's auxiliary box, J for the inductive Church field, P for the ground sort of sets of tests (sets of stacks), and T for the corresponding truth predicate. Use every auxiliary model M with **no guard**. The notation below refers to interpreted ground sorts in M. By §2 every formula gives a test value, also uniformly with parameters. Necessitation for uniform validities, retaining hypotheses implying their own B-necessity, is used throughout.

## The filter

Write L D(n,q) to say that for all sufficiently large n in J, for all sufficiently strong currently true tests q, D(n,q) holds. More explicitly the inner quantifier is

    ∃p (T(p) ∧ ∀q ((T(q) ∧ B(T(q) → T(p))) → D(n,q))).

This is a proper filter quantifier by conjunction of tests and reflexivity. J has ordinary induction for all auxiliary formulas and its usual discrete order, equivalently the order transported from either numerical axis as in the ticket proof. The composite L is a proper filter quantifier too. A bound for q can depend on n. We never commute L with B.

## The two readings

Use root R and satellite S. Individuals at both are D(ω) with literal equality. They do not shift. For a relation type, including t, let U and V be the respective products of lower raw sorts. Use the raw ground sorts

    R : P^U × (P^V)^(ω × P)
    S : P^V × R.

Read truth at the first table. An entrance h_i at i=(n,q) takes the i-th satellite table of a root value together with the whole original root value as tag. Return r takes the tag. Thus r h_i is identity on raw values.

Let C_R and C_S compare current tables by agreement on all pairs of related local argument tuples. Define at this type, in the indicated order,

    C'_S(u,v) = B C_S(u,v),
    E_R(a,b) = B(C_R(a,b) ∧ L C'_S(h_i a,h_i b)),
    E_S(u,v) = C'_S(u,v) ∧ E_R(ru,rv).

Here C'_S is just an abbreviation using only the already formed lower comparisons. Each E is symmetric, transitive and equivalent to its own B-necessity. At each sort use self-related values modulo E. Constant empty or full tables throughout give defaults. From E_R(a,b) we have B L E_S(h_i a,h_i b) by 4, the filter laws and the raw return identity. This holds simultaneously on a finite tuple. In particular the shifted parameters are admissible on that filter. **No** fixed column must act on the quotient.

## Terms

Use the ordinary current clauses of §7 at the two readings, identity testing E, quantification over all local admissible representatives and formula tables supplied by §2. Constants use zero and top. Application takes sections. At the root's column i take the section in the corresponding satellite table at the entered argument. At the satellite take as tag the root application on tags. For abstraction compute both current tables of the body on fresh arguments. For a root column take the satellite calculation on entered free parameters and all fresh satellite arguments. For a satellite tag take the entire root abstraction on the returned free parameters. These rules use the two computations on proper subterms, followed by the root output and then the satellite tag, so there is no circular definition. They are ground functions including at malformed arguments, using the same formulas there.

Here are the checks of C. Raw term calculation commutes with return and entrance by these rules and r h_i = id. The table at an entrance is exactly that local calculation and its tag is the root calculation. For related parameters the current results agree on fresh related arguments by induction, using specialization for application. At the root the same argument holds for the satellite calculation on L-many columns since the shifted parameters are related there. Under B the root hypotheses persist, giving the needed satellite B-agreement on each column where entered parameters are related. More explicitly, for a root abstract, use B L of satellite relatedness of parameters, and the valid implication from those satellite comparisons to B-agreement of the abstract's current rows on fresh related inputs by the body induction. For a root section use also B L of satellite comparison of the functions being applied. These give E_R of the results. At S the tag comparison follows by the root calculation and the local comparison by the B rule. Boolean clauses, identity and quantifiers preserve relatedness by their local definitions. Substitution and beta follow by the section calculation and commutation on the two moves. Eta recovers each original row on all its arguments. Thus the classical H clauses and conversions hold. An H-equivalence on these interpretations holds on all fresh arguments in every M. The same argument with related parameters and fresh tuples gives E of the two abstracts, hence Logical Equivalence.

For a scalar the root necessity test is B of current truth together with L of B-truth of the satellite entries, both conjuncts inside the outer B. At S it is B of current truth and root necessity of the tag. In particular a closed sentence uniformly true at both readings is necessary.

## Naming and Choice

Any invariant definable current extension at either reading has a name by §7 saturation, with default other tables. The saturation on local arguments gives a valid row even at parameters where the original formula is not invariant. All comparisons have the single-box form of §8. Thus canonical representatives exist at both readings. The proof excluding real structures in two-stack arithmetic now applies separately at both readings, since it needs just current naming and canonical representatives. Consequently the denials are necessary.

Use §§4–5 and 8–9 to choose membership in an inhabited local predicate by its canonical representative, uniformly on the two raw sorts. Build a root membership selector with this root row and the satellite membership selector at **every** column. Build a satellite selector with that satellite row and the constructed root selector as tag. They are admissible, and their current membership laws hold uniformly at both readings, so the laws hold necessarily as well. Applying the selector to sections of a relation and intersecting with that relation gives Relational Choice and Modalized Relational Choice at both readings, hence necessarily. The ordinary successor on D(ω) has its graph named at both readings and is injective missing zero. Thus individual Infinity and its Peano guard hold necessarily by §12.

## No infinite weakly rigid bound at R

Work at R with a weakly persistent F having nonfinite current tuple field. We construct a witness against weak inextensibility. The empty tuple case is automatically finite.

Choose a definable sequence of distinct current members x_k of F indexed by J, distinct modulo E_R. To recall the details, match J with the Frege numbers at e by the least paired closure of [the numerical proof](two-stack-frege-numbers.html), §4. At every numerical length an injective tuple list from F exists by adjunction of an unused member. Otherwise a finite list exhausts F and counts it by tuple adjunction. By current Relational Choice on the literal numbers select one such list graph at every length. Enumerate their entries by numerical pairing, skip blanks and keep first occurrences. There are unboundedly many first occurrences by injectivity at arbitrarily large lengths. This yields the claimed sequence by numerical recursion. All these are local graphs. Only definability with parameters in M is needed.

For n in J let k(n) be the largest k ≤ n such that for all sufficiently strong true q there exists a satellite tuple y with

    E_S(y,y),    E_R(ry,x_k),    F[n,q](y).

The last test reads the indicated satellite row of F. Leave k(n) undefined if there is no such k. Every fixed k qualifies for all sufficiently large n. Indeed a representative a of x_k satisfies □Fa by weak persistence. On L-many columns its entrance is admissible and passes that row, and returns to a. Hence k(n) is eventually defined and eventually exceeds each fixed bound.

Let D(n,x) be the auxiliary predicate that x represents x_{k(n)}. Use a fixed formula in the given parameters for the whole calculation. Stipulate D empty unless F is admissible, weakly persistent and nonfinite, the sequence defines distinct F-members on all of J, and k(n) is defined. Each is a current auxiliary formula. In particular the definition of k(n) uses only F and the sequence, independently of the tester to be constructed. Saturate D under root tuple agreement. Thus its extension is invariant at every assignment. In the present calculation each fixed tuple x eventually fails D(n,x).

Take a root tester Y with full current row. At column n,q let its satellite row reject y precisely when

    T(q) ∧ D(n,ry).

These are raw tables by §2, valid since related satellite arguments have related return tags. The column calculation uses the source parameters held as auxiliary parameters in the defining formula. It does not require the sequence to be transported or to retain any given value.

For any present admissible tuple a we claim □Ya. To check the outer B, perform the calculation in every auxiliary reading with arbitrary supplied parameters and admissible a. If the data fail the stated conditions D is empty. Otherwise the preceding eventual escape argument applies at that reading. No persistence of nonfiniteness or of the selected lists is needed. Thus for each late n, ¬D(n,a) holds there. Take p the tests of exactly this last formula, with parameters. For every true q refining p we have

    B(T(q) → ¬D(n,a)).

Since r h_i a = a this gives B-truth of Y's satellite row on the entered tuple. This proves the required L statement on each such reading and hence the outer B by uniform validity under persistent admissibility. Current truth of Y is automatic. The inner B is essential here. Bare current distinctness of the list would not give that box.

On the other hand, here for every sufficiently large n and every sufficiently strong true q the defining witness y for k(n) belongs to the satellite row of F and fails that of Y. On L-many columns the shifted parameters are admissible too. Thus even current satellite inclusion fails on L-many columns. The set of such columns therefore cannot be avoided by L. Reflexivity of B, both inside and outside L, refutes root necessary inclusion F ≤ Y. This proves Finite Weak Rigidity at R.

Finally the field of Frege numbers at e is infinite by its Peano successor. If Arithmetic Necessitism held it would be rigid, contradicting the bound just proved. For Rigid Power apply [[internally-finite-rigid-power|the finite bound lemma]] to each rigid F. No bound at the satellite is assumed.
