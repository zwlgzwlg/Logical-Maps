# Ranked ultrafilter cuts with a finite sink

At W, necessary Finite Inextensibility and necessary Finite Rigidity hold but necessary Finite Weak Rigidity fails. The finite absorbing point also makes Arithmetic Necessitism hold vacuously.

Work in ZFC. Fix a free ultrafilter U on the natural numbers. Use a return point R, a component W (the evaluation point), and an absorbing point S. Individuals form the same countably infinite set at R and W, with identity transports between them. At S there is one individual, and all types have their full extensional interpretation. The transports to S collapse individuals.

## Carriers

Proceed by relation type, including the nullary type. Write extensions on the already constructed argument domains. At R take all triples (E,B,z), where E is an arbitrary R-extension, B an arbitrary W-extension, and z a whole S-entity of the type. At W take a parent y in the R-domain, an arbitrary current extension E, and, for each ordinal b below ω₁, a sequence (E_{b,n}) of W-extensions modulo U. Require that above some bound all rows are the constant class of E. Equality compares parents and current extensions literally and each row modulo U, separately. These prescriptions are noncircular: construct the R-domain before the W-domain at each type.

The return j takes the parent. The entrance h sends x=(E,B,z) to the entity with parent x, current extension B and every row constant B. Thus jh=1. The S-observation from R takes z; from W it goes by j.

The cut f_{b,n} of a W-entity retains its parent and all rows strictly below b, takes current extension E_{b,n}, and makes every row at or above b constant at that extension. Use representatives to compute cuts; an observation at a given rank is tested U-almost everywhere. Changing representatives changes the resulting *whole entities* on at most a U-small set of columns at that rank. This last assertion uses the fact that the retained lower rows are classes, not representatives.

## Interpretation and C

Boxes at R test the current, h and S observations. At W they test the current observation, every rank of cuts U-almost everywhere, and the entire R-box at the parent. These lists are closed under further observation: a second cut of lower rank replaces the first by the lower cut, and a second cut of equal or higher rank leaves the first result unchanged. Also jf=j, fh=h and jh=1. These equations hold with the indicated almost-everywhere convention, including when the ranks coincide.

For clarity, interpret an abstract by its current body extension, its body extensions on the observed free parameters at the other observations, and its whole abstract at the parent or sink where applicable. At R its B-coordinate is the current body extension on the h-images. At W the row at b uses the current body extension on the f_{b,n}-images, with bound variables ranging over the full W-domains. This is independent of representatives by finite intersection in U. Above a common bound of the finitely many parameters the cuts fix them, so all sufficiently high rows are constant at the current extension. For the shift identity, below a cut rank the abstract retains precisely the lower body rows; at and above it the observed parameters are fixed by subsequent cuts. Its parent is unchanged. Likewise an abstract on h-images has constant rows and returns to the original abstract. Application slices these same extensions on the observed arguments. This proves the term and substitution induction, including higher quantification, beta and eta. Take top relations and a fixed individual as names.

Current extensions are unrestricted at every point, so singletons separate literal entities. Classical current evaluation gives H; H-equivalent matrices agree at every assignment used in the abstract construction, giving Logical Equivalence and hence C as in the term verification of [the invariant return construction](invariant-return.html). In particular the boxed tests just described are exactly whole propositional identity with top. Current coextension alone is not identity.

## The finite bounds

At W suppose F has infinite current extension. Choose distinct tuples a_n in it. Choose c above bounds for F and every coordinate of every a_n, and b > c. This uses countable boundedness in ω₁. Make a tester T full everywhere, including its parent, except that its row (b,n) omits a_n. This is admitted, with bound b+1.

For any fixed tuple u, the coincidence f_{b,n}u=a_n can occur for at most one n. Indeed all these cut images have the same rows below b and the same parent. If two of them were the specified tuples, their common c-row would determine identical current extensions for their relational coordinates, since both tuples are fixed above c. Their lower rows and parents already agree, and their higher rows are constant. Individual coordinates are unchanged. This would give literal equality of the tuples. Consequently every fixed tuple necessarily passes T, but F is not included in T at rank b. This proves Finite Weak Inextensibility at W in all arities.

At R an inextensible F arrives at h as weakly inextensible, so B_F is finite. At W take a tester full on the current and cut extensions, with parent having current extension j[B_F] and full remaining coordinates. It necessarily accepts each member of B_F, including after return. Weak inextensibility of hF therefore bounds E_F by j[B_F]. Thus R satisfies Finite Inextensibility too. S is finite throughout. Here Frege finiteness agrees with actual finiteness by unrestricted current extensions, as in [the invariant return construction](invariant-return.html). The observation lists give necessary Finite Inextensibility and consequently necessary Finite Rigidity.

At R the universal individual property is infinite and weakly rigid. Persistence is immediate; a tester necessarily accepting each current individual covers the entire individual domain at h and also the singleton at S, as well as the current domain. This proves weak inextensibility. The return from W therefore refutes necessary Finite Weak Rigidity.

## ND at W

For a current truth p take d above its bound. Use a guard q with current bit true, bottom parent, rows false below d and true at and above d. Below d every cut sends q to whole bottom, not merely current falsity. Return also sends it to bottom. At all remaining observations p is true. Hence q witnesses $\Box_{\ne} p$. This proves that every current truth is ND-necessary, and reflexivity of the two-hat test gives the local implication from two-hat necessity to ND-necessity. This argument is local to W.

## Countable joins

At W the scalar algebra is the product of the parent algebra with a current bit and one bit per rank, the latter eventually equal to the current bit. Indeed a sequence of bits modulo U is exactly one bit. Order is coordinatewise by the observation lists. The parent scalar algebra is finite (three independent bits), and S has two scalars. Pointwise joins of countably many W-scalars are admitted: take a common bound on the countably many stabilization bounds. They satisfy the required upper-bound biconditional. This argument covers every internal countable field: with all current properties available the canonical finite-number field is exhausted by the successor iterates of zero, by applying induction to the current property of those iterates. Thus an internal injection into that field gives an externally countable extension. The same join argument at every point proves the boxed schema.

## Arithmetic

At S every argument domain is finite. The Peano infinity antecedent I* fails at every type there: an injective successor on the finite canonical number field containing zero and closed under successor cannot omit zero. S is accessible from W, so every boxed antecedent of Arithmetic Necessitism is false at W.

The distinction crucial to the construction is that the ultrafilter collapses a row of *bits*, not a row of extensions to one constant extension. The diagonal row omitting a different tuple in each column is a genuine admitted nonconstant class. Its failure of inclusion holds in every column although each fixed tuple passes on a U-large set.
