# Enlarging a block of labels on return

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 26 December 2026.

Here are two ZFC applications of one change to [[invariant-tags-over-elementary-returns]]. Between two occurrences of the recurring site we keep track of **which labels were just added**. The next recurring site treats the enlarged stock as a single block. Renaming on finitely supported objects gives the return map.

* With permuted individuals, Gallin Extensional Comprehension and Second-Order Analytic Necessitism hold while Tame Rigidity fails.
* With Cohen coordinates, Plenitude and Gallin Extensional Comprehension hold together with local Atomicity at all types and necessary propositional Atomicity and Boolean Completeness, but Rigid Power fails.

The two settings have different individuals. Start at the recurring site R. In the first application the other site is S. In the second we delay the addition of the new indices by one step.

## Domains

Let A be a countably infinite set of old indices and B a disjoint countably infinite set of fresh indices. Use all permutations of A at R. At S use permutations preserving the two blocks separately. At the next R use all permutations of A∪B. Support means invariance under the pointwise stabilizer of a finite list. For any finite tuple the union of the supports suffices. All indices at successive steps can be taken from a countable stock split into infinite blocks.

In the first application use ordinary sets.

* At R, an object X of a relational type has a current row E on the lower R argument tuples and a forecast P on the lower S argument tuples. These have common finite support **in A alone**. In particular P is invariant under every permutation of B.
* At S, an object has a current row T on S tuples and a whole next-R object z of the same type as its return tag. Use finite support in each block. Every next-R object can serve as a tag.

Use full tuples, including the empty tuple at t. At each depth build R for every stock, then S. The action is by relabelling indices on all earlier data, including on rows and tags. When renaming a recurring stock the choice of bijection between the two fresh blocks is immaterial, by the forecast invariance.

For any R-object x define kx in the next R by renaming along a bijection A → A∪B fixing an A-support of x pointwise. Two choices fixing that support give the same result, and to compare two supports first fix their union. Thus for any finite list we can perform the entire k calculation by a **single bijection**. This also shows that the graph of k on codes is equivariant for the old-block permutations and invariant under the fresh ones. No enumeration of the new block is used as a parameter by any row.

The entrance h takes (E,P) to (P,k(E,P)). The return L takes (T,z) to z. In the first version individuals are a fixed set of size continuum together with the indices currently present, A at R and A∪B at S. The two maps on individuals are inclusion and identity, so Lh=k there too. Use a fixed individual and top for names.

## Evaluation for permuted individuals

Rows give current truth of application. At R an abstraction takes the current extension of its matrix, and the extension at S on the entered parameters and **all** local arguments. At S take the current extension and the next-R abstract on the returned parameters. For a given term first compute the two current extensions using the proper subterms, then the R object, then the S tag. All evaluations are equivariant by induction since relabelling bijects domains and respects the maps. At S the entered parameters are invariant in B, hence the required R forecast is allowed. Calculation at the next R on k-images is the k-image of the R calculation by the common bijection. Thus the returned coordinate of the entered abstract is correct. Sections give application, including its tag and forecast. Restriction along paths now gives substitution and conversion. Each current singleton exists, using its argument's support. A difference at R is seen in a current or forecast row, and a difference in S tags is seen upon return or the next entrance. This is precisely whole identity by coextension on all continuations. In particular H-equivalent matrices give identical abstractions. These are the action-model checks for C.

At R take any current extension E. Use the S row testing k(E) on the return tags of the arguments, where k(E) is the renamed current row. This is equivariant and agrees with E on entered arguments by common renaming. On arbitrary S arguments it agrees with the return by definition. Repetition proves persistence of both signs, giving Gallin comprehension. Plenitude holds as well. Given a functional current graph and a tuple x, put the current extension of its output d at x, the current extension of hd at hx, and the empty extension at all remaining S inputs. This is well-defined by injectivity of h, equivariant in the parameters and invariant in B. The two rows give whole equality to d at x.

## Fixed reals and a new individual

Use ordinary sets. For any type involving e there are continuum many fixed labels. At e use the fixed individuals. For a relation type use distinct singletons of fixed tuples in the current row and an empty forecast, choosing a varying entry at an argument type involving e and fixed defaults elsewhere. At pure types the domains are finite by induction, at every visit. They cannot support Peano structures, since all their subsets are available and they are finite.

Take fixed labels for the numbers and reals in each of the other types. For any set of finite tuples of these labels take its exact direct images at every row. Such prescriptions are admitted since each label is invariant, each finite tuple of labels has distinct images under transport from R, and k transports the whole prescription by renaming. Exact images remain exact by composition, giving rigidity. This works for the number and real fields and the graphs of successor and membership. It works again on the family of predicates so constructed for **every subset** of each finite power of the two fields. These predicates are individually fixed under the group and their transported extensions give all external subsets on the transported labels. Thus the structure and all required represented powers work necessarily. This proves both analytic schemas.

Take D with current row all individuals and intermediate row just the h-images of the old individuals, including the fixed labels. Every current member persists by recurrence. Any tester necessarily accepting them includes both rows, hence contains D throughout by renaming. But at S every member of hD necessarily passes a tester full now and omitting one b in B from its return at every subsequent occurrence. Concretely use on the return both the current row and the forecast omitting b alone. Later renamings fix b as a pin. This tester uses a single added pin. On return kD contains b. Thus hD fails weak inextensibility and D refutes Tame Rigidity.

## Delaying the new coordinates

For the second application keep the common-renaming convention. Individuals are ω with identity transport. At each recurring site there are now **two** direct entrances. The second intermediate site T(A) returns immediately to R(A). Going by S is the only way to enlarge the block.

    R(A) → T(A) → R(A)
    R(A) → S(A) → T(A∪B) → R(A∪B)

Truth values at a site with old block A are computed in D(A), the regular open completion of finite binary conditions on A×ω. Include them in D(A∪B) by ignoring the new coordinates. An element of the latter algebra invariant in B belongs to D(A). Indeed conditions forcing opposite signs must disagree on their old parts, since a finite permutation moving the fresh support of one off the other's fresh support would otherwise make them compatible. Density gives the claim. Likewise any value supported on finitely many old coordinates depends only on those coordinates.

Use ground codes. A row is a function from the indicated lower tuple domain to the corresponding Boolean algebra, respecting Boolean equality of tuples. This means that it gives equal answers on the value of their equality. At a fixed relation type form the following codes in order, simultaneously for all stocks A.

* R(A) has three arbitrary rows (E,P,Q) on the R(A), S(A), T(A) tuples respectively.
* T(A) has a current row and a whole R(A) tag.
* S(A) has a current row, one row V on **all** T(A∪B) tuples with bits in D(A∪B), and one whole R(A) tag z.

Use all such records of finite support in A alone. In particular V is invariant in B. Compute agreement of rows by meeting the biconditionals on all tuples. Equality of whole codes conjoins all row agreements and, when present, whole tag equality. Agreement of two V rows belongs to D(A) by invariance. This defines equivalence by depth, starting at ordinary numerical equality. Renamings act on all the data, with the choice of bijection on the fresh stock immaterial.

Write k for the same common renaming as above, also on T codes and rows. For any finite tuple use a single bijection fixing its supports. Equality after k is precisely old equality included into the enlarged algebra, since the old comparison depends only on those supports. For X=(E,P,Q) use the following maps.

    R → T       X ↦ (Q,X)
    R → S       X ↦ (P,kQ,X)
    S → T'      (U,V,z) ↦ (V,kz)
    T → R       (W,z) ↦ z

Here T' has stock A∪B. The maps respect equality. At the enlarged T the composite on X is exactly k of the direct T image. At R the two entrances reflect whole equality by their tags.

### Term and world checks

Application uses the current row. Compute the current extensions of each matrix by Boolean operations and quantification over codes, using the proper subterms. For each abstraction at R use those extensions at R and at both direct entrances on the entered parameters. At T use the current extension and the R abstract on the tags. At S use the current extension and the T' extension on the entered parameters, and for the tag use the R abstract on the tags. In particular the T' extension is taken on all its tuples.

These operations are equivariant. For the S calculation the entered parameters are B-invariant, as required. Congruence follows by induction, since transport respects the equality values, joins preserve agreement of all instances on a common value, and the abstract comparisons then hold on every tuple. The abstract on S tags, renamed by k, is the R abstract on their k-images by a single bijection. Thus S → T' preserves the abstract including the tag. The same argument on the direct T extension verifies the V component for R → S, by bijectivity on the whole target tuple space. The remaining components commute by their definitions. This also verifies the section calculations for partial applications.

One can use ordinary worlds by collapsing a countable elementary hull containing these ground constructions in a sufficiently large regular H. All the sets used at each finite type are obtained by the indicated recursion. At R(A), S(A) and T(A) use the same old generic, quotienting by code equality in it. At S take every extension by a generic on the fresh coordinates over the old extension, and continue for finite paths. Ground joins in the generic have a member in it by density. This gives the ordinary current clauses for quantifiers and for row disagreements. A V disagreement at an S point is witnessed after enlargement since its value is old, and a difference of tags at S is detected by injectivity of k. A difference of tags at T is detected at R, whose three rows can be observed directly. Conversely equality transports. Hence whole identity is exactly coextension on every continuation. Current singleton rows use the equality test with the tuple as parameter and empty other rows. Together with the term calculations this gives C, including the conversion laws and Logical Equivalence. One may use finite signatures and compactness for arbitrary signatures.

### Signs

At R whole inclusion is precisely inclusion on the three rows. Indeed the only extra comparison at S involves k-images of the T row, and all returns either repeat or rename. Its agreement and inclusion bits transfer by common renaming. Each of the three rows admits a singleton on any current tuple of its own site, setting the other rows empty. Thus any nonzero R object bounds an atom. At t the numbers of independent bits at R, S and T are respectively three, five and four, with coordinatewise order. At S the V bit is old by invariance, and all choices of bits are realized by constant zero and one codes. Thus propositional Atomicity and Boolean Completeness hold necessarily.

Gallin comprehension again uses E at R and tests E on the tags at S and T. Even on arbitrary S arguments the subsequent T' comparison is the transport of the same answer, since it tests k(E) on k-images. For Plenitude use the two direct entrances independently. Given a current functional graph U, for each of the three sites with map h (including the identity) prescribe at input u and further tuple v the join over old x,d of

$$
\bigvee_{x,d}\big(\llbracket U(x,d)\rrbracket \wedge
\llbracket u=h x\rrbracket\wedge\llbracket (h d)(v)\rrbracket\big).
$$

Application brackets take the current row at the indicated site. Equality brackets compare whole objects.

This is supported on the support of U and respects Boolean equality. On a current input x, functionality and reflection of equality give exactly the three rows of its prescribed output. These are sufficient for whole equality even when U is functional only at the starting point.

Take the rigid field F of all individuals. At S every rigid subpredicate of F has the same extension on ω at every continuation, by persistence and the weak inextensibility test with the permanent complement of each missing integer. Its extension is a real of the old extension, computed from its current row.

Now take an S tester on individual predicates, full currently with top tag. In the V row accept a predicate just if its numerical extension differs from **every** coordinate real of B. This is an allowed B-invariant row, taking a meet over B of disjunctions of bit differences. Every current rigid subpredicate necessarily passes, by Cohen density over the old extension and the top return tag. At T' a single new coordinate real gives a rigid predicate failing the test. Use its bits currently and in all three rows of its R tag, with the same coordinate as pin. Its coordinate is now old and remains fixed on each subsequent renaming. Since the individual domain is unchanged these rows give rigidity. Thus at S the field of rigid subpredicates of F fails weak inextensibility. Rigid Power fails at R.

The distinction between the two Atomicity hypotheses matters here. At S use the opposite V test, with empty current row and bottom tag. Any nonzero subobject supported just there would, if atomic, decide membership at each integer across all appearances of its V row, by intersecting it with each evaluation test and its complement. The resulting bits are in the old extension, since the existential incidence tests in that row are invariant in B. A witness would therefore have an old extension equal to a fresh coordinate real. This excludes atoms there and agrees with the [[two-atoms-rigid-power|two-atom theorem]].
