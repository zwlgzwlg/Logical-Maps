# Graded surjections and doublets

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

## McKinsey by merging, with persistent losses before the merge

**Theorem.** Necessary Barcan, necessary Boolean Completeness, No Pure Contingency, necessary McKinsey and the necessity of every truth's being ND-necessary together allow Irrecoverability and Grz to fail.

Use Dorr's symmetric ideally-full models with finite pins. The base and individuals are a countably infinite set graded by the natural numbers and one top grade ∞, with infinitely many points of each grade. Use one object. Its arrows are all surjections taking each point to its own grade or a higher one. Its symmetries are all grade-preserving permutations. Take all relational constants to be top and individual constants arbitrary.

Every finite prescription respecting grades extends to an arrow. On the unused inputs of each grade take a surjection to that entire grade. Hence the two conditions of Dorr's hull theorem hold with empty initial mark. Compatible finite prescriptions can be spliced, and symmetries can move any finite list of unmarked points off a prescribed finite set while fixing the marks. This gives Boolean Completeness at every relational type. Surjectivity of the arrows gives Barcan at all types by the group's preimage-of-a-pin argument. Every closed pure truth holds necessarily because there is only one object.

A finitely pinned proposition sees just the grades and equalities among the images of its pins. By sending all of them to one point at ∞ it can be settled, giving McKinsey. If it is true, let q be the proposition that the pin images are distinct with their original grades. This is true. Any arrow after which q is possible must already have this property, by monotonicity of grades and persistence of equality. So the original proposition is ND-necessary. This also holds necessarily.

Fix a point at grade zero. Let p say that its image is at an even finite grade. Wherever p holds, let q say the current grade of this image is exactly its present number. This is an available local truth. Send the image one grade up, then another grade up. This loses and regains p while making q permanently impossible. So p has no witness to Irrecoverability. The same changes directly refute Grz.

Any nonempty proposition splits by inspecting the grade of the image of an extra point of grade zero outside its pins. This gives Atomlessness and failure of Actuality. The infinite individuals and the infinitely many distinguishable grades give both forms of the Axiom of Infinity by the group's usual finite-extension calculation.

## Singletons among doublets in the graded construction

**Theorem.** Necessary Barcan, necessary Inextensible Comprehension, necessary Boolean Completeness and necessary two-hat necessity of truths can hold with No Pure Contingency and McKinsey, while two-hat necessities need not be ND-necessary.

Vary the *graded surjections* as follows. Keep infinitely many singleton blocks at every grade. Add infinitely many doublets at grade zero. Require arrows to take each block into one block, possibly collapsing it, and require the symmetries to preserve blocks and their sizes in addition to grades. This is again one symmetric ideally-full object with finite pins. Every prescription on finitely many whole blocks respecting grades and sending each block into a block extends to a surjection. Use the unassigned source blocks to cover all target blocks of the same grade and size.

Take pins closed under partners. The arguments for Boolean Completeness use disjoint blocks in place of disjoint points. More explicitly, for a family with closed pin N and current extension E, the proposed join at f is the union of the extensions of members X of E at maps k agreeing with f on N. This table is equivariant and pinned by N, and bounds E. For any upper bound Z and contribution X at k, use a symmetry π fixing N to move a closed pin of X off a closed pin of Z outside N. Prescribe a map a agreeing with f on the pin of Z and such that aπ agrees with k on the pin of X. This is possible by the finite extension observation. As πX belongs to E, the contribution lies in Z at a, hence at f. This proves leastness. The [symmetric stage argument](symmetric-integer-paired-stages.html) gives the same calculation for countable pins.

Surjectivity still gives Barcan. The previous arguments for No Pure Contingency, both infinite domains, Atomlessness, McKinsey and the failure of Irrecoverability and Grz are unchanged, using one grade-zero singleton for the even-grade test.

### The two guards

For a true p choose a closed pin N. Take q to say that the restriction of the map to N agrees with a symmetry. At any h where q is ND-possible, there is some continuation k with kh satisfying q. Thus h respects grades exactly on N and is injective there. Images of doublets in N are whole doublets.

Suppose that a singleton of N reaches one member of a doublet at h. The target truth that the two members remain distinct is impossible after every k with q at kh, since k must send the given member to a singleton block and hence collapse its pair. This contradicts ND-possibility of q at h, which requires that for each target truth some k with q at kh keep that truth possible. Thus all marked singletons go to singletons, and h agrees with a symmetry on N. Hence p holds. The guard q proves two-hat necessity. The argument applies everywhere.

Now let p say that one specified grade-zero singleton goes to a singleton. For any true guard with closed pin containing it, use h sending this singleton to a member of a fresh doublet and fixing the other marked blocks. A subsequent map collapsing that doublet back to the singleton and fixing those other blocks recovers the guard. Yet p is false at h. This refutes ND-necessity of p.

### Inextensible Comprehension

Let E be the current extension of X pinned by a finite union of blocks N. At h put in Y every t·a for a in E and t agreeing with h on N such that, for some finite block-closed pin C of a containing N, the restriction of t to C outside N is an isomorphism onto a collection of whole blocks of the same grades disjoint from the blocks meeting h[N]. Impose no further requirement on h on N.

This is equivariant and pinned by N. At the identity each permitted restriction to C extends to a symmetry fixing N, so its current extension is E. Now at h let Z necessarily cover every member of the current Y there. Consider a member t·a of Y at gh. Extend h on N to a map u carrying the additional blocks of C isomorphically onto fresh blocks of the same grades and sizes avoiding h[N] and a pin of Z. Thus u·a belongs to Y at h. Take g′ agreeing with g on those avoided blocks and sending the fresh copies so that g′u agrees with t on the additional blocks of C. All prescriptions respect grades and blocks and can be completed. Thus t·a is the g′-image of u·a, hence belongs to Z at g′ and therefore at g. This proves weak inextensibility at h. As h was arbitrary it proves Inextensible Comprehension.

This last argument also applies to *graded surjections without doublets*.

### The existing isolated entrance

Apply [the isolated entrance](isolated-entrances-and-modal-necessities.html) to this one-object model. The new evaluation has an independent full current row and a freely specified coordinate at the graded site. The entrance is onto at every type, so Barcan still holds necessarily. The identity-only bit is a vanishing true atom, giving Strong Actuality and ND-necessity of all truths at the entrance. Thus every truth is still necessarily two-hat necessary. Inextensible copies with no later members give Inextensible Comprehension, and the current extension calculation gives well-orders and both infinities. McKinsey holds by first passing to the graded site. The failures there refute necessary Actuality and necessary ND-necessity of 5-necessities. Irrecoverability fails here as well, since with propositional Barcan it would [hold necessarily](irrecoverability-and-barcan-t-imply-necessary-irrecoverability.html).
