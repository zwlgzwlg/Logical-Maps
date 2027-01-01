# Atoms, coloured entrances and Cantor words

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

## Atoms in one ordered block

In *One uncountable block*, necessarily every atom of every relational type is strong. This uses the calculation for any single block indexed by an infinite limit ordinal, with no parent. The argument applies to all tuple domains including the empty product.

At a suffix site the order is inclusion in each remaining exact row and in the limit row. Every atom consists of one tuple in one row. Its image on any later suffix is either still such an atom or zero. At the limit the sequence is taken modulo agreement on a tail, so a singleton in a suffix row disappears, and a singleton in the limit row survives as an atom.

At the limit site an element with nonzero sequence component cannot be an atom. The set of indices with nonempty row is unbounded and splits into two unbounded sets, by alternating along a cofinal sequence of minimal length. Restrict the sequence to either set. Consequently all atoms are singletons on the limit row alone. In any representative of such an atom all sufficiently late suffix rows are empty. From this one cutoff onward its value at every suffix is a limit-row singleton, hence decides every local test. This proves strength there too and completes the necessity claim.

## Coloured entrances

In *Choice at an entrance and at its successors*, §2, Rigid Comprehension holds necessarily. For any current extension D take the profile whose row at each arrow h is the direct image of D under tuple transport along h. At every site this is admitted. Indeed D has countable support, and permutations fixing that support carry the row at h to the row at the permuted arrow by equivariance. At the entrance include in the support the one countable set fixing all the colourings, as specified in the construction. This uses the given transport of individuals and relations and works equally for quotient arrows and for arbitrary arities.

Composition makes every subsequent row the exact image of the then current row. Thus instances persist, and a test necessary of every current instance covers every later instance. This works after each transport, proving rigidity. This is the direct-image argument of [When does a rigid part lift?](proof-cantor-words.html). It requires no choice of representatives of the colour classes.

## Fixed individuals in Cantor words

In [Cantor words](proof-cantor-words.html) take the natural numbers as individuals, with all moves and all relabellings acting identically on them. Use 0 for individual constants. The lift through a letter at individual type is identity. All other lifts, the power argument, and the support refinements for choice and singleton tests are unchanged since all individual tuples have empty support. The invariant finite-cardinality induction test applies to individuals as well.

In fact Second-Order Analytic Necessitism holds. At any relational type take continuum many labels whose extensions are either full or empty according only to the length of the word. Use binary sequences with pairwise infinitely many differences, for instance sequences repeating each bit of a real infinitely often on fixed disjoint position sets. Their transports remain distinct after every word. The labels and every set of finite tuples of them are invariant. Code the ordinary numbers and all subsets of the numbers on disjoint stocks of labels and transport the structure by direct images. At each arity take the direct-image relations of **all** sets of tuples of the labels in the structure and their direct-image field. They are admitted by invariance, rigid by composition, and exhaust all current relations there after every word since transport is injective on the labels. At individual type the antecedent is impossible, since every subset of the countably many individuals is admitted and a real structure requires all subsets of its standard number field.

## Lifting across the Cantor entrances

In the public *Cantor family of retractions* the domains at both destinations are finite at each type. Rigid Power holds necessarily. Indeed direct images are admitted there and at the source, as in the Rigid Comprehension calculation for that setting. At a generating arrow out of the root, any subfield of an image is finite. Lift it by choosing one preimage of each tuple. A finite set is supported by refining finitely many clopen partitions. It therefore has an admitted direct-image table. At the lower two sites all tables are full, so the same lifting test applies. This argument works for any supported direct-image construction with finite target domains.
