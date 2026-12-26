# Countable pins and sparse injections

OpenAI Codex and OpenAI API researchers, prompted by Daniel Kodsi, 24 December 2026.

In ZFC, for an arbitrary set signature, the first model evaluated at W satisfies necessary .3, necessary McKinsey, necessary Atomlessness, necessary Countable Boolean Completeness at every relational type, necessary Relational Choice, Modal Well-Ordering and the local implication from two hats to ND. It refutes the local implication from 5 to two hats.

We use [paired prefix cuts](paired-prefix-cuts.html), [varieties of necessity](../index.html#background/varieties) and [the countability definition](../index.html#background/arithmetic). The two C facts used below are that two-hat necessity implies 5-necessity and that 5-necessity satisfies Barcan at t. A true guard q witnesses ND-necessity of p when p holds wherever q remains possible. For two hats one tests instead where q remains ND-possible, meaning that for each locally true test r there is a continuation realizing q where r is still possible.

## Order and arrows

Let D be the finite-support rational vectors on the countable ordinals, in lexicographic order with earliest difference decisive. Take I to be the sum of copies of D indexed by the reverse of the countable ordinals followed by the countable ordinals. Write J for I with a new least point 0.

Every countable subset of I has strict bounds in I in both directions. Given any point in I and a countable set, one can move the point a little in either direction without crossing or landing on any other member of that set. Indeed, within its block modify a zero coordinate beyond all first differences from the other relevant members of that block. At 0 one can move right below all positive members of the countable set. The reverse sequence of blocks ensures that there is no countable sequence coinitial above 0.

W consists of doublets indexed by I, and V adds a site ∗. These sites are auxiliary and are independent of the object-language individuals. Include the core identities, the inclusion h from W to V, and all maps between core objects fixing every doublet strictly before i and collapsing the rest, including any source ∗, to a single target site z at or above i or to the target ∗. Two cuts compose to a cut at the smaller index. Add an object L with endomorphisms indexed by J under maximum, identity 0. From each core object include exits indexed by J to L. Core precomposition does not change the exit index. Postcomposition by y at L takes the maximum with y. There are no arrows from L to the core.

## Semantics

Use the reals as constant individuals with identity transport. At each relational type a table assigns every outgoing arrow an arbitrary relation on its target argument domains, a bit for empty arguments. Two support restrictions apply.

- For core arrows with the same target, their action on one countable set of source sites determines the row.
- For exits or L-arrows, the truth values of $x\ge c$ for one countable set of thresholds c determine the row at index x.

Transport precomposes the table by the given arrow. Core images of pins remain countable. In the tail, comparing a maximum with c gives the disjunction of the two comparisons. Consequently arrows agreeing on a support with the same target transport the whole entity identically, by comparison after every continuation. Thus unions of the parameter supports suffice for application and abstraction, even when an abstract tests every target argument. Terms commute with transport by composition. Current truth, quantification and application are classical, identity compares whole entities, and arbitrary current extensions are admitted by using one row per target. This gives the H interpretation with beta and eta checked rowwise. Give individual constants a fixed real and relational constants top. Theoremhood Logical Equivalence follows by testing the proved equivalence at every row and every target tuple. Box tests all arrows by equality with top.

At each source any two arrows compare by postcomposition. Cuts factor through cuts with larger index, and those out of W factor through h. Exits factor through every core arrow and compare by maximum. This proves .3 at each object. An exit or endomorphism beyond all the thresholds of a proposition settles it, proving McKinsey everywhere.

Every occupied propositional row splits. At a cut move its index slightly left past no pinned site strictly below it, keeping the output fixed. The new cut agrees on the pin and differs on the doublet at the new index. At an identity or inclusion use a cut above the ordinary pin, preserving ∗ at V when needed. At a tail row increase the index without changing any threshold comparison, also possible at 0. In each case an extra site test or threshold distinguishes the two rows and intersecting with it gives a proper nonempty part. This proves necessary Atomlessness.

At every object arbitrary current extensions give Relational Choice. Choosing a well-order of each type at each target, with rows depending only on target, proves Modal Well-Ordering. At each object the external successor orbit of zero at any counting type has an admitted current predicate. It is inductive and contained in every inductive extension, so gives exactly the internal finite cardinalities. The countability formula therefore assigns each member of the current family a nonempty set of natural orbit positions, disjoint for distinct members. Least positions inject the family into the external naturals. Union its rows pointwise, taking the union of its countably many supports. The result is admitted and has precisely the required upper bounds by rowwise inclusion. This proves necessary Countable Boolean Completeness for every relational output and counting type.

## The two comparisons at W

Let P hold except at arrows to V. Let Y accept every proposition except at V, where it accepts exactly propositions possessing a core pin omitting ∗. This is a target-dependent table. The V-test that ∗ goes to ∗ at target V has no such pin, by comparing the identity with a cut beyond the proposed ordinary pin with ordinary output. Thus $P=\forall z\,Yz$.

Fix a W-proposition z. Complete its pin to a countable union F of whole pairs and let q require a W-endomorphism fixing F. Wherever q is possible, the arrow remains in the core and is injective on F, hence fixes F. Its transport of z passes Y. This suffices for two-hat necessity of Yz since ND-possibility implies possibility. The map's comparison of two hats with 5 and Barcan for 5 give 5-necessity of P. At h, P is false but every true W-guard is ND-possible. For any true local V-test, cut beyond both ordinary pins to an ordinary site at that index in W, then cut there to ∗ in V. The return restores the guard, and the round trip restores the V-test. This refutes two-hat necessity of P.

Finally let a true W-guard q witness two-hat necessity of p. Form F from the ordinary pin of q and let r require a W-endomorphism fixing F. At any arrow where r is possible, the arrow fixes F. For every locally true test s, cut beyond F and the ordinary pin of s back to W. This restores q, and s is still possible, using the return to ∗ just described if at V. Thus q is ND-possible there, so p holds. Hence r witnesses ND-necessity of p. This last conclusion is local to W.

## One object with sparse injections

Now replace the core by a single object. Use the same orders I and J. Separation of the members of an ordinary doublet will be irreversible.

At every integer position n put ordinary doublets D(i,n) for i∈I, and at each n≥0 also put a singleton $s_n$. Write $\kappa=|I|$. Every final segment has cardinality $\kappa$.

Core arrows are injections translating positions uniformly by some integer d. Include the full translations $H_d$ for $d\ge 0$, preserving doublet labels and sides and sending $s_n$ to $s_{n+d}$. Also include cuts of arbitrary integer translation d and threshold i, subject to two conditions.

- Below i translate ordinary doublets intact, preserving labels and sides.

- Map all remaining sites, including all singletons, into the remaining target sites (ordinary indices ≥i or singletons), using at most one member of each remaining ordinary doublet. At each target position leave κ whole remaining doublets unused.

All ordinary sites with index below the threshold fill their intact target prefix, since translation acts bijectively on the integers. Such maps exist by partitioning the available doublets at each position into two sets of size κ. They compose with the smaller threshold governing. No arrow can turn two sites from different doublets or singletons into a doublet. Sparseness and spare capacity follow from the last cut if its threshold is smaller, and otherwise from its sparse region together with the intact intermediate region. Full translations preserve both conditions.

Crucially, if b is a cut at i and a is a cut at j≥i or a full translation, then b=ca. Take c a cut at i with translation $d_b-d_a$. On the image of a prescribe c(a(x))=b(x). This agrees with its required intact prefix, and outside that prefix the prescribed images are sparse. At each position partition the κ doublets unused by b into two large sets. Use one to extend the prescription injectively on all remaining inputs and reserve the other. Full translations are comparable among themselves by their nonnegative shifts.

Adjoin an absorbing ideal of arrows $E_x$ indexed by $J=\{0\}+I$, with $E_x a=a E_x=E_x$ for core a and $E_x E_y=E_{\max(x,y)}$. This is still one object. Use the preceding countable-pin tables on core arrows and countable comparison profiles on ideal arrows, with the reals as constant individuals. Precomposition preserves these supports (transport by an ideal arrow makes the core row constant). The same rowwise interpretation gives C. Factorization proves necessary .3 and eventual constancy on the ideal proves McKinsey. Atomlessness persists: at a true cut change one unpinned tail image to a spare doublet; at a full translation choose a cut above the pin preserving its singleton images; on the ideal use the threshold argument. Countable joins and constant target well-orders remain available.

Now let P fail exactly on core arrows of translation 1. Let Y accept everything except on those rows, where it accepts propositions admitting a core pin omitting $s_0$. The translation is readable from any one pinned site, so these tables are admissible. The test is proper since a proposition testing a specified image of $s_0$ distinguishes two sparse cuts identical off $s_0$. Hence P=∀z Yz.

For each current proposition z guard by core arrows fixing its pin, enlarged to complete ordinary doublets. If the guard is even ordinarily recoverable, none of these doublets can have been broken. Thus their images are ordinary; at translation 1 all pinned singletons also avoid $s_0$. The image pin therefore passes Y. This proves two hats of Yz for every z, hence 5P by the C comparison and Barcan for 5.

At h=$H_1$, P fails. Given true q,r choose i above both ordinary pins. Take a cut f at i of translation −1, sending $s_{n+1}$ to $s_n$ for all n and $s_0$ to an ordinary site u at position −1 with index at least i. Take a cut g at i of translation 1 sending $s_n$ to $s_{n+1}$ and u to $s_0$. These prescriptions extend by spare capacity. Then fh fixes q's pin and gf fixes r's pin. Consequently every true q remains ND-possible at h, defeating two hats of P.

## The second comparison

Let T hold except on core arrows sending the singleton at position zero to an ordinary site. Let q require a core arrow fixing that singleton. At a failure of T, take the true local test requiring a core arrow fixing the image doublet pointwise. A continuation restoring the singleton must break that doublet and no further arrow can restore it, since no core arrow can form a doublet from nonmates. An ideal arrow never returns to the core. Thus q is not ND-possible at any failure of T. This proves two-hat necessity of T.

For any true guard r take a threshold i beyond all ordinary indices of its pin. Use a shift-zero cut sending the singleton at zero to a member of the doublet at index i and position zero, fixing all other singletons. A second shift-zero cut sends that member back to the singleton and fixes the other singletons. Both assignments extend by the spare-pair argument. The round trip fixes r's entire pin. Thus T fails while r is recoverable, which refutes ND-necessity of T.

## The fixed and independent signatures

For the fixed interpretation take individual constants constant and all relational constants top. Every closed sentence has identical truth at every arrow, since there is just one object and the named parameters transport unchanged. This gives No Contingency for any prescribed set signature.

For the independent interpretation keep the same pure model as input to the [finite assignment argument](return-series-priorities.html#a-common-signature-argument). The scalar sort is infinite by the ideal threshold tests. Current fullness gives Transversal Choice and Transversal at the sole object. Every pure sentence has constant truth there.

Barcan at t fails. Take a predicate on propositions accepting everything on core rows, and accepting just propositions with constant core restriction on ideal rows. It is admissible. Every source proposition transported along an ideal arrow has constant core restriction, since that arrow absorbs all following core arrows. So each source instance is necessary. But at an ideal row the full local domain contains a fresh proposition testing zero translation on the core. The universal assertion fails there. Apply the finite assignment argument, retaining all pure signs.

## An entrance to sparse injections

Adjoin an object R with only the identity returning to R, and one exit to the old object for each element of the monoid, followed by ordinary monoid composition. Keep the constant individuals. Each relational value at R consists of an arbitrary current extension and one whole old value. The exit indexed by a sends it to that old value transported by a. Interpret terms at the identity by the current rules and in the other coordinate by term evaluation on the old projections, including quantification over the entire old domain. Abstraction and substitution therefore agree on both coordinates, and H equivalence holds at the identity and on every exit. Singleton current extensions separate values.

The identity precedes all exits in the factor order and the old comparisons still hold, giving necessary .3. Every proposition can be settled at a sufficiently late ideal arrow, giving necessary McKinsey. Countable joins are componentwise by the same external counting argument as before. Current fullness gives necessary Relational Choice, Transversal Choice and Transversal. Current well-orders together with the old target well-order tables give Modal Well-Ordering.

Let δ be true only at the identity. This atom witnesses Strong Actuality and Vanishing Actuality, since its image at each exit is bottom. It also witnesses ND necessity of each truth. Every current extension has an inextensible spelling with bottom projection, since inclusion only needs to be checked at the identity. The complement of δ is a nonzero atomless interval, refuting local and necessary Atomicity at t. The two comparison failures at the old object refute their boxed implications at R. Use the preceding Barcan test with full current extension. A root scalar reaching the old point transports along its ideal arrows to scalars with constant core, and every projected instance is accepted. Functional Choice fails on the current graph sending δ to top and every other proposition to bottom. The operation would have to give different old projections at δ and bottom although the two inputs project identically. Apply the finite assignment argument, retaining all pure signs.
