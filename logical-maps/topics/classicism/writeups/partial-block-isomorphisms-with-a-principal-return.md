# Transversal at entrances to partial block isomorphisms

Work in ZFC. Use the return construction of [symmetric class return](symmetric-class-return.html), with the entrance germ convention of [moving terminal returns](small-algebras-with-growing-targets.html#a-return-with-moving-terminal-symbols).

## Domains

At R take a countably infinite set I of individuals containing 0 in the principal version, and I={0} in the free version. At V add countably many countably infinite blocks. Let G fix I pointwise and permute the blocks, allowing arbitrary permutations within them. Ordinary moves fix I, send some extra individuals to 0, and on the remaining extras are injections preserving and reflecting block equivalence. These moves compose. Any finite partial isomorphism on extras extends to a member of G; one can also prescribe arbitrary disjoint deaths when extending it to an ordinary move.

Entrance on individuals is inclusion and return J collapses extras to 0. Use an index set N with ultrafilter U, either a singleton or the positive integers with a free ultrafilter.

Inductively, for each relation type, including t, let A range over all subsets of the R argument-tuple domain and B over G-invariant subsets of the V tuple domain. Take

D_R = { (A,[f]_U) : f:N→{admissible B} },
D_V = { (P,a) : a∈D_R, P as below }.

P assigns extensions to ordinary moves, with a finite pin S of extras (agreement on S implies equal rows), and P(πh)=π[P(h)] for π∈G, writing composition in functional order. Current extension is A or P(id). Transport by h replaces P(g) by P(gh), preserving a; its pin consists of the surviving images of S. The action of G is this transport. J(P,a)=a. Choose representatives once; entrance H_n(A,[f]) has constant table f(n) and return (A,[f]). Thus JH_n=id, hH_n=H_n and Jh=J. Use 0 and top for constants as appropriate.

Every supported current extension E at V occurs. With finite support S put L(E,S)(h)=π[E] if S survives h, where π extends h on S, and put the empty row otherwise. This is well-defined, pinned and target-equivariant. Return coordinates are arbitrary.

## Verification of C

The term computation in the two cited constructions applies as follows. At R compute the usual current extension and the germ of V current computations on H_n-specialized parameters. At V compute rows on transported parameters, and the return coordinate by computation on J-parameters. At a binder use the entire local domain of bound arguments. Current rules are equivariant by induction, including quantification since G permutes the domains. The ordinary rows therefore have target equivariance and the union of the parameter pins pins them: agreement there transports whole parameters identically. Entrance parameters are fixed by G, so germ rows are invariant. Composition gives ordinary commutation; the three displayed transport identities give return commutation and entrance commutation U-almost everywhere for each term and assignment. In the latter check the computed ordinary table is constant, its row agrees with the chosen germ representative almost everywhere, and its return is the original whole R value. No uniform choice over bound arguments is needed. These are the substitution and conversion checks of the return semantics. Singletons are supported, equality is literal, and agreement on all assignments gives Logical Equivalence. A box at R tests the current truth and U-almost all entrances; at V it tests every ordinary move and the R box after return. Thus the changed move monoid preserves the C verification.

## Failure of Transversal at V

Suppose a field selecting unary predicates on individuals has finite support T. Choose a block D missing T. Its extension is supported by one member, hence has spellings. Uniqueness fixes the selected whole spelling Y under every within-D permutation. Take a pin S of Y containing T. Moving S∩D to a disjoint copy inside D gives another pin S' of Y. Let k erase that copy and fix everything else. The row at k is D by S. A target permutation exchanging D with a fresh block leaves k unchanged on S', so cannot change that row. Equivariance says it does change it. This contradiction occurs at every entrance. At R all current fields are available, so ordinary Transversal holds there by external choice.

## Inextensible Comprehension in the principal version

At V give E the table L(E,S) and bottom return. The decisive check is the no-new-tuples test, not persistence. Suppose X is necessary on every tuple in E. Give its table a pin T containing S. Let h preserve S and choose π extending h on all survivors of T. For b∈π[E] write b=πy with y∈E. Take a finite joint pin F of y (individual extras pin themselves). Choose γ fixing the survivors of T pointwise and moving F off the dead members of T. Then γy∈E. There is an ordinary k agreeing with h on T and with πγ⁻¹ on γF: the latter partial isomorphism agrees with h on the surviving overlap, and the prescribed deaths are disjoint. Consequently kγy=πy=b. Necessity on γy gives b∈X(k)=X(h). Dead-support rows and the bottom return impose no further requirements.

This proves the test hereditarily: transport of L(E,S) is either empty forever or exactly L(π[E],h[S]) for π extending h on S. Return is bottom. Hence the spelling is Inextensible with the outer box included.

At R give A the entrance row H[A], using the single entrance H. These spellings have exact direct images throughout: ordinary moves fix H-images and JH=id. The same holds starting at their H-images, so they are rigid and in particular inextensible.

At R the order is componentwise inclusion, with arbitrary current sets and invariant entrance sets. A nonempty current component contains a singleton atom with empty other component; a nonempty entrance component contains a G-orbit atom with empty current component. This proves Atomicity at every relational type.

For Infinity, the native finite-cardinality induction at either site admits the test on cardinalities Z that every individual predicate accepted by Z has externally finite current extension. This current test is invariant at V and unrestricted at R. It contains zero and is successor-closed, since deleting the added individual leaves a finite extension (equicardinality preserves external finiteness). Thus no finite cardinality accepts the universal property at either site, since I is infinite.

## Boolean Completeness at t in both versions

The R scalar algebra is two bits, since a germ of bits is a bit. At V ordinary scalar tables depend only on the survival pattern on a finite pin: equal patterns give rows related by a target permutation. Conversely all such tables occur. For a current family with support S take the join of return coordinates and set the ordinary join true on a pattern on S iff some family table is true at some move with that pattern. This is an upper bound. For leastness, let an upper bound have pin T⊇S. Given a contributing table with pin F, move F outside S off T by a permutation fixing S. The transported table remains in the family. Its contributing pattern can now be realized simultaneously with any prescribed pattern on T agreeing on S, simply by erasing the prescribed dead points. The upper bound must therefore be true on that T-pattern. This proves leastness; complement gives meets. The argument uses only admitted families and proves the necessary schema at t.

## What the return gives at R

Apply the [two return tests](descending-star-returns.html) to both versions. The entrance rows are independently available subject to invariance under $G$, and $J$ is unchanged by $G$ and by every ordinary move. Thus the inverse-image prescription gives Gallin Extensional Comprehension and the row construction gives Functional Choice. A principal filter suffices for both conclusions.

In the free version both finite bounds apply too. To test a missing lift at $V$, take a full ordinary table with return full except at its present row, omitting the missed tuple there. At $R$ the whole-fibre omission is invariant because $J$ ignores the relabelling. The ultrafilter contains the cofinite filter, as needed for the diagonal. Hence the extension of any weakly rigid or inextensible relation at $R$ is externally finite, so native Finite holds by finite successive adjunction as in [moving terminal returns](small-algebras-with-growing-targets.html#a-return-with-moving-terminal-symbols). Rigidity includes inextensibility.

Common tests applied by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026.
