# Common return over two types of pinned component

Work in ZFC. Use the common parent of [the invariant return](invariant-return.html) and [the symmetric class return](symmetric-class-return.html), with two kinds of disjoint components. The ordinary components adapt Dorr's [two-object construction with a finite-image target](symmetric-finite-image-target.html) and the [old and new individuals](invariant-old-new.html). There are two evaluation points, the root R and any copy of E. Both satisfy necessary Weak Rigid Comprehension. Functional Choice holds at R, while Inextensible Comprehension fails at E. The added parent must be included when testing weak inextensibility.

## Model

Take a root R with singleton individual 0. Attach countably many disjoint copies of each of these pairs. Call the arrows listed within a pair ordinary.

* S,U are copies of a countably infinite set with distinguished 0. At S allow all permutations fixing 0. From S to U use all maps fixing 0. At U use permutations and finite-image endomaps fixing 0. There is no ordinary U to S arrow.
* E has countably many ordinary individuals and 0. O adds a marker $\ast$. Between E and O in either direction, as well as at each object separately, use all injections fixing 0 and landing entirely among old individuals (including 0). At O also allow permutations fixing 0 and $\ast$.

At a component point C the symmetry group consists of its listed permutations. On individuals the entrance $h_C$ sends 0 to 0, and the return j is constant to R. On relations, scalars included, proceed by depth, constructing R first at each depth.

* A root object has an arbitrary extension at R and one invariant extension at each C on the full local argument domain.
* A component object has a whole root object as its parent, denoted by j, and an extension on every ordinary arrow f out of C, on the target tuple domain. Require equivariance under postcomposition by target symmetries. Except at U, there must be a finite source pin containing the distinguished points (0, also $\ast$ at O) such that arrows to each given target agreeing on the pin have identical extensions. At U no pin restriction is imposed.
* Ordinary arrows precompose the tables and retain the parent. The entrance $h_C$ sets the parent to the original root object, with ordinary rows just the root's prescribed rows by destination. Include identities and all composites. Thus $j h_C = \mathrm{id}$, $f h_C = h_D$ for ordinary f to D, and jf = j. These equalities apply to whole entities.

A pinned table is transported with the image pin enlarged by target distinguished points whenever required. Agreement on the pin ensures identical whole transports by postcomposition. Constants can be 0 and top. A box at R tests R and each entrance, and at C tests the ordinary observations and the full root box at the parent. Terms use current evaluation on transported parameters at each row with the entire target domain at binders. At R entrance images are fixed by target symmetries, so these extensions are invariant. At a component use the union of the parameter pins when required, and take the parent term on the parent assignment. Equivariance follows inductively by relabelling complete domains. The three displayed identities and ordinary composition give transport and substitution. Application slices rows, giving both conversions. Current singleton tests are available, at a pinned source by taking the transported singleton on every ordinary row using its pin. Equality throughout is literal equality, as different parents are detected after returning to R. Thus H-equivalent matrices give identical abstracts and the model validates C.

## The root

Given a current serial relation choose externally whole outputs d(x) for the current inputs. The selecting operation has their current sections at R, and at C input u prescribes the C section of $d(ju)$. This extension is invariant since j ignores ordinary shifts and each prescribed extension is invariant. Application gives the chosen whole outputs by $j h_C = \mathrm{id}$, proving Functional Choice. All current root relations are unrestricted, hence local Well-Ordering. For Gallin Extensional Comprehension use the inverse image by j of the current extension at every C. Both signs persist even for fresh tuples.

For root extension A use $K_A$ given by A and all direct images $h_C[A]$. It has exact images throughout by the three identities. This implies persistence and weak inextensibility at each point, hence Rigid Comprehension. Distinct root arguments stay distinct throughout by $j h_C = \mathrm{id}$. Every root possibility recurs after every move by return, giving 5 and thus local .3. Root Boolean joins are ordinary unions in each coordinate. All points see each other, so both B schemes for closed sentences hold necessarily.

## Weak rigidity throughout

At U any current extension D has the direct images on ordinary arrows and parent $K_{j[D]}$. This gives exact direct images on all observations. At E and O use the representatives from [the old/new proof](invariant-old-new.html), namely identity and inclusion at E, identity and fixed bijections onto E and onto the old part of O at O. Every ordinary arrow agrees on any prescribed finite pin with a representative followed by a target permutation, using the corresponding kind at O. Let D be a current extension supported on N, with distinguished points included. At each representative b use b[D], and elsewhere its translate by such an interpolating permutation on N. This is well-defined. A target permutation fixing b[N] preserves b's range and pulls back to a symmetry fixing N. Give the object parent $K_{j[D]}$. Persistence follows by interpolating also on the pin of any individual member. A tester necessarily accepting each member includes b[D] at every b. Interpolate on the combined pins to give inclusion everywhere ordinary. On return the tester necessarily accepts j[D], so includes $K_{j[D]}$.

At S give an extension D with pin N the permutation rows $g[D]$. At each entrance $h:S\to U$ use

$$
\{fx:x\in D,\ f:S\to U\text{ agrees with }h\text{ on }N\}.
$$

Give this table parent $K_{j[D]}$. These rows are equivariant and pinned, and persistence is immediate. For a tester of pin P accepting all current members necessarily, take any contributor f x. Choose a source permutation u fixing N moving the extra pin of x off P. Then ux belongs to D. Splice $f u^{-1}$ on the moved pin with h on P, consistent since overlaps lie in N. The resulting entrance maps ux to f x and leaves the tester's h row unchanged. This gives the requisite inclusion. The parent check is the same as at E. Thus all points satisfy Weak Rigid Comprehension and hence Boolean Completeness by [[necessary-weak-rigid-comprehension-implies-necessary-boolean-completeness|the implication from necessary Weak Rigid Comprehension]].

## Failures in the components

Use the [missing-marker lemma](one-new-individual-upper-point.html#missing-marker-lemma) for all individuals at E, the inclusion into O and an ordinary injection back. On ordinary rows the first test allows only old individuals at O and is full at E. The second excludes $f(\ast)$ at each ordinary $f$ out of O. These equivariant tests use only the distinguished pins. Give **both** tests the top parent, so that any continuation through R passes even if it identifies individuals. Ordinary injections separate the old individuals from $\ast$ and the composite agrees on every finite pin with a permutation fixing 0. Thus Inextensible Comprehension fails at E. So do Rigid Comprehension and Tame Rigidity there, since Weak Rigid Comprehension holds.

Relational Choice fails at E on the serial membership request for nonempty individual predicates, allowing any output on empty predicates. For a proposed graph take a pair of ordinary individuals outside its pin. Their literal disjunction of haecceities is fixed by the swap and neither choice is. For Transversal Choice one can also use the equivalence on ordered pairs identifying reversals, coding ordered pairs literally by singleton binary predicates. The two orientations of a fresh pair are exchanged. At R even Intensional Choice fails by taking a necessarily inhabited property of individuals with exactly the nonzero individuals in one E row and full extensions elsewhere. No invariant singleton exists in that row.

At S the scalar true exactly on ordinary entrances to U with bottom parent has no atom below. A nonempty part has an occupied entrance h and a finite pin. Two fresh sites can be sent to equal or different points while preserving h on the pin. The event of equality on those two sites at entrances, with empty other rows and bottom parent, is an admitted splitter. Thus necessary Atomicity fails at t and hence at all-types scope.

## Second-order Analytic Necessitism at every point

There are continuum many root scalar labels by the separate component coordinates, hence that many at each relational type by ignoring arguments. Choose distinct labels for numbers and reals within any such type. Use $K_A$ on their domains and each defining relation. Every root subset of tuples on the labels transports exactly, and these transports are injective on labels. No point can have more numerical subsets than the full external power set, all of which are already named on these labels. Thus these are necessarily real structures. At each finite arity take K again on the family of all the corresponding $K_A$ for subsets of the number and real labels. These families are rigid and every member is rigid at each point. At every point they cover the restriction of every local relation on the corresponding labels by taking its external subset and the matching root member. This gives each required represented power. The witnesses persist, including when E is designated.

At e no such structure is possible. At E and O an admitted Peano presentation would fix all standard iterates of zero under the stabilizer of finitely many pins, impossible since it has only finitely many fixed individuals. This also applies at S. At U all current subsets and relations are allowed by freely prescribing the identity extension and its unit translates, with empty nonunit rows and bottom parent. A countable carrier there cannot host all subsets of the standard numbers. At R the individual sort is a singleton. Thus the e antecedent is vacuous throughout.

Thus the same root satisfies Functional Choice and necessary Weak Rigid Comprehension while the six necessary conclusions Atomicity at t, Relational Choice, Transversal Choice, Inextensible Comprehension, Rigid Comprehension and Tame Rigidity all fail.

At R even Infinity at e (the external scheme) fails for two individuals. Yet Possible Infinity at e holds by U, where all current extensions are available and the countably infinite domain has no finite cardinality.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.
