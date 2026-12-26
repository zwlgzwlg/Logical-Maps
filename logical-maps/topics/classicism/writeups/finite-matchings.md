# Finite matchings

Every rigid relation can be finite even though an inextensible relation is infinite. The main case here adds Boolean Completeness at the starting point and Weakly Inextensible Comprehension throughout. The construction uses the mate test from [the return with unpaired points](return-settled-unpaired.html) and the cancellation equations from [cancellable entrances](equivariant-pairs-with-cancellable-entrances.html).

* Use only the matched sites and the entrance letters. At every site we have Finite Weak Rigidity and Weakly Inextensible Comprehension. Finite Inextensibility fails.
* Add the unrestricted sites and the ordinary level. At the infinite unrestricted site on that level we have Boolean Completeness, necessary Finite Rigidity and necessary Weakly Inextensible Comprehension. Finite Inextensibility fails there.
* At the singleton unrestricted site on the same level, we also have Weak Rigid Comprehension. Finite Inextensibility fails at an accessible site.

The arguments use ZFC. Paths are written in travel order.

## Sites and moves

At site $B_n$ the individuals consist of a countably infinite set of unpaired points including a distinguished point s, and n disjoint pairs, for each natural n. There are two further sites in the second model. A has countably infinitely many unpaired points including s and C has just s. Write $x\sim y$ when the two are mates.

In the first model a move between matched sites is any function fixing s that reflects mating, so $f(x)\sim f(y)$ implies $x\sim y$. Call these moves restricted. In the second model keep them and also allow a free move for every function fixing s, between any two sites. The two kinds of move between matched sites are distinguished even if their functions agree. A composite is free if either factor is free and restricted otherwise. Identities at the B sites are restricted, and those at A and C are free. These are category laws. In particular no factorization of a restricted move goes through A or C. At each site the symmetry group consists of permutations fixing s and preserving the matching, using the identity kind of move there.

Independently use the following levels. D has the mandatory return R and entrance letters $H_i$ for natural i with $H_iR=1$ in travel order. In the second model add a level O with mandatory arrows j from O to D and r from D to O. Impose
$jr=1,\qquad jH_i=jR=j.$

Thus from O the only level records are identity and j. From D a path using r retains the reduced string before the first r, then r and optionally j according to endpoint. A string staying at D reduces by cancelling $H_iR$. These descriptions follow by scanning from the left, and are invariant under the equations. In particular a D path using r is distinguishable from one staying at D. Base moves commute with level arrows. Levels do nothing to individuals.

## The interpretation

Use a tree of unreduced level paths starting at the given level. A broad subtree contains the empty path, is prefix closed, and at each retained node contains every mandatory child and all but finitely many available entrance children. Use one tree for all base moves, including every destination. Finite intersections and retained continuations are broad.

Inductively a raw relation has a row at each base move f and level path w, consisting of any set of whole local argument tuples. The empty tuple gives the scalar case. Rows depend only on the reduced level record. For one finite set S of source individuals the rows at moves of the same kind to the same target depend only on f restricted to S. Also, postcomposing by a target symmetry carries the row to its direct image under that symmetry on arguments. Identify tables agreeing on every base move throughout some broad tree. Application takes the current row. A residual table precomposes paths by the moves already made. It is pinned by the image of S, and changing representatives leaves equal residual classes throughout a broad tree, simultaneously for every base move. All mandatory moves act on classes. In particular symmetries are bijections.

Term evaluation uses representatives for the finite parameter tuple. At each row evaluate on their residual classes with quantification and abstraction ranging over the whole local domains. Relational constants can be top and individual constants s. When starting with a transported parameter, its whole class at the new level is the residual of the chosen representative. An abstract records the resulting extensions. The union of the parameter pins works because moves agreeing there have identical whole residuals by postcomposition. Equivariance follows by relabelling all bound arguments by the target bijection. The path equations hold for whole residuals. Changes of representatives give identical parameter classes throughout a common broad tree, independently of all new bound arguments. Application uses the corresponding sections of the function table at the transported arguments. Restarting these computations at a path gives the computation on the residuals, by associativity, using the computed tables as representatives. This proves substitution and both conversions.

Current supports give enough predicates to separate values. For a set U invariant under symmetries fixing a finite S, take its translates at endomorphisms agreeing on S with a symmetry π and of identity kind, with level record identity. Use the empty row elsewhere. The row $\pi[U]$ is independent of the extension π. This applies to singletons using the tuple pin, and to any current extension using its own pin. Hence identity is whole equality. H-equivalent matrices give identical abstractions by evaluation on every residual assignment. This verifies C. Necessity tests truth on all moves throughout one broad tree, and entailment tests whole-row inclusion there. External and Frege finiteness agree. Each finite size is counted by the corresponding successor iterate, using singleton rows and finite unions. Conversely the set of standard iterates is invariant and hence an admitted inductive test.

## Comprehension and the infinite example

At every site and level take the supported representative of U just described. Enlarge S first to include s and **all** paired points at that site. If a test Z necessarily accepts every current member separately, consider a nonempty row of this representative at f agreeing with π on S. Its level record is identity. For a member $\pi a$ of that row take a finite pin T of a including S. A permutation h fixing S moves the part of T outside S away from the finite pin of Z. This is possible because those points are all unpaired. At C there is nothing to move.

Construct a move d of the identity kind agreeing with f on the pin of Z and on S, and taking h(x) to π(x) for x in T. Outside the prescriptions use s. The prescriptions fit, and every newly prescribed output off S is unpaired, so the restricted case is legal too. Now ha belongs to U. The mandatory empty level path for d gives acceptance of $d(ha)=\pi a$. Its Z row is precisely the one in question. This proves Weakly Inextensible Comprehension, also at every residual. Having only finitely many pairs at each site is essential to this argument.

At any infinite site choose a point u distinct from s. Use the property X with the following row at f, independently of level. If f(u) differs from s, take all unpaired points at the destination. Otherwise take the empty set. This is pinned by u and equivariant. At every residual the property is either permanently empty or the same prescription with the new value of u. In the second case take a fresh unpaired x outside the pin of a proposed tester Z and away from s and the parameter. It belongs to X now. On the one broad tree witnessing necessary acceptance of x, at any move with $f(u)\ne s$, change the image of x to any desired unpaired point. This costs no change of kind or Z row and preserves every restriction. Thus every active row passes throughout the tree. This proves inextensibility, and the starting extension is infinite. In particular $O,C$ can access such a failure at $O,A$.

## A finite pin for all members at once

At $B_n$ let P be weakly rigid with current extension U. Fix a finite pin S of its representative including s and the n pairs. We show that each a in U has a representative pinned by S. Let x be any point outside S, hence unpaired. Embed $B_n$ in $B_{n+1}$ by a restricted move f retaining all old pairs and all points except x, sending x to b in the extra pair $b,b'$. Write d for the move on the larger site changing b alone to s. We claim $d(fa)=fa$.

Choose an unpaired z outside S distinct from x. Make the following test, pinned by z, at all level records. At a restricted k sending z to a paired point, accept exactly those tuples fixed by changing its mate alone to s. At every other move accept everything. This prescription is equivariant. It necessarily accepts every original tuple. Since z is unpaired, no restricted image can contain the mate of k(z). Postcomposing with that change leaves k literally unchanged, also when applied after any level path. Hence P entails the test by weak inextensibility.

For the decisive comparison choose a second restricted map k agreeing with f on S but sending z to $b'$ and all other points outside S and z to s. Its current P row agrees with the f row. By weak persistence the latter contains fa. The test at k therefore gives the claim. This is why a new pair is needed after S is fixed.

Retract $B_{n+1}$ to $B_n$ by returning b to x and $b'$ to s, fixing the old points. The claim shows a is fixed by changing x alone to s. Compose these deletions for the finitely many points outside S in an original pin of a. The new representative is pinned by S as required.

## Finiteness

**Cancellable entrance test.** This works also for
[paired sites](equivariant-pairs-with-cancellable-entrances.html) and
[reversible markers](reversible-markers.html). Fix representatives of
a relation and its member tuples. Suppose infinitely many distinct
direct entrances $H_i$ exhibit tuples $b_i$ in the transported relation
with pairwise distinct images under the mandatory return $R$.
Suppose an admitted tester omits $b_i$ there and meets two conditions.

* Any rejection along a path occurs on a reduced entrance $H_i$ for
  one of these indices, so the path actually used that entrance.
* For each original member $a$, rejection on such a path implies
  $a=Rb_i$. It suffices to show this on one representative per $a$.

Then the relation is not weakly inextensible. For each $a$ prune its
one possible offending index, if any, at **every** node. This still
gives a broad tree. Cancellation introduces no new entrance, so $a$
necessarily passes. Yet every broad tree retains a direct omission.
This uses no single entrance as a map on equivalence classes.

For weakly rigid relations with infinite current extension choose
countably many distinct members. For each choose a previously unused
entrance where its representative still belongs, possible by weak
persistence. These lifts $b_i$ have the original members as their
return images. What remains is to admit the tester.

At $D,B_n$ take representatives with the common pin $S$ proved above.
Their lifts are still pinned by $S$, since level and base moves commute.
Use a full tester except at paths staying at $D$ reducing to $H_i$,
with base endomorphism of identity kind agreeing on $S$ with a
symmetry $\pi$. There omit $\pi b_i$. This is equivariant and pinned
by $S$. For an original member $a$, using its $S$-pinned representative,
the transported tuple there is the $\pi$-image of its $H_i$ value.
A hit therefore gives $a=Rb_i$ by applying the inverse and the return.
The test proves Finite Weak Rigidity at every $D,B_n$.

In the first model this already gives the necessary assertion. In the second, every site and level admits a mandatory move to some $D,B_n$ with a mandatory left inverse. At a free site embed the unpaired individuals among unpaired individuals of $B_0$, with a free retraction. Use j with return r when starting at O. A rigid relation stays rigid at the chosen destination, and hence has finite extension there. Weak inextensibility there applied to the finite union of the haecceities of those members bounds its extension on the way back by the images of that finite set. The return recovers the original relation. This proves necessary Finite Rigidity throughout the second model.

## Boolean Completeness at $O,A$ and $O,C$

Every row from level O can be tested on a mandatory path, since the level record is identity or j. For a family of relations with current extension U pinned by S including s, at row $(f,w)$ take the union of the rows $(g,w)$ of members of U over all g agreeing with f on S with the same target. It is pinned and equivariant and gives an upper bound.

Given another upper bound Z, take a contributor from a member a with finite pin T and a map g. Move T outside S away from the pin of Z by a permutation h fixing S. Then ha is a member. Take a map d agreeing with f on S and on the pin of Z, sending h(x) to g(x) on T. Such a map is free because its source is A or C. In particular its prescribed images may include both ends of a pair. The contribution lies in the row of ha at $(d,w)$, hence in the Z row at $(f,w)$. This proves leastness. Complementation gives meets as well.

At $O,C$ there is only one base move to any particular site. For any actual extension use at each row the direct images of its members under that move and the level record. These images are fixed by destination symmetries. The table is weakly persistent. A test necessarily accepting each member passes on all their images by the mandatory representatives of the two level records. This proves Weak Rigid Comprehension there. It does not make this table inextensible at later sites.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 26 December 2026.
