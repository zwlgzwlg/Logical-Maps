# Coloured cofinite cuts and arithmetic exits

GPT-6.3 Astra (OpenAI) in separate sessions, prompted by Daniel Kodsi, 24–25 December 2026.

The same construction gives all three possible patterns here. With an infinite individual domain a single exit adds a number at counting type $t$. It can agree or disagree on arithmetic sentences. With one individual and an extra finite exit, disagreement remains while Arithmetic Necessitism holds. Grz holds necessarily and there are no possible real structures in any of the three cases.

Combine [Generic labelled classes and a successor with new Frege numbers](symmetric-cohen-classes-with-new-numbers.html), [Ordered erasures](ordered-erasures.html) and the incompleteness argument of [Agreement on analysis with disagreement on arithmetic](analysis-with-disagreeing-arithmetic.html). A live site keeps its actual generic real along every move. No permutation loop can flip its bit and flip it back. Literal equality must therefore be taken **after** choosing the generic.

## Coloured cuts

Use the countable transitive ground M and [finite labelled-partition forcing](symmetric-cohen-classes-with-new-numbers.html)
on a countably infinite set A of sites. Call the real of a site's class its colour.
Write B for the ground Boolean completion and H for the generic ultrafilter.
Let G be all ground permutations, acting also on B. The locality argument
there applies since G includes all finite permutations. Thus a ground
sequence supported termwise by a finite F reads a real in M[H|F], and a
colour from a class missing F is outside that extension.

Let L be the ground monoid of bijections onto A from cofinite subsets of A. Use partial composition with the later arrow on the left. Products again have this form. Restrictions to finite sets are exactly deletion of any part followed by an injection on the rest. For the **actual** monoid use such maps externally but require them to preserve colours at every live site. The finite prescriptions are as before with the same-colour requirement on surviving sites, by back-and-forth using infinitude of each class. In particular they are ground finite prescriptions, although an actual map generally is not in M. Two actual arrows have a common continuation. Take an actual arrow with domain the intersection of their domains. It factors through both by the relative partial bijections. This yields .2.

## Ground tables and actual equality

Build a single point with the actual monoid. Allow an optional additional exit to a fixed countable ground one-object action model K with individual transports the identity. When present there is just one basic exit j to K, followed by all its moves, with jh=j for every source move h. The exit uses the whole K domain at each type. Without it use natural numbers as individuals. With it take K individuals also as source individuals and j the identity there. The sites A are auxiliary. All source moves fix individuals. Use one fixed individual and top relations as constants.

For the finite veto use a singleton at every site, including in the preliminary run without exits. Add a second independent basic exit to the full classical model on that singleton, with only the identity move. The instructions below for the $K$ coordinate apply separately at **each** exit. Thus equality requires both coordinates to agree, application and abstraction use each exit's own terms, and every ordinary move leaves both coordinates unchanged. No arrow connects the exits. We use the directedness, infinite individual domain and lifting conclusions only in the single-exit versions.

Recursively use ground names at each relation type with tuple domain D of lower ground names. The source part of a name P is a table
$$
 P(h):D\longrightarrow B\quad(h\in L).
$$
Require a finite pin F so agreement on F including deaths gives identical rows. Require $P(\pi h)=\pi P(h)$ for $\pi\in G$, acting on functions by relabelling arguments and Boolean values. The action on names is by shifts $(hP)(k)=P(kh)$. Include also, when applicable, any further coordinate jP in the K carrier of this type, unchanged by source shifts. Ground shift by h sends a pin F to its surviving image h[F]. Identical restrictions to F give identical shifted names, by composition. This defines shifts by actual arrows too, by extending the finite prescription by any member of L. For successive external shifts, first matching the first restriction on F and then the second on the surviving image proves the action law.

On individuals use ordinary equality. For names P,Q take a joint pin F. Require equality in K when present. For **every** finite prescription u on F as above, conditionally on each surviving site and its prescribed image being in the same generic class, require
$$
 \forall b\in D\quad P(h_u)(b)\leftrightarrow Q(h_u)(b),
$$
where $h_u$ is any ground extension and the quantifier is a Boolean meet. Write E(P,Q) for the meet of all these requirements. At any M-generic it says exactly that all current applications coincide at all actual source moves on all fresh tuples, with equality also at the exit. This follows from the finite extension characterization and genericity for ground meets. It proves independence of pins. This test is equivariant under G by conjugating prescriptions. Include the empty tuple case.

Admit only tables for which **each** ground row respects the lower E on arguments with Boolean value one, meaning row equality conditional on equality of tuples. This restriction uses only previously constructed sorts, is preserved by shifts and is equivariant. Take names modulo E in H. Actual equality persists under shifts by composition. Local extension uses P(1)(b) in H and descends by the row restriction. Distinct objects differ at some row on some tuple, possibly by a continuation at K. This is literal identity.

Any finitely supported ground function D→B respecting lower E occurs as a current row. Given a support F, on moves live on F take the translate by a permutation matching the move there. Use the empty row elsewhere, and a default exit coordinate when needed. Invariance and equivariance of E verify admission. Also, any current function with support F, evaluated on a tuple with pins U, gives a Boolean value supported by F∪U. Hence actual colour-preserving permutations preserve current truth on simultaneously transformed parameters. Match such an automorphism on the finitely many sites by a ground one and use locality.

## Term interpretation

Compute current formulas in the ground using Boolean operations, E for identity and joins or meets over whole ground sorts for quantifiers. At any generic this computes actual classical truth on the quotient. An abstraction's row at h uses the Boolean computation with shifted parameters and all fresh argument names. Use the entire value of the corresponding K abstraction on the exit parameters for the extra coordinate. Application takes sections with the arguments transported to the relevant row, also applying at K. If box is written explicitly use literal equality with top.

Here is the simultaneous induction justifying those clauses.

* Ground computations are G-equivariant. This holds for E, Boolean operations and quantifiers by bijective relabelling. For the row of an abstract at πh use equivariance on the h-shifted parameters, including on fresh tuples. A finite union of parameter pins suffices since agreement there gives identical shifted names. This holds for whole rows. The K coordinate is unchanged.
* At every generic, evaluation respects equality on the quotient. For abstraction at any ground h the already interpreted matrix respects equality of the fresh arguments with the shifted parameters held fixed. This gives the ground row condition since a nonzero violation would occur at some generic. For equality of resulting abstractions under equal parameters one tests **only actual moves**. There parameter equality persists, so all fresh tuples agree by induction, and the exit values agree too. For application the row condition and agreement under every actual move give independence of representatives, also for partially applied terms.
* Composition gives transport along source moves, and the extra coordinate gives transport at j. Genericity computes ground meets even over the whole domain of a higher quantifier. Singletons are available, in particular by the current-row construction using E with a parameter. These clauses give substitution, conversion and classical H. Agreement on all tuples at all observations is exactly equality, using the same condition at K for the exit coordinate. H-equivalent bodies therefore give identical abstracts, as required by Logical Equivalence.

No assertion is used that an arbitrary ground arrow preserves equality at a fixed generic.

## Why there are no real structures

Apply the [trace argument for generic labelled classes](symmetric-cohen-classes-with-new-numbers.html#no-real-number-structure-at-either-point)
to the current rows just constructed. For structure pins F take M[H|F] and
a fresh class colour. An object fixed by the actual permutations fixing F
has a ground name pinned by F itself. Indeed take a name with pin S containing
F. Move the private pins to fresh sites of the same colours by such a permutation.
The shifted name is equal at H to the original. Now erase exactly the copied
private sites, fixing S, by an actual cofinite bijection. Equality persists.
The original name is unchanged, and the shifted name after erasure has pin F.
This verifies the trace bound without taking a least support in a quotient.

## Grz and arithmetic at the source

A scalar true at the source has, among moves keeping it true, one deleting a maximal number of sites of its pin. Among moves agreeing on which sites survive, the actual colour matches and locality make its truth identical, by a permutation of the surviving images matching the two finite prescriptions. Thus once false after the chosen move it cannot return within the source. If it can hold in an exit, apply Grz in that exit instead. This proves Grz throughout provided each exit satisfies Grz.

Scalar liveness tables for distinct sites are distinguished by separate erasures. Hence $t$ is infinite. So is every positive-arity relation type, by using these same tables constant in the arguments. For each infinite carrier, including $e$ in the infinite versions, finite sets and finite bijection graphs are available by the supported-current-row lemma, using finite combinations of lower equality tests. Thus the ordinary numeral iterates count finite extensions correctly, are distinct, and give the ordinary successor, sum and product computations. Take the ground countable join of the equality tests with those pure numeral iterates. They have empty pins, so the join is a supported current row respecting equality. Genericity makes its current extension exactly the external numeral orbit. This inductive predicate excludes any additional Frege numbers. Thus both infinity guards hold with standard arithmetic at each such carrier, with or without exits.

## Lifting at a single exit

Assume infinite individuals and at most one exit. Ordinary arrows are directed, and this persists with a single directed exit since $jh=j$. An ordinary arrow $h$ is onto at every type. For a target relation with finite pin $U$ extend the prescription $u\mapsto h^{-1}u$ on $U$ to an actual colour-preserving permutation $\pi$. Then $h(\pi R)=R$ by agreement on the pin. Permutations preserve rigidity since they are automorphisms of the current interpretation and conjugate the arrows, fixing the exit data. Thus ordinary arrows even lift rigid relations. These are first-order properties of the exit-free action. Exit projection is itself onto by the unrestricted coordinate, so with surjective moves in $K$ this gives necessary Barcan.

Suppose moves in $K$ also lift rigid relations. Rigid relations remain rigid under transport by the leading boxes. If every rigid relation at the destination lifts to a rigid one, then the property of rigidity is itself rigid. Indeed any test necessarily passed by every current rigid instance must hold of every destination instance by lifting, and this works at each successor including for the empty tuple.

It remains to prove rigid lifting through j. Given a rigid R in K, use exit coordinate R and, on every ordinary ground row, the Boolean-valued function with value one precisely on tuples b for which R holds currently of jb in K, zero otherwise. This is a ground table with empty pin: projection is invariant under ground relabelling, and lower equality entails equality of projections. Call the resulting relation S. It is fixed by ordinary source shifts and its current extension is exactly the pullback of the current extension of R.

Persistence of S follows from jh=j and persistence of R. For inextensibility let a tester Y pass necessarily on each current S-tuple. At an ordinary arrow h, any S-tuple b there has a preimage a by tuple surjectivity; ja=jb implies Sa, so the transported tester passes on b. At K every current R-tuple has an S-preimage by surjectivity of j. Thus jY passes necessarily on every current R-tuple, and inextensibility of R gives the required inclusion throughout K. These arguments repeat after every ordinary move since S is fixed, and its exit is already rigid. Thus S is rigid, not merely currently coextensive with a pullback. Composing lifts handles all arrows through j. This proves necessary Rigidity of Rigidity throughout the model.

## Atomlessness and Inextensible Comprehension

The following arguments work without an exit and with an exit to K satisfying the two principles.

* For any occupied ordinary row of a nonzero P, let F pin its name. A fresh site can either be erased or kept without changing the arrow restriction on F. Both finite prescriptions admit actual extensions. Intersect P with that site's liveness bit, and with its complement. This splits P. If the only nonzero part lies at K, use a split there and put zero in the ordinary rows. Liveness bits may have zero or full exit coordinates.
* Fix a name pinned by F, with current extension D. Use the current-row construction on its identity row, blanking the exit coordinate. At an actual move h live on F, this gives exactly π[D], for any colour-preserving permutation π agreeing there with h. Indeed h and π give identical shifts of the name and π transports the current extension by actual equivariance. Otherwise the move gives the empty row. Every tuple z in π[D] is h(y) for some y in D. Take a colour-preserving permutation v agreeing with the inverse of h on the pins of z and on h[F]. Then vπ fixes F, so y=vz belongs to D, and hvz=z. Hence the spelling is weakly inextensible by the necessary-test criterion. On a move live on F its whole shift equals a permutation translate, so the argument repeats there. A move deleting a member of F makes the entire residual empty, including all K coordinates. This proves inextensibility.

## Selecting the exits

**Disagreement.** Use the recursive first-order presentation in the arithmetic-agreement argument cited above, with a monoid in place of a group. Include action and term equations in all finite contexts, current classical clauses, separation by transported applications on all local tuples, identity action at $e$, Grz, infinity and both arithmetic guards at $t$, interpreted PA there, and absence of real structures at every type. With infinitely many individuals require also infinity at $e$, surjectivity and rigid lifting for each arrow and type, common continuations, Atomlessness and Inextensible Comprehension. For the finite veto require instead singleton individuals. A pure language suffices. In either case this gives a recursively enumerable theory $T$ modelled by the corresponding one-object construction without exits.

The arithmetical consequences translated to the t numbers form a consistent recursively enumerable extension of PA, since the arithmetic guard and the available induction give the PA axioms. Its own consistency sentence C₀, formed with finite proof certificates, is true in the standard numbers and cannot be proved in this theory by the second incompleteness theorem. So T with the translation of ¬C₀ has a countable model K. Choose the ground for a second run to contain that countable structure and its enumerations, taking an elementary hull and collapsing as before. Satisfaction of those first-order requirements in the countable structure is absolute. In the infinite version $K$ has externally infinitely many individuals, since otherwise they would be counted by a standard numeral. At counting type $t$ the source and $K$ disagree on $C_0$ with both guards true. This refutes Necessity of Arithmetic.

With only the disagreement exit take as tester the property with every source row full and $K$ coordinate the pure property of not being a contradiction-proof code for this arithmetic theory. Every standard numeral passes, even after any continuation in $K$, since finite verification of the proof certificates is provable in PA. But a number in $K$ fails there. This defeats weak inextensibility of the canonical numbers although the Peano infinity guard holds necessarily.

**Finite veto.** In the singleton version add the full classical exit described above. Every finite type there is finite. Hence every Peano infinity guard $I^*_\sigma$ fails there, so every antecedent $\Box I^*_\sigma$ of Arithmetic Necessitism fails at the source. This second exit preserves Grz and the absence of real structures. It does not remove the disagreement between the source and $K$.

**Agreement.** Write $B_0$ for the infinite exit-free model. In place of the recursive theory use its complete pure first-order action theory. Add a constant $d$ with
$$N_t(d),\qquad \forall h\, (hd=d),\qquad d\ne\bar n\quad(n\in\omega).$$
Each finite part holds in $B_0$ for a sufficiently large numeral, since each pure numeral is fixed under transport. Compactness and downward Löwenheim–Skolem give a countable $K$ retaining all the required first-order properties, including rigid lifting. Use this as sole exit in a fresh ground containing it and its enumerations as before. The new source and $B_0$ have standard arithmetic at every type. By elementarity $K$ agrees with $B_0$ on every arithmetic sentence, giving Necessity of Arithmetic throughout the new construction.

Nevertheless use a tester with full ordinary rows and exit coordinate $\lambda x.x\ne d$. Every current source number passes necessarily as its exit is a standard numeral fixed by every move. But the new number $d$ fails at the exit. This refutes Arithmetic Necessitism even with agreement on sentences. Surjectivity gives $d$ preimages as an entity, none of them source numbers.
