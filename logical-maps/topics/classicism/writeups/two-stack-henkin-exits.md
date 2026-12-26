# Two stacks with additional projections

Work in ZFC. Use the [two-stack construction](realizability-two-stack-bottoms.html)
(F), keeping the tokens and testers. We can attach one Henkin model of C or a family of them
with a common singleton individual domain to the interpretation. The projected values enter the ground
sorts before applying the choice argument, which therefore covers
relations defined using the new coordinate too.

The [arithmetic projection](two-stack-arithmetic.html) uses the same
comparison with $a=1$ and an extra instruction for ordinal search. It
preserves necessary Modalized Relational Choice while allowing two
arithmetics to disagree.

## The comparison

Write $L_\sigma$ for the ground domain at the additional interpretation, or the product of the corresponding domains in the family case. In that case perform all term operations coordinate by coordinate, quantifying at each coordinate over its own domain. The product simply stores values. No claim that the product itself is a pointed model is needed.

Let $K=L_e$. Use the operations of $L$, in particular its whole
abstractions computed on projected assignments, with its own domains
for bound arguments.

Use F §§1–6, adding the indicated sorts and ground functions including the interpretations in $L$ of each term. No programs are added. Take $S_e=K$, and at every relational type $\tau=\sigma_1\ldots\sigma_n t$, including $n=0$, take
$$
 S_\tau=\mathcal P(\Pi)^{S_{\sigma_1}\times\cdots\times S_{\sigma_n}}\times L_\tau.
$$
Write $F[u]$ for a table entry and $\ell F$ for the second component, taking $\ell$ to be the identity on individuals.

Use a free auxiliary parameter $a$ of sort 2. Put $u=_a v$ iff $a\le [u=v]$. This is an equation, hence persistent, and respects every ground function by the characteristic inequalities. It is an equivalence for all $a$, including 0 and 1. At e use $x\sim y$ iff $x=_a y$. At relational types put
$$
 F\sim H\quad\text{iff}\quad
 \ell F=_a\ell H\ \land\
 \Box_0\forall u,v\,[u\sim v\to(\mathbf T(F[u])\leftrightarrow\mathbf T(H[v]))].
$$
Here $\Box_0$ is F §6. Since the first conjunct is an equation, each comparison is equivalent to a single auxiliary box. The comparisons are symmetric and transitive by the box rule, using v as the intermediate tuple. Take self-related objects modulo comparison. Constant true tables with any fixed ground projections show nonemptiness. Truth reads the table.

## Term closure and choice

Application takes a section of the table at the whole raw argument and applies the exit value to the projected argument. Abstraction collects the body's local tables in the raw arguments, and independently takes the abstraction in $L$. Use the §7 local truth clauses for logical constants with this comparison. Give relational symbols full local tables. In both cases take the actual interpretations in $L$ as second coordinates.

The projection of each term is its exit interpretation on projected parameters, by induction. Related assignments therefore give equal projections modulo $=_a$ for the entire term, by the ground function law. Locally, application specializes the boxed comparison to related first arguments, which remain related under the box. For abstraction apply induction on related fresh arguments, then box under the persistent assumptions. The universal quantifier tests all self-related arguments, and identity tests $\sim$, so the logical clauses respect relatedness. Substitution and both conversions hold by sections and independently by the Henkin equations. Thus these are BBK models for every auxiliary model and every $a$.

For Logical Equivalence an H-provable biconditional holds locally on all valid assignments in this entire family. By F §2 the implication from admissibility to local agreement is valid, including with $a$ free. Apply it with related tuples using the preceding induction, then box under the relatedness hypotheses. The abstracts in $L$ are already equal by C in $L$. This gives comparison of the abstracts and proves C. In particular the box of a proposition requires both its auxiliary boxed local truth and $=_a$ agreement of the projection with top.

The saturated table of F §7 with arbitrary fixed projection names any invariant definable relation. Section 8 applies with $a$ as parameter since each comparison is a single auxiliary box. For each input take its canonical raw representative, then the least successful index in the ground list for the requested row as in §§4,5,9. Name that invariant graph. This proves local Relational Choice on the enlarged domains.

At t use F §11's injection of $D(\mathcal C)$ with fixed bottom projection. Injectivity survives since comparison still implies the original unguarded boxed equivalence. Name the relation identifying injected codes just when they code the same bounded set from §10, with singleton classes elsewhere. A transversal pulls back to a definable selector forbidden by §10, Lemma 6, which allows parameters. A Transversal on properties of propositions would also suffice. Use it on the cell names and apply local Relational Choice for membership on those selected names, defaulting elsewhere.

## One projection supplies all witnesses

Use [the interpretation root](coalesced-pinned-interpretations-root.html)
for $L$, with its signature extension. Use its individual names in
$K$ and take $a$ to be one of the two atoms of $D(2)$. For a consistent
request $P$ with individual guard $G$ the projection argument gives
the following ground Boolean inequality for every tuple $x$.

$$[G(x)]\ \le\ [\llbracket\neg P(x)\rrbracket_L\ne\top_L].$$

This is an equation of ground functions, so holds also for internal
tuples. At the atom $a$, the left side covers $a$ exactly when the
guard holds in our model, since inequalities of individuals as well
as equalities are then evaluated at that one atom. The projected
negation therefore cannot agree with top at $a$. Thus $P$ is possible.
This works for empty tuples as well. No representation of an internal
tuple by a ground tuple is required.

## Finite terminal projections

Take a copy of the ordinary full extensional model on a singleton at each $n\in\omega$, with top for the relational symbols. At each type the terminal domain is finite. Use an atom $a$ of $D(2)$ at designation, as above. The projection of a proposition is now a vector of bits.

For a raw relation $U$ use the saturated local table of F §9, including $a$ in the parameters. For the projection of its selector use at each coordinate the least successful output in a fixed finite ordering, with empty rows when there is none. This is a ground function of the input vector. The resulting name is admissible by the same local argument and reflexivity of equality on its projection.

At each coordinate seriality implies functionality and inclusion of the selected graph. This ground inequality between truth vectors holds also for internal vectors, so agreement of seriality with top modulo $a$ gives both other agreements with top modulo $a$. For the local component the implication holds in every auxiliary model under admissibility by F §9, independently of the projection. Box it under these persistent hypotheses as in F §9(2). Together the two calculations give Modalized Relational Choice. Ordinary Relational Choice also holds necessarily, by the local construction and its truth at every terminal coordinate. Infinity at t fails in each terminal model. Its vector therefore differs from top modulo the nonzero $a$, refuting necessary Infinity at t.

### An internal supply of atoms

For $u\in D(\omega)$ let $b(u)$ have constantly false local table and projection given by the ground singleton function at $u$. It is nonzero since the singleton is always different from the empty vector. Intersecting an arbitrary vector with this singleton gives either the singleton or zero modulo $a$. Indeed the ground restriction identity says that on the characteristic bit of membership the intersection equals the singleton, and on its complement it equals zero. These inequalities still hold for internal arguments, and $a$ is an atom here. The local component of the intersection is necessarily false. This proves atomicity of each $b(u)$, and $b(u)=b(v)$ exactly when $u=_a v$.

The class of the $b(u)$ and the graph sending $b(u)$ to $b(u+1)$ have names by F §7. Quantify over raw indices and compare the arguments with these outputs. The ground equations make the map well defined, injective and missing $b(0)$. On the least subfield containing $b(0)$ and closed under this map, induction follows by minimality. This gives a Peano system of atoms without assuming standard indices.

Every internally finite size occurs among its initial segments by induction on finite adjunction. For any nonfinite field, lists of distinct elements exist at every numerical length by the same induction. Apply local Relational Choice on literal numerical indices to take one whole list graph at each length. Pair the indices, discard blanks and enumerate the distinct outputs by first occurrence. They cannot be finite since the chosen lengths are unbounded. Thus every nonfinite field has an enumerated countably infinite part. The [finite interval argument](free-choice-orbit.html) now gives Mathematical Possibilism.
