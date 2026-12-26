# A rigid countable field whose power fails on return

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 26 December 2026.

**Functional Choice and necessary propositional Boolean Completeness do not imply
Rigid Power.** One can add Modal Well-Ordering, or instead make the propositional
orders necessarily atomic. The two cases use the [same interpretation and selector](principal-entrances-with-lifted-returns.html).
In each, a tester excludes a different subset of the integers at each countable
ordinal. The main issue is to show that it necessarily accepts each rigid predicate
present at the site.

Use $I=\omega_1$ in the ground and fix an injection $i\mapsto a_i$ from $I$ into
$\mathcal P(\omega)$. Use all ground sets for the root. The individuals at both
points are the natural numbers.

## Finite mixtures

Take the trivial forcing and unrestricted second rows. Put $B$ equal to the Boolean completion of $\mathcal P(I)/[I]^{\le\omega}$, and let $\pi:\mathcal P(I)\to B$ be the quotient followed by the dense embedding. For a set $X$, a return value in $D(X)$ is a finite partition of one in $B$, with a function $f:I\to X$ on each cell. On a common refinement identify two such displays if, on every cell $b$, with functions $f,g$ there,
$$
                b\le\pi\{i:f(i)=g(i)\}.
$$
Transitivity follows by intersection. Write $\delta x$ for the constant return value. Every ordinary finitary operation on sets lifts by common refinement and pointwise application, respecting equality and composition. Constants lift to constants. In particular $D(2)=B$ by sending each bit function to the image of its truth set on its cell and joining the finitely many pieces. This is injective by the equality test, and constant bits on the two pieces of an arbitrary Boolean split give surjectivity. Similarly $D(2\times2)=B\times B$ in the coordinatewise Boolean order.

The quotient map preserves countable meets, since the countable ideal is closed under
countable unions and the embedding into the completion preserves existing meets.
We use this on each display cell to handle a countable field of arguments.

In particular the scalar orders at the root and site are $2\times 2$ and
$2\times B\times B$, respectively. Both are complete.

## Independent returns

Let $Q$ be the forcing of uncountable ground subsets of $I$ ordered by inclusion modulo countable sets. Force with a finite support product of countably many copies of $Q$. In the extension let $J$ be the unordered set of the coordinate generic ultrafilters on the ground power set of $I$. Its name is invariant under permutations of the coordinates. Any two conditions can be made compatible by such a permutation, by moving one finite support off the other. Thus every invariant name for a bit is forced equal to a constant bit.

For a ground set $Y$ put
$$
 D(Y)=\prod_{U\in J}({}^I Y)_{\rm ground}/U ,
$$
where each factor is the quotient of the ground functions and the product is taken in the extension. Write $\delta y$ for the tuple of constant classes. Lift ground finitary operations by applying them pointwise within and across the factors. This respects equality, identities and composition. The tuple $\delta$ is injective. Each factor at a finite ground set is simply the ground set.

For an individual $U$, if a ground sequence of sets has every term in $U$, so is its intersection. Indeed otherwise take the ground partition by the first failed test together with the intersection. Conditions lying inside one cell are dense since a countable union of countable sets is countable. Thus $U$ selects a cell, necessarily the intersection. Also, the extensions by two different coordinates have only the ground reals in common. Any product condition forcing a real from one equal to a real from the other must decide each bit, since decisions in different coordinates are compatible. These two facts need no well-foundedness assumption on an ultrapower.

Require second rows at the root to be invariant under coordinate permutations.
The site domains and the operations used in lifting depend only on the ground
data and the unordered $J$, so the invariant-name argument of the common
construction applies. The scalar orders are
$$
                 2\times 2,\qquad 2\times (2\times 2)^J.
$$
The second root bit is decided by homogeneity. At the site arbitrary tuples
are allowed. Thus both orders are complete and atomic.

Here **Intensional Choice fails**. For each $U\in J$ let $b_U$ be the scalar
with current bit zero, a pair $(1,0)$ at $U$, and zero pairs elsewhere. Their
field has an invariant name. Use it as the second row of a property whose
first row is a singleton. The property is necessarily inhabited. A necessarily
singleton subproperty would give an invariant name selecting a single $b_U$.
Some condition would force a particular coordinate to be selected. Move that
coordinate and the support of the condition off themselves by a permutation.
The two conditions are compatible and select distinct coordinates. These give
distinct ultrafilters, since one can refine any two positive sets to disjoint
positive subsets. This rules out the selection and, in particular, a necessary
well-order.

## The countable cutoff

In both cases the entrance misses a scalar. Use a tag with one nontrivial
Boolean coordinate for mixtures, or one differing coordinate among the
ultrafilters. A root tester with full first row and second row the range of
the entrance necessarily accepts each old scalar but fails at the site. This
refutes Barcan at $t$.

For any ground $a\subseteq\omega$ let $X_a=K_a$ have both rows $a$. This is
weakly rigid at the root by the common argument. At the site its members
persist by the constant tag. If a site tester necessarily accepts each member,
check one cell $b$ of the mixture, or one factor $U$, with ground representative
$i\mapsto F_i$. For every $n\in a$ the set
$$
                 \{i:F_i(n)=\top_R\}
$$
has quotient value at least $b$, or belongs to $U$, respectively. Intersect
over $a$. The mixture argument uses preservation of countable meets, and
the ultrafilter argument uses a **ground** sequence for this one representative.
Each accepted integer occurs on both root rows. Together with site inclusion
this proves weak inextensibility of the entered $X_a$. Thus $X_a$ is rigid
at the root.

In the mixture case every integer predicate at the site has a ground extension.
In the independent case this follows for **weakly rigid** predicates. Let $Y$
be one with extension $a$. For $n\in a$, persistence gives membership on both
rows of the return value in each factor. For $n\notin a$, the permanent
inequality test against $n$ and weak inextensibility give exclusion. Hence
for a ground representative $f$ of its tag in any one factor $U$,
$$
         a=\{n:\{i:n\text{ belongs to the first row of }f(i)\}\in U\}.
$$
Thus $a$ belongs to the extension by this coordinate alone, even though the
representative was chosen in the product extension. Two coordinates suffice
to conclude that $a$ is ground. In both cases $Y=hX_a$ by
[[coextensive-weakly-rigid-identical|uniqueness at a fixed extension]].

Now apply the [exclusion test](principal-entrances-over-cardinal-ideals.html#common-arguments)
to the rigid power of $X_\omega$ with the ground members $X_{a_i}$.
Use one cell in a mixture or the same sequence in every factor. The tester
has full current row at the site. Every site member is an entered $X_a$,
so passes the test except at most at one index. The power fails inclusion
on the first root row at every index $i$, witnessed by $X_{a_i}$. This refutes
weak inextensibility at the site and hence Rigid Power at the root.

The same test on the entire ground field of predicates of individuals
excludes any inextensible coextension. By weak inextensibility at the root
it would lie below the direct-image predicate, so every site member would
be entered. This refutes Inextensible Comprehension. The direct-image
predicate itself witnesses failure of Tame Rigidity and therefore, by
[[weakly-rigid-power-implies-tame-rigidity|the implication to Tame Rigidity]],
failure of Weakly Rigid Power.
