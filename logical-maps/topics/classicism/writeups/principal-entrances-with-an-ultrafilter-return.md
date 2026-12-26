# A Functional Choice point with strong actual atoms and a nonrigid weakly rigid relation

Fix one nonprincipal ultrafilter $U$ on $\omega$ in the initial ground structure of the [principal-entrance model](principal-entrances-with-generic-returns.html). Carry it along the elementary embeddings. Begin with the same three settings as in that construction. One has natural-number individuals and one ordinary entrance. The other two have singleton individuals and countably many ordinary entrances. The third also has the independent Cohen excursion adding $\omega_2$ reals over a constructible ground. All sets, finite types and ultrapowers below are internal to the indicated set structures.

At a root, a relational entity consists of its current tuple set $Q$, an independent tuple set $V_i$ at each ordinary site, and in the Cohen setting the name for its extension at the forcing site. At an ordinary site the domain is

$$S_\tau(M)=\mathcal P^M(A_S)\times (R_\tau(M)^\omega/U)^M.$$

There is exactly one low return, to $R(N)$ for $j:M\to N=\operatorname{Ult}(M,U)$. On relational entities it projects to the second factor, on individuals it is $j$. Denote this return by $\ell$. The high entrance $h_i$ keeps $V_i$ and the constant return class of the whole root entity. The composite $\ell h_i$ is $j$ at every type. A forcing entrance retains the whole root input as its checked ground return. As in the principal-entrance construction, use the tree of finite histories.

Abstraction and application use the root evaluator and the site evaluator from the linked construction, with equality of low representatives on a set in $U$. Łoś gives their compatibility with the unique low arrow. The ordered algebra of whole relations at an ordinary site is exactly the product of the current powerset and the whole ordered root algebra at $R(N)$. A disparity of low tags is already visible as a difference of whole values at this one successor, and the root separation argument then detects it. At the forcing site the second factor is the whole returned ground algebra. A root has the same coordinatewise order as before. Full comprehension of actual extensions here and below means in the set structure used at that point.

## Giving each entrance a forecast

A fourth setting keeps the root calculations but changes the sites.
With only a return, a site relation can have arbitrary current
extension and bottom return and so be inextensible. We add a test
at each of its children to prevent this.

Use the same constructible ground and Cohen forcing, singleton
individuals and any signature with top relations. On each of the
ordinary and forcing sides, give the root an independent entrance
row for **every finite word** $w$ of naturals, including the empty
word. Use a single name for the array on the forcing side, modulo
forced equality as before. For each word a subset of the argument
domain can be named by its Boolean membership values on a set of
names for the arguments. This bounds the names needed for the array.

At a site of level $l$ on either side, a relation has a tree and a
return tag. The tree assigns each word $u$ a set of argument tuples
at level $l+|u|$, with the current extension at the empty word. Use
the [broad trees of freely branching returns](free-returns.html).
Identify trees agreeing on all rows of a prefix-closed subtree
containing the root and retaining ultrafilter-many children at each
of its nodes. Use $U$ on the ordinary side and a fixed name for a
free ultrafilter in the forcing extension. At level zero keep the
original return tag, an ultrapower class or a checked ground entity.
At positive levels the tag is a whole entity one level lower. For
each relation type first form the root sort and the tree factors
from the lower argument types, then form the site sorts by recursion
on the level.

The direct entrance $h_w$ reads the root array $Q$ as the tree
$u\mapsto Q_{wu}$ at level $|w|$. Its tag is the same input at the
preceding prefix, with the original constant or literal return at
the empty word. In particular **every** $h_w$ is injective. A return
$J$ reads the tag. To rise from a site, take one child subtree and
use the entire parent as the tag. This uses a representative.
Individual columns do not act on the quotient.

For the term calculation use the original root clause at each
word, evaluating the body of an abstract on the transported
parameters and all local bound arguments. At a site use the same
rule up the tree and evaluate the return tag on returned
parameters. At ordinary level zero take the class of the root
evaluations on representatives, and at forcing level zero use the
ground evaluation. The root operation at this type of abstract
is already defined from its proper subterms. Only the tags still
require recursion on the level. Application uses the corresponding
slices.

Changing representatives for finitely many parameters leaves a
common broad tree on which their **whole** shifted values agree.
At a retained node use the subtree there and equality at the
preceding prefixes for its tags. Thus the comparison is uniform
in fresh bound arguments. With the array representatives at $h_w$,
rising along $u$ gives exactly $h_{wu}$, since a return deletes
the last rise. This proves compatibility for the tree rows and
induction on prefixes gives it for the tags, starting with the
ordinary constant sequence or the checked input. This gives
substitution and both conversions as in the two constructions.
Current singletons separate values. H-equivalent bodies give
equal rows at every assignment and equal tags by the same
induction, giving Logical Equivalence.

In particular, inclusion tests all root rows (forced inclusion
of the whole named array). At a site it tests inclusion on a
broad tree and on the return tag. These tests can be made in the
initial ground and its forcing extensions alone. The ordinary
bottom test is the root comparison on $U$-many indices by Łoś,
including when the comparison concerns an entire term. Thus the
description by successive ultrapowers needs no external induction
on nonstandard word lengths.

## Rigid bounds and Gallin comprehension

In all four settings use every independent entrance row, including
every word when forecasts are present. All root entrances are injective on existing entities. Programming the selected outputs on their images gives Functional Choice. Coordinatewise unions, including the forced union of the checked family in the optional Cohen coordinate, give local Boolean Completeness at every relational type. The stagewise prescription of current well-orders gives Modal Well-Ordering. For a current tuple set $E$ use the root relation $K_E$ with extensions at the entrances the exact images of $E$. The proof of local Weak Rigid Comprehension in the principal-entrance model applies: coordinate inclusions for a necessary tester hold after every elementary or literal return and at the final entrance. Any weakly inextensible relation with extension $E$ lies below $K_E$. If $E$ is internally infinite, take a sequence of distinct $a_n\in E$. At an ordinary entrance (the empty word with forecasts), the
entrance extension therefore contains only images of old tuples.
Use a tester full at this site, including its whole tree when
present. For its low tag take the sequence whose $n$th root
relation omits $a_n$ just in the current extension and is full
elsewhere. Each entrance member returns to a constant tuple, so
passes at all but at most one index, hence necessarily. But the
returned extension at the root contains $[a_n]_U\in jE$. The site image fails weak inextensibility. Thus all inextensible root bounds are internally finite, the finite-bound theorem gives local Rigid Power, and Tame Rigidity and Inextensible Comprehension fail. At every site, putting the extension in the current row alone
gives a weakly inextensible representative, since current inclusion
suffices to cover it. Thus Weakly Inextensible Comprehension holds
throughout. Only without forecasts does the bottom return by
itself make such a representative inextensible.

For Gallin Extensional Comprehension, retain $E$ as the actual extension at the root. At an ordinary entrance prescribe the extension on a site tuple $b$ by

$$b\in V_i\quad\Longleftrightarrow\quad \ell b\in jE.$$

This is an internal set in $M$. On representatives it is the condition that the indices at which their entries are in $E$ belong to $U$, using constant representatives of individual arguments. At a forcing site pull $E$ back along the literal return map.
With forecasts first project down the prefixes to level zero.
This prescription works on arbitrary site tuples. A rise retains
its parent, so it preserves the final bottom tag. A prefix return
preserves it too. Along a high step on an old tuple $a$, the displayed test has truth $j a\in jE$, equivalent to $a\in E$. On an arbitrary site tuple it agrees with membership at the next root by its definition. These two statements and their negations hold at all subsequent ground embeddings. Both signs of the resulting relation are therefore persistent in the hereditary sense required by Gallin.

An ordinary entrance omits the scalar with true current bit and bottom return. The root tester omitting just that value at the designated entrance, and otherwise full, witnesses failure of propositional Barcan. Its future omissions continue to miss all transported old scalars by the constant-return tag. Arithmetic Necessitism fails at the throughout-Peano sort $e$ in the one-entrance setting and at $t$ in the sequence settings. Its numerical extension is infinite and cannot be rigid. In the first setting the type $et$ already has enough labels for a current real structure, and $t$ does in the sequence settings. An infinite number part prevents any necessarily real rigid presentation there. These are local failures of Analytic Necessitism. Ordinary Necessity of Arithmetic holds because completed excursions preserve arithmetic. Without forcing the full actual extensions in each set structure and elementarity also give Necessity of Second-Order Analysis. In the Cohen case the ground and forcing site disagree on CH and on the analytical assertion that every real is constructible, using the real-structure labels verified in the [original construction](principal-entrances-with-generic-returns.html).

## Finite Inextensibility at all heights

In the forecast setting consider an inextensible relation $F$
at any site with current extension $E$. For almost all first
columns $n$ the child relation is weakly inextensible. Write
$V_n$ for its current extension. Then $E\subseteq J[V_n]$.
Otherwise, for a missed tuple $x$, take the child tester with
full tree and parent tag full except for omitting $x$ in the
parent's current row. Every member of $V_n$ passes necessarily.
But inclusion fails at the parent since returning the child
relation gives $F$.

If $E$ is infinite choose a lift $y_n\in V_n$ for each good
column with all $J y_n$ distinct. At the parent use the tester
full except that at the one-letter node $n$ it omits $y_n$.
Every fixed tuple necessarily passes, since it can encounter
an omission in at most one first column and the lower tag is
full. Inclusion fails on every broad tree. This is the
[immediate child test](free-returns.html) with a single
return. Thus every inextensible extension is finite. Internal
finite adjunction gives Frege finiteness. The proof works at
every level in the ground and in the forcing extension. Together
with the root bound it gives necessary Finite Inextensibility.

Two other calculations below also apply to this setting. The
diagonal test for failure of necessary Weak Rigid Comprehension
uses the ordinary empty-word entrance with the site tester full
on the entire tree. The Cohen argument uses just the empty-word
forcing row. Its scalar interval is the complete Cohen algebra,
so it is atomless and supplies at least $\aleph_2$ ground labels
still distinguished by checked tags in the extension.

The remaining calculations concern the original three settings
except for those two applications.

## Rigid Power at the sites

Let $G$ be rigid at an ordinary or forcing site, with actual extension $E$ and returned relation $B$ at its unique next root. Write $\ell$ for this return in either case. Then $B_{\mathrm{current}}=\ell[E]$. Persistence gives one inclusion. For $b\notin\ell[E]$, take the site tester with full actual extension and root tag the predicate of differing from $b$. Each old member of $E$ necessarily satisfies it, since all later arrows starting at the returned root are injective on its old tuples. Weak inextensibility excludes $b$ from the returned extension.

Each rigid $X\le B$ at that root admits a rigid site lift below $G$. Give the lift $Y$ the return tag $X$ and the actual extension $E\cap\ell^{-1}[X_{\mathrm{current}}]$. This extension is internal by the ultrafilter test on representatives, or by the literal return at a forcing site. Its direct image is the entire actual extension of $X$. Persistence of $Y$ follows from persistence of $X$. A site tester necessarily accepting every current member of $Y$ therefore necessarily accepts every current member of $X$ past the return, by taking a preimage of each such member. Weak inextensibility of $X$ gives coverage throughout the later cone. Thus $Y$ is weakly rigid at the site, its proper images are rigid, and $Y\le G$ in both coordinates.

Consider a tester necessarily accepting every rigid site subrelation of $G$. The lifts just constructed show that after return it necessarily accepts every rigid subrelation of $B$. The root finite-bound theorem already established Rigid Power at the returned root, so the tester there covers the whole power throughout its cone. This proves weak inextensibility of the power at the site. Persistence is automatic, and its proper image is the rigid root power of $B$. It follows that **Rigid Power holds at every stage** even though Tame Rigidity fails at the initial root.

At that root the predicates of rigidity and weak rigidity themselves both fail weak inextensibility. Any weakly rigid bound with actual extension $E$ equals $K_E$ by uniqueness of weakly rigid coextensions. Its extension at a chosen ordinary entrance on a scalar argument therefore contains only entrance images of ground scalars. The scalar $y$ with current bit true and constant bottom return is outside this image. Its haecceity $H_y$ at the site is rigid and cannot be the entrance image of any weakly rigid root relation. A root tester full everywhere except for omitting this one haecceity at the chosen ordinary extension consequently necessarily accepts every existing weakly rigid, and thus every rigid, root relation. The computation repeats at completed excursions by elementarity. At that entrance the tester omits $H_y$ itself. This refutes Rigid Rigidity and Weakly Rigid Weak Rigidity locally.

## Atoms at each point

Every root self-atom is a current-only singleton. Indeed, any nonempty extension at the entrance would be instantiated there with both its current part and its nonzero return part, so the transported relation would split at that point. A nonzero forcing coordinate has a generic observing a nonempty extension and gives the same split. Once confined to the current coordinate, a self-atom must be a singleton in that coordinate. Such a singleton is strong. On high entrances its image is return-only and remains an atom because the return factor is the entire algebra at the elementary successor. At the forcing entrance the return factor is the literal old algebra. Each completed excursion preserves the corresponding current-only singleton.

At a site an inhabited self-atom must be an atom there and hence a current-only singleton, which dies on departure. A self-atom with empty actual extension is a return-only entity whose unique return is self-atomic. This return is a strong root atom by the preceding argument. The site product order then makes the return-only entity itself an atom, and all its future images are atomic or bottom. Hence **every self-atom is strong at every type and every point**. The current-only true scalar is a strong atom at each stage, giving necessary Strong Actuality. A scalar confined to one ordinary entrance is an atom at the root but splits where it is instantiated, refuting even propositional Self-Atomicity and the converse atom-to-self-atom bridge. Without forcing all root algebras are products of powersets, and the ordinary site is the product of a powerset and an atomic root algebra in its ultrapower. This proves necessary Atomicity at all types. The Cohen coordinate instead gives an atomless principal interval at the root. The calculation with the current-only guards in the [principal-entrance model](principal-entrances-with-generic-returns.html) still gives necessary truth-implies-two-hat-necessity and failure of two-hat-implies-ND at the root.

## Which countable joins survive

With one ordinary entrance and no forcing the scalar algebras have exactly four elements at roots and eight at sites. An ultrapower of a finite algebra is that same algebra. Thus Boolean Completeness at $t$ holds necessarily, Potential Infinity at $t$ fails, and the eight-element Boolean algebra has no principal representation at the four-element root.

Nevertheless Countable Boolean Completeness at all relational types fails at the ordinary site in every setting. In the first setting let $p_n$ be the ground unary relation on individuals supported only on the current root tuple $n$. In the sequence settings take instead the scalar atom supported on ordinary entrance $n$. These are a ground sequence of disjoint atoms. At the ordinary site take the countably indexed family of current-empty relations with the respective constant $p_n$ as return. The full actual extensions supply the numerical indexing graph, using counting sort $e$ in the first case and $t$ in the others.

An upper bound has low tag $z=[z_i]_U$ above each $j(p_n)$, so $\{i:p_n\le z_i\}\in U$ for each $n$ of the ground. Inside that ground choose $k(i)\le i$ maximal with $p_0,\ldots,p_{k(i)}\le z_i$, defaulting to zero when the list is empty. Then $k(i)$ tends to infinity modulo $U$ and $p_{k(i)}\le z_i$ on a member of $U$. The nonzero low atom $[p_{k(i)}]_U$ lies below $z$ and is disjoint from every $j(p_n)$. Removing it gives a strictly smaller site upper bound. This proves the countable-join failure already for a scalar-valued family of scalars in the sequence settings.

Necessary Weak Rigid Comprehension also fails. Choose distinct root inputs $x_n$, using individuals in the first setting and scalars in the other two. At the ordinary site the set of $h_i x_n$ is an actual extension. Any weakly rigid coextension has at its low successor exactly the set of diagonal images $j(x_n)$ of the ground list. Persistence gives one inclusion. For each surplus tuple $b$ the site tester with full actual extension and low predicate $x\ne b$ proves the reverse inclusion by weak inextensibility: all later arrows on old root inputs are injective, so the tester necessarily covers each $h_i x_n$. The diagonal range cannot be an actual extension of the ultrapower. Applying the preceding unbounded-index construction to a representative sequence of putative extensions yields a member $[x_{k(i)}]_U$ distinct from all ground diagonals.

## Possibilism and the signatures

Throughout the sequence settings individuals form a singleton. The uniform finite family of extensional order/field tables bounds the inexact ordinals at every stage, by the same finite rigid-family limit argument as in the [principal-entrance construction](principal-entrances-with-generic-returns.html). Any infinite carrier has internally a countable power-closed subset above this finite benchmark, by full actual extensions, so revised-small Boolean algebras are finite. At roots, ordinary entrance atoms supply every finite Boolean principal interval. At ordinary sites use the constant-germ copies of any ground finite collection of these atoms. The interval they generate has exactly the ground finite powerset: every internal $U$-class taking values among the subsets of a ground finite list has a constant representative modulo $U$. At a forcing site the checked ground return factor likewise preserves finite powersets. The required finite isomorphism graphs belong to the actual extensions. Revised Mathematical Possibilism consequently holds at every stage in both sequence settings. The root sequence cases satisfy necessary propositional infinity, have singleton individuals throughout, and admit the independently movable named ordinary address used in the [principal-entrance model](principal-entrances-with-generic-returns.html).

OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, 27 November 2026.

Forecast construction by GPT-6.3 Astra (OpenAI) in New R-to-T, prompted by
Daniel Kodsi, 25 December 2026.
