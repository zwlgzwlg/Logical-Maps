# One principal entrance with lifted operations on return

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 26 December 2026.

The root $R$ can prescribe the whole output of a function at each input. The
site $S$ remembers this input even if two inputs have the same extension there.
What changes across the three cases is how the site compares return values.

| Return values | What the comparison achieves |
|---|---|
| [Finite Boolean mixtures](countable-exceptions-on-return.html) | Complete propositional orders and Modal Well-Ordering without Rigid Power |
| [Independent coordinates](countable-exceptions-on-return.html#independent-returns) | Complete **atomic** propositional orders without Rigid Power or Intensional Choice |
| [Functions of a Cohen real](cohen-return-with-countable-readings.html) | Countable joins at every relational type at both points, with a change of analysis |

With an additional [embedding hypothesis](elementary-returns.html) the
same section and abstraction equations give complete orders at **all**
relational types at every point. The embedding can add an individual on
return. This is enough to defeat Inextensible Comprehension.

## The domains

Work in a ground universe of ZFC at $R$ and in a set forcing extension at $S$.
For finite mixtures the forcing is trivial. If a group of forcing automorphisms
is specified, second rows must have names invariant up to forced equality. In the
other cases allow every name. All statements about a site are made by forcing,
with the generic $G$ used to display the interpretation.

For each nonempty ground set $X$ use a set $D(X)$ of return values in the
extension. Its defining data are invariant. Each $x\in X$ has a distinct constant
copy $\delta x$. Ground finitary operations lift to these sets preserving constants,
projections and composition. In the three cases the operations act pointwise on
ground functions. The particular comparison of representatives is given in each
case below.

Use individuals $\omega$ on both sides, with entrance $h$ the identity and
return $j(n)=\delta n$. At a relation type $\tau$ let $A_R,A_S$ be the products
of the lower argument domains, using a singleton for the empty product. Take
$$
\begin{aligned}
 R_\tau&=\{(E,P): E\subseteq A_R,\ P\text{ an admissible name for a subset of }A_S\},\\
 S_\tau&=\mathcal P(A_S)\times D(R_\tau),\\
 h(E,P)&=(P[G],\delta(E,P)),\qquad j(V,z)=z.
\end{aligned}
$$
In the first line use names forced to be subsets, modulo forced equality.
There is a set of classes. On a set of names covering the lower tuples record
the Boolean values of membership, which determine the class. Such covering
sets are available from any name for the domain. The second line then uses the
first line as a ground set. This recursion needs no simultaneous choice of
representatives invariant under the group.

The first rows are unrestricted current extensions. The equality $jh=\delta$
holds at every type, so the entrance is injective.

## Evaluating terms

The calculation also works for [an entrance in the opposite
direction](reverse-cohen-entrances.html), with the root in the extension.
It uses three facts.

* A root relation is determined by its current row and its forecast. The
  latter is compared by forced equality here, or by equality of whole rows
  on a large set in the product version.
* Site relations have a current row and a tag. Operations lift to tags
  preserving constants, projections and composition.
* For each fixed tuple of root parameters, applying a lifted operation to
  the entering tags gives the tag of the result. Here this is $jh=\delta$
  and preservation of constant copies. In the product version the equation
  holds on a large set for each tuple separately.

Write the equations for one site. In the product version read the entrance
equation modulo the ultrafilter and the return equation at each index.

At $R$ take sections of both rows, at the supplied input and at its entrance
respectively. At $S$ take the current section and apply the lifted root
application to the tags. For abstraction, first compute the two current body
extensions. At $R$ use the first extension and the name for the second on
entered free parameters and **all** local bound arguments. At $S$ use the
current extension and lift the resulting root abstraction operation to the tags
of the free parameters. Thus the only evaluations required before forming the
root abstract are of proper subterms.

For each logical constant $L$ take $L_R=(L_R^0,L_S^0)$ and
$L_S=(L_S^0,\delta L_R)$ with the usual local tables, taking the name in
the second root coordinate (the row sequence in the product version). Equality compares whole objects and quantifiers
range over the entire current domain. The signature constants may use zero
and full relations. The forcing theorem supplies the names. In the case with
symmetry the site definitions use only invariant data, entered parameters and
ground sets as check parameters. In particular a ground class of names used as
a label is a check parameter. Each second row formed this way is invariant.

Two identities verify the interpretation. If $u_R,u_S$ are the evaluation
operations for a term, then
$$
       u_S(h\bar a)=h(u_R(\bar a)),\qquad
       j(u_S(\bar b))=D(u_R)(j\bar b).
$$
For application use the section rules and preservation of composition.
For abstraction the second identity is the rule for its tag. On entered
inputs the third fact identifies that tag with the tag of the result,
and the current extension is
the prescribed second row. This proves the first identity. Logical constants
satisfy both by construction. Substitution now follows by induction. For
beta, apply the entrance equation for the body to the supplied argument.
If the body is relation-valued, the equation identifies the **whole**
relation on that argument. For eta, the sections over all local arguments
recombine into the original forecast row. These root identities lift to
the tags. Full current singleton tests
distinguish unequal objects. For Logical Equivalence, H-equivalent matrices
agree under all assignments at both kinds of point. Their abstracts thus
have equal first rows and equal forecasts in the indicated sense. This root
identity gives equality on site tags as well. This verifies C.

## Prescribing a selector

Suppose a function $F$ selects whole output relations at the root.
The first row of the desired operation is determined by their current
extensions. It suffices to give **one admissible forecast table** whose
section at the entrance of each fixed $x$ equals the forecast of $F(x)$
in the comparison used for root rows. Indeed application then gives
$F(x)$ in both coordinates. In particular a product requires one large
set per input, with no need for a common large set.

For principal entrances prescribe the section separately at each entered
input and use empty sections elsewhere. Injectivity gives consistency,
and these prescriptions have a single name, invariant when required.
For the reverse entrance this method would allow a new table at a ground
site. There a [condition deciding the forecast](reverse-cohen-entrances.html#functional-choice-at-the-root)
supplies the required row for each input.

## Order and Choice

Return now to the three principal entrances. A box tests whole equality to top. In particular a sentence true at the root
and forced true at the site has value top at the root. By comparing intersection
with its first operand, root inclusion is inclusion on both rows, forced in
the second. Site inclusion is current inclusion together with lifted root
inclusion on the tags. For the latter test the lifted comparison bit must be
the constant one.

* **Boolean Completeness and Functional Choice at the root.** For joins take
  unions in both rows. The name for the second union is invariant for a
  ground family of invariant names. For Choice take one whole allowed output
  per input by ground choice and apply the selector argument above.
* **Distinctness and comprehension.** Injectivity makes distinctions between
  root objects necessary. For any ground tuple set $E$ take
  $K_E=(E,h[E])$, using the name for the direct image of the checked set.
  Members persist, and every tester necessarily accepting each member includes
  both rows. This gives weak rigidity at the root. At the site an arbitrary
  current extension with bottom tag is weakly inextensible, giving necessary
  Weakly Inextensible Comprehension at the root.
* **Modal Well-Ordering with unrestricted names.** Choose a well-order at
  the root and a name for a well-order of the full site domain. The two rows
  give a necessary well-order. The invariant-name requirement in the independent
  case prevents this last choice.
