# A stack and a retraction using one free ultrafilter

Two ZFC models give Atomicity at every relational type. In the stack, Finite
Weak Rigidity and Finite Inextensibility both hold necessarily, although there
are infinitely many propositions. In the retraction the same two finiteness
principles hold at the root, propositions are necessarily Boolean complete,
and there are infinitely many individuals.

These are variants of [[reduced-power-stack]] and [[reduced-power-retraction]].
The change that gives atoms is to use one fixed free ultrafilter $U$ on
$\omega$ instead of cofinite agreement. We give the direct interpretation of
C, including how to use representatives at an entrance.

The retraction also has a [complete atomless quotient](#a-complete-atomless-quotient).
The interpretation and Functional Choice use only the filter laws.
The proofs of atomicity and the two finite bounds use the free ultrafilter.

## Raw tables

In the stack there is one kind of point. Symbols $H_n$ for $n\in\omega$
and $R$ all go from this kind to itself. In the retraction there are two
kinds $r,s$, with $H_n:r\to s$ and $R:s\to r$, and the model is evaluated
at $r$. Words are composable strings, read from left to right, including
the empty word $\epsilon$. In both constructions erase $H_nR$ wherever
it occurs. This gives a unique reduced word, by scanning from the left,
popping the last entrance upon a return if there is one to pop. In
particular reduction respects concatenation.

A broad tree of words from a given kind contains the empty word, is closed
under prefixes, and at each retained node includes the $R$-child if legal
and a $U$-large set of $H_n$-children if legal. A finite intersection of
broad trees is broad, and the continuations on such a tree after a retained
word form a broad tree too. Trees here are on unreduced words.

Let the individual domain be a singleton in the stack, and $\omega$ at
both kinds of the retraction. All shifts on individuals are identities.
Recursively, for a relation type $\tau=\sigma_1\ldots\sigma_l t$ let
$A_b=\prod_i D^b_{\sigma_i}$ at each kind $b$, with a single empty tuple
if $l=0$. A raw table $P$ from kind $a$ assigns to every word $w:a\to b$
a subset $P(w)$ of $A_b$, depending only on the reduced word. All such
tables are allowed. Elements of $D^a_\tau$ are tables modulo equality
of the entire subsets on some broad tree. The current extension is
$P(\epsilon)$. Thus every subset of the current argument domain is
represented. Truth means the current extension contains the empty tuple.

Write $P_w(v)=P(wv)$ for the shifted raw table. If two representatives
agree on a broad tree, their shifts represent the same entities at every
retained word, by the continuation property. Therefore $j[P]=[P_R]$
is well defined when $R$ is legal. Shifting by a particular $H_n$ can
depend on the representative, but shifts by $H_n$ are well defined
together modulo $U$. Exactly for each representative we have
$j[P_{H_n}]=[P]$.

## C and the meaning of necessity

Choose raw representatives of the finitely many parameters. At each
word $w$ let $g_w$ be the assignment of the classes of their shifts.
Changing representatives preserves this assignment on a common broad
tree. All constants of the signature can use a fixed individual or
a full relation. Logical constants are interpreted by their usual
current extensions at the ending kind of each word. Thus identity is
the diagonal of the whole domain, Boolean operations test current
truth, and the universal quantifier tests fullness of the current
extension. Identity defined via predicates gives the same diagonal
since all current subsets occur.

For application of $[P]$ to $a$, use at $w$ the section of $P(w)$ at
the shift of $a$ there, leaving all remaining argument places free.
For $\lambda x.M$, put $(a,\bar b)$ in its table at $w$ iff $\bar b$
is in the current extension of $M$ evaluated at the ending kind
under $g_w[x:=a]$. The test uses all $a$ of that kind. This is a recursion
on terms simultaneously at all kinds. The tables respect reduction,
and changes of representatives leave entire sections unchanged on a
common broad tree, uniformly in the newly supplied arguments.

More explicitly, the raw table computed for a term shifts at $w$ to
a representative of its value at $g_w$. For variables this is the
definition, and for constants the ending kind supplies the same
table. In the application clause use the computed representatives
of both terms, so that the section at $wv$ is precisely the section
at $v$ with those representatives shifted by $w$. In the abstraction
clause the two assignments for the body at $wv$ coincide when shifted
representatives are used, since $(P_w)_v=P_{wv}$. This proves the
assertion by induction, with arbitrary alternative representatives
giving the same classes. It also proves substitution by induction,
using the shifted representative of the substituted term at an
abstraction. For beta, the section at $w$ of the abstract applied to
$a$ is the current extension of the body with the shifted value of
$a$ substituted, hence the word-$w$ extension of that body's value.
For eta the section at each possible new argument reconstructs the
original extension at $w$. Thus H has its ordinary classical truth
conditions at both kinds and the conversion laws hold. H-equivalent
formulas agree at every shifted assignment with arbitrary further bound
arguments, so their abstracts are identical. This verifies Logical
Equivalence and hence C.

Since $\Box\phi$ is $\phi=\top$, it holds iff $\phi$ holds under
$g_w$ at every word on some broad tree. In particular $P\le Q$ amounts
to inclusion of the sets at the words of some broad tree. A closed sentence
true at every kind is necessary. A relation is finite exactly when its
current extension is externally finite. The standard successor iterates
of zero count the ordinary finite sizes by induction, and the current
set of these denotations has a predicate and is inductive, so every
finite cardinality is among them.

## Atomicity

In the stack reduced words have the form $R^m H_{n_1}\ldots H_{n_l}$.
For each $m$ one can take the layer of extensions on the pure entrance
strings following $R^m$, including the empty string. The quotient on
these layers is independent for each $m$, using agreement on a broad
tree of pure entrance strings. Indeed, any broad tree of mixed words
restricts to such a tree after each $R^m$. Conversely, given such trees
$T_m$, keep the mixed words every prefix of which reduces to $R^m H_s$
with $s\in T_m$, writing $H_s$ for the string of entrances. This is
broad. A return either shortens $s$ or moves to the next layer's empty
string, and the permitted next entrances have indices in $U$.

For a fixed tuple domain $A$, let $L$ be the Boolean algebra of one
layer. There is an order isomorphism
$$
 L \simeq \mathcal P(A)\times (L^\omega/U)
$$
by taking the current extension and the sequence of sublayers under
the immediate children. In one direction restrict the tree at each
retained child. In the other direction attach a witnessing tree below
each of a $U$-large set of children. Any prescribed root and sublayers
can be assembled by attaching raw representatives.

Suppose a layer has no atom below it. Its current extension must be empty,
since otherwise we could retain a singleton there and zero elsewhere.
Also $U$-almost every child sublayer has no atom below it. Indeed if
$U$-many had an atom below them, put such atoms at those children,
zero at the others, and zero at the root. This is an atom below the
layer, since a subelement is zero or the chosen atom at almost every
one of those children, and the ultrafilter selects one alternative on
a large set. Keeping all children with no atom below them recursively
therefore gives a broad tree of empty extensions. The layer was zero.
Thus $L$ is atomic. The product over $m$ is atomic by using just one
nonzero factor. There are infinitely many propositions already by the
different choices of $m$ for an isolated nonempty extension.

In the retraction the reduced words at $r$ are $\epsilon,H_n$, and at
$s$ they are $\epsilon,R,RH_n$. The same tree argument (or the rules
for the two outgoing kinds directly) gives the Boolean algebras
$$
 D^r_\tau\simeq\mathcal P(A_r)\times \mathcal P(A_s)^\omega/U,
 \qquad D^s_\tau\simeq\mathcal P(A_s)\times D^r_\tau .
$$
In particular, after selecting a large set of allowed $H_n$ at the
root, repeat that restriction on each new visit there after a return.
The ultrapower factor is atomic by choosing singletons inside nonempty
extensions on a large set and applying the same ultrafilter dichotomy.
For propositions the two domains have respectively four and eight
elements, since $\mathbf 2^\omega/U=\mathbf 2$. Both Boolean algebras
are complete. Hence in the retraction both Atomicity at all types and
Boolean Completeness at $t$ are necessary, and in the stack Atomicity
at all types is necessary.

## Finiteness at a point with entrances

Apply the [two finite bounds](return-series-forecasts.html#the-two-finite-bounds) at the unique kind of the stack or at $r$ in the retraction. The first entrances $H_n$ give $P=1$, since $H_n R$ cancels. The required tester on return can omit a tuple at exactly the reduced word $R$. Every path reducing to this word acts on tuples just by return. The other tester omits one tuple at each selected reduced word $H_n$ and is full elsewhere. In the stack discard the negligible set of offending first indices in layer zero and use the broad tree construction above. In the retraction exclude those indices on every entrance from $r$. This covers words with cancellations. Thus both finite bounds apply here. In the stack they are necessary since there is
only one kind. The retraction argument for these principles is local
at $r$. Finitude fails in the stack by the propositions, and in the
retraction by the individuals.

## Functional Choice at the root of the retraction

Use the [section argument](reduced-power-retraction.html#functional-choice) with the return as decoder. The root normal forms are $\epsilon,H_i$. The return recovers each fixed input at every index on representatives, and the required rows are unrestricted. The filter laws suffice.

### A complete atomless quotient

For the plain retraction take a common singleton domain of individuals
and replace $U$ by **any proper filter** on a nonempty set $I$.
Agreement on a broad tree is still preserved by finite intersections and passage
to the continuations of a retained word. These are the only filter
steps in the interpretation above. The same prescription by sections
gives Functional Choice, since each individual input is recovered
exactly by the return. Use the sole individual and the top relations for names.

Let $L$ be any nontrivial complete Boolean algebra. By the
[Boolean quotient construction](universal-boolean-retraction.html#the-boolean-quotient)
take a surjective Boolean homomorphism $\pi:\mathcal P(I)\to L$,
where $I$ is its Stone space. Take $\pi^{-1}(1)$ as the filter. For
propositions, equality on a large set now means equality of the
$\pi$-images of the sets of true entrance indices. The root has its own
bit and this quotient. The site has one more bit and the entire root
value on return. Thus their orders are respectively
$\mathbf 2\times L$ and $\mathbf 2\times\mathbf 2\times L$.
Both admit all joins, so propositional Boolean Completeness is necessary.
Taking $L$ to be the regular opens of Cantor space gives a nonzero
interval below $(0,1)$ with no atoms at the root.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 26 December 2026.

## An infinite rigid property at the site of the retraction

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.

Take $a=\bot_{et}$ at $r$. At $s$ let $b_n=(\{n\},a)$ for $n\in\omega$,
and take the property of type $(et)t$
$$
 F=(\{b_n:n\in\omega\},H_a),\qquad H_a=\lambda x^{et}.\,x=a .
$$
The two coordinates at $s$ are independent. This property is infinite by
the current-extension calculation above.

Every nonempty word from $s$ starts with the return $R$. There $F$ becomes
$H_a$ and every $b_n$ becomes $a$, so each member persists. If a tester $X$
necessarily accepts every current member separately, it includes them now.
By the test on $b_0$ alone, $jX$ necessarily accepts $a$ at $r$, hence
$H_a\le jX$. Attaching the witnessing broad tree after $R$ gives $F\le X$.
Thus $F$ is weakly rigid at $s$. After the return its haecceity is rigid
by the haecceity lemma, giving weak rigidity necessarily there. Consequently
$F$ is rigid at $s$.

The closed universal instance of Finite Rigidity at $(et)t$ therefore
fails at $s$. Every broad tree from $r$ retains a $U$-large set of first
entrances to $s$, so its necessitation fails at $r$.

## Adding a stack at the site

We can force both finiteness conclusions at **both** points while keeping
the four propositions and Functional Choice at the root. Add the stack
to the site of the retraction. Write $E_i,R$ for the entrance and return
of the retraction, and $H_j,J$ for those of the stack. Read paths as
before, from left to right. Impose
$$
 E_i R=1_r,\qquad H_j J=1_s,\qquad
 E_iH_j=E_iJ=E_i,\qquad H_jR=JR=R.
$$
The reductions terminate and are confluent. In the only overlaps,
$E_iH_jJ$, $H_jJR$, $E_iH_jR$ and $E_iJR$, either order of reduction
gives the same result. The root normal forms are $\epsilon,E_i$.
At the site we have the stack forms $J^aH_{i_1}\cdots H_{i_k}$ and
the additional forms $R,RE_i$.

Individuals at the site are the natural numbers, with identity loops.
At the root use the same domain or just $\{0\}$. The entrances are
inclusions and the return is the identity or constant zero as appropriate.
Individual names denote zero and relational names denote top.

Use the same raw tables and broad trees on unreduced words. At every node
retain all legal returns ($R$ or $J$) and a $U$-large set of the legal
entrances. Thus finite intersections and subtrees at retained words still
work. The new equations respect composition and act as identities of
the individual maps they compare. Consequently at words with the same
normal form the shifted assignments agree, and the tables for terms
respect the reductions. As in the verification of C above, agreement
of a finite tuple of representatives on one broad tree gives agreement
of the shifted assignments there independently of every fresh argument
to a binder.

The root product calculation is unchanged. At the site the algebra at
each relational type is the product of the stack algebra on the local
tuple domain with an independent copy of the root algebra. Indeed,
restrict a witnessing broad tree to the stack and to the subtree at
$R$. Conversely follow a stack tree up to the first $R$, then keep
only indices $i$ witnessing root agreement at every $E_i$ and keep all
stack letters. After the first $R$ the normal form is always $R$ or
$RE_i$ for such an $i$. This proves the product description and thus
necessary Atomicity by the same argument as above.

The Functional Choice construction at the root uses only $E_iR=1_r$
and the root normal forms, so it still works. For the two finiteness
tests apply the entrance argument above with $E_i,R$ at the root and
$H_i,J$ at the site. The tester omitting one tuple at the reduced return
tests all such words, since their action on the supplied representative
is exactly the return. For the diagonal tester discard the offending
indices at **every** node using that entrance family. A word reducing
to the corresponding single entrance must contain that letter, since
every reduction just deletes letters. Hence a fixed original tuple
still passes on a broad tree. This proves necessary Finite Weak Rigidity
and necessary Finite Inextensibility.

At the site the mandatory $J^a$ distinguish infinitely many propositions.
Both points can reach the site. The standard numeral intensions are
admitted as a current field by fullness, and transport takes each standard
numeral to the same numeral at the endpoint, since the defining terms
commute with shifts. Thus for either counting type every number has a
possible instance, giving necessary Potential Infinity. The site witnesses
Possible Infinity for both types. The root has only four propositions,
and in the singleton case only one individual. In the fixed case the
individual domain is infinite at both points. Even with just one
root individual there are infinitely many individual properties at
the root. Keep the current extension empty and at every entrance take
the singleton of the same chosen natural number. Distinct choices
differ on every entrance column, and full current extensions witness
infinitude of this type. In contrast, without the
added stack even the site has only eight propositions. The ninth numeral
has no possible instance there or at the root.

In the fixed and growing cases the root also has Gallin Extensional
Comprehension. For a current extension $X$ use $R^{-1}[X]$ at every
entrance, constant on stack moves. Each original tuple comes back
unchanged. On a new tuple each stack move preserves its return,
since $H_jR=JR=R$, and the next return tests exactly $X$. Thus
membership and its complement both persist, including after repeated
excursions.

GPT-6.3 Astra (OpenAI) in New R-to-T, prompted by Daniel Kodsi, 26 December 2026.

## Symmetries of the two-level construction

Keep the stack at $s$ and the retraction from $r$. In the two settings
below the same avoidance argument proves Finite Weak Rigidity and Finite
Inextensibility at both sites. The only extra obligation for that
argument is to ensure admission of the testers. In both settings use
top relational names.

### Finite orbits

Take countably many pairs and a named fixed point at both sites.
All individual maps are identities. The independent flips act
on the arguments of each row, leaving the paths fixed. Require
each whole raw table to be supported by finitely many pairs.

Shifts inherit support, the quotient is equivariant and every supported current subset has a name. For a term table the union of supports of the finitely many raw parameters suffices. The fresh arguments in abstraction are permuted over the whole admitted domain. Thus the same representative, substitution, conversion and Logical Equivalence checks prove C. Every tuple has finite orbit. The set of actual standard numeral denotations is invariant and available as a current predicate, so finite extensions are counted correctly by ordinary finite adjunction and there are no further numbers.

**Omitting orbits.** At either site consider an infinite current extension. Choose a support for its table. The extension contains infinitely many distinct orbits under the subgroup fixing that support, since each orbit is finite. In the omission argument above take one actual tuple from each such orbit. The proof of eventual presence in the return images uses only one tuple at a time. In the inextensibility case its single-tuple omission tester is supported by adding that tuple's finite support. Thus for almost every entrance index one can take the greatest index up to it of an orbit met by the return image. This index tends to infinity modulo the ultrafilter. At the corresponding entrance omit **all** tuples returning to that orbit, with no omissions if there is no such index, and keep all other reduced words full. This uses just the starting support. Every fixed tuple passes necessarily by discarding at every occurrence the small set of indices assigned its orbit. The tester still misses a member of the transported extension on almost all first entrances. This proves necessary Finite Weak Rigidity and necessary Finite Inextensibility.

**Plenitude.** A functional graph at the root determines an actual map f commuting with the subgroup fixing a finite support for the graph. Every root entity has a representative fixed by its whole stabilizer in this subgroup. Indeed an arbitrary representative has only finitely many translates. The ones representing the same entity have identical current entry and agree on entire entrance entries on a common large set of indices. Keep exactly the indices at which they all agree, and put the empty entry elsewhere. This set of indices is invariant under the stabilizer and the resulting representative is fixed by it. The argument uses that the only reduced root addresses are the empty word and the single entrances.

Choose these representatives of f(x) equivariantly by taking one x per input orbit and translating, since each stabilizer of x fixes f(x). Give the representing operation the required current sections. On the ith entrance at input u give it the ith entry of the chosen representative for f(Ru), where R is the return. This is one supported table. Since every input transported on entrance i returns to itself, the corresponding section agrees with the chosen output at every entrance. Thus the operation gives literal equality, as required by Plenitude.

**Failure of Relational Choice.** The invariant relation asking a property of individuals for one of its current members, with fixed default when empty, has a name. For a fresh pair outside the support of a proposed selector use its property with that current extension and all other reduced entries empty. Its own flip fixes the input but neither permissible answer. The equivalence with the pairs and one singleton also has no transversal. Thus Relational Choice, Functional Choice and Transversal Choice fail at the root.

### Reversible moves at the root

Take one individual at each site. Keep the notation $E_i,R$ and
$H_n,J_0$ for the two entrance and return pairs. Add free group
loops at $r$.
The group G is the free product of copies of the two-element group, with generators $a_{b,j,d}$. Here b is a block among uncountably many, d is a bit and j ranges over a fresh copy for each block of the order
$$
 J=(\omega_1^*+\omega_1)\times\mathbb Q
$$
in lexicographic order. Every countable subset of J is bounded above and below. Its automorphisms act transitively, by isomorphisms of bounded countable dense open intervals extended by the identity elsewhere. The external symmetries act independently in each block by order automorphisms on j and a flip $\pi_b$ of d.

Read paths from left to right. Keep $E_iR=1_r,\ H_iJ_0=1_s,\ E_iH_n=E_iJ_0=E_i,\ H_nR=J_0R=R$, writing $J_0$ for the stack return. Add only the involution equations. These disjoint reductions give the same normal form check as above. Root forms are $g,gE_i$. At s they are pure stack forms, $Rg,RgE_i$. Group steps are mandatory in the broad trees. Thus at the root equality means exact agreement on each g and agreement of whole entries for ultrafilter-many i separately at each $gE_i$. Indeed for sufficiency retain the indicated large set at every visit to each group word, including repeated visits. Root shifts by g are well defined and invertible on classes.

At each relational type take the same raw tables of extensions as for the preceding stack construction, with the following restrictions. A supported table is invariant under symmetries fixing countably many blocks pointwise including their bits. The action reindexes loop words and relabels argument tuples. Require support of the whole table and each entry. On the root part (also after R from s) require the following for every group residual x and block b.

* At sufficiently high j both generators in b fix x literally, and all but countably many blocks fix x by all their generators.
* At sufficiently low j both corresponding residuals $x_{a_{b,j,d}}$ are literally fixed by $\pi_b$.

These requirements concern the entire raw residual. They persist after shifts since at a root the next group residual is again among those tested. At a positive site shifted data after R have the projected root residual prescribed by the normal form. The rules are invariant under the external symmetries. Countably many tables have common supports, and at any fixed block and tuple of group residuals the countably many upper and lower bounds can be taken together.

For C use the table clauses on shifted classes. The logical constants have their usual invariant rows, the signature uses the unique individual and top relations. A common support for the finitely many parameters supports the resulting table. At a particular entry the shifted parameters are supported, and abstraction is equivariant because the entire argument domain is permuted. At any group word, a high generator fixing the residuals of all parameters fixes the output residual. At low generators in a fixed block the shifted parameters are all fixed by the flip, so the same holds for the computed residual, including the rows on fresh arguments. Shifting is concatenation and the term tables respect all reductions. Agreement on common broad trees, substitution, conversion and Logical Equivalence therefore follow as in the preceding stack construction. In particular no intersection of trees over bound arguments is used. Standard numeral denotations are fixed by every symmetry. Their set can be given a constant table on group words and empty entrance entries, or a current row alone at s. Thus the finite counts agree with ordinary counts.

Every root word has a continuation recovering its starting data, via R if needed and then the inverse group word. For arbitrary representatives, equality at the endpoint would imply equality at the root by these mandatory moves. Hence ND at the root.

#### Why infinite relations fail the two tests

At s the original argument is unchanged. Both testers localized to a pure stack word have constant full root part, and the countably many entries have a common support. At r write $g x$ for shifting an actual tuple x by g. Take an infinite current extension of F and distinct members $x_n$. For either weak rigidity or inextensibility, for each n separately, the return image of the entrance extension at $E_i$ contains $x_n$ on a large set of i. For weak rigidity use weak persistence. For inextensibility apply weak inextensibility after the entrance. If the image missed $x_n$, use the tester at s full except at $Rg$, where it omits $g x_n$ for each g. This is allowed by using representatives of $x_n$ and the two restrictions on their group residuals. Each actual member at the entrance passes necessarily, by invertibility of g after the return. Inclusion fails on R.

As before choose the greatest $n(i)\le i$ with that return hit, if there is one. It tends to infinity modulo the ultrafilter. At r take a tester full except at $gE_i$, omitting every tuple returning to $g x_{n(i)}$ whenever the index is defined. For each g the countably many shifted tuples have common bounds as above, so this tester is supported, stabilized high and fixed by the appropriate flip after low moves. The omitted set is defined by the equivariant return map, with no choice of an entrance lift. For each fixed old tuple remove the small set of i assigned to it at every entrance. It passes necessarily because g is invertible. But inclusion fails on a large set of first entrances. This proves both finiteness laws throughout.

#### Why the labels admit no transversal

Fix b and $c\in J$. Form a deterministic table with two starting states $x_0,x_1$ and two auxiliary states $y_{j,0},y_{j,1}$ at each $j<c$. The generator $a_{b,j,d}$ for $j<c$ exchanges $x_e$ with $y_{j,e\mathbin{\mathrm{xor}}d}$ for both e and fixes all other states. All remaining generators act trivially. The external flip exchanges the starting states and fixes all auxiliary states, conjugating each generator to the one of opposite bit. At any auxiliary state all sufficiently low generators stutter and at either starting state they lead to flip-fixed auxiliary states.

Use false at both starting states, bit k at $y_{j,k}$, and empty entrance entries everywhere. This gives two permitted scalar tables $q_{b,c,e}$ starting in $x_e$, supported by b. The flip changes e, and order automorphisms change c accordingly. Different cuts are distinguished by testing one letter between them with a suitable bit. The two bits at a cut are distinguished below it. Thus the fields
$$
 S_{b,e}=\{q_{b,c,e}: c\in J\}
$$
are disjoint, interchanged by the flip and invariant under all order automorphisms. Each is an admitted extension. Use the same machine for any one fixed c with outputs $S_{b,e}$ at the two starting states, empty at every auxiliary state and on entrances. The extra choice of c is permitted for a private name.

A proposed transversal has a countable block support. Take b outside it. Its uniquely chosen name Z for $S_{b,0}$ must be fixed as an object by every order automorphism in b. For a representative, high generators fix it. By conjugation and transitivity every generator there fixes Z as an object. Choose a low one for that representative. The residual it gives is flip-fixed, so Z too is flip-fixed. This contradicts disjointness of the two extensions.


### Counts in the two symmetric settings

In either setting the numeral denotations are fixed by the external
symmetries. Their collection is an admitted current predicate, as
above. The scalar tests isolating the mandatory words $J_0^a$
at $s$ still have empty support and have empty root part, using
$J$ in the finite-orbit setting. Thus the same argument for Possible
Infinity and necessary Potential Infinity at $t$ applies.
