# An ultrapower limit behind an intermediate site

The distinction between two kinds of access to an ultrapower makes it possible to combine weak rigid comprehension with necessary Barcan, Boolean completeness and the finite-height modal principles, without arithmetic necessitism. At the root the ultrapower coordinate is determined by a sequence of classical coordinates. At an intermediate site the ultrapower can be tested independently of that sequence.

## The hierarchy

Fix a nonprincipal ultrafilter $U$ on $\omega$. Let $A$ be the full classical type hierarchy on $\omega$, and let $B=A^\omega/U$ be its many-sorted ultrapower, including application and truth. In particular, the relations of $B$ are the internal relations, not all external subsets of its domains. Write $A_\rho,B_\rho$ for the respective sorts.

Use a partial order with root $r$, incomparable terminal sites $a_i$ for $i\in\omega$, and a further branch $r<s<b$. There are no other strict comparisons except $r<b$. Use one arrow for each comparison, including the identities. Put a copy of $A$ at each $a_i$ and $B$ at $b$.

Individuals at $s$ are $B_e$, with identity transport to $b$. At $r$ they are $A_e^\omega$, with coordinate projections to the $a_i$ and the quotient map to $s$ and $b$.

Recursively, for a relational type $\tau=\bar\rho t$, write $D_u^{\bar\rho}$ for the product of the argument domains at $u$. The empty product is a singleton, so the construction includes propositions. Set

$$D_s^\tau=\mathcal P(D_s^{\bar\rho})\times B_\tau,$$

$$D_r^\tau=\mathcal P(D_r^{\bar\rho})\times\mathcal P(D_s^{\bar\rho})\times\prod_{i\in\omega}A_\tau.$$

At either nonterminal site the first coordinate is the current extension. The transport of $(E,F,(X_i)_i)$ from the root is

$$a_i:X_i,\qquad s:(F,[X_i]_U),\qquad b:[X_i]_U.$$

Transport from $s$ to $b$ takes the second coordinate. This defines the domains by type complexity, since only argument domains enter the powersets. It also gives exactly the required composite along $r<s<b$.

Use constant zero sequences for individual names and top relations for relational names, with their transports throughout. These interpretations work simultaneously for the standing signature; nothing depends on distinguishing names.

## Interpretation and closure

Interpret application by taking sections, at every accessible site, of the relation's extension there at the transported arguments. For a fully applied relation this gives its truth value at each site. Interpret the logical operations by the usual local classical clauses, quantifiers over the local domains, and necessity over all outgoing arrows with transported assignments.

Here the restriction on the last coordinate requires a closure check. At the terminal sites the interpretation is classical, and the ultraproduct satisfies Łos's theorem for the many-sorted hierarchy. This applies also to formulas with higher-type quantifiers. Modal operators at these sites reduce to the identity. In particular, with parameters represented by sequences, the extension defined at $b$ is the internal relation represented by the sequence of extensions defined at the $a_i$. The same assertion for sections follows from ultraproduct application.

For abstraction at $s$, take the extension defined on all current argument tuples and the relation defined at $b$ with the transported parameters. Both coordinates are allowed. For abstraction at $r$, take the defined current extension, the extension defined at $s$ on **all** its tuples, and the defined relations at the $a_i$. The required extension at $b$ is exactly their ultraproduct by the preceding terminal calculation. This proves closure inductively, including partial applications and abstractions with relational outputs. In particular, the unrestricted extension at $s$ is not required to be an ultraproduct. The constraint concerns only its subsequent value at $b$.

Application and abstraction commute with restriction to the future cone, giving the usual beta and eta interpretations. Literal identity is distinguished from current coextension: different coordinates of a relation are detected by application at the corresponding site, and conversely agreement on all tuples at all accessible sites gives equality of the displayed data. At $b$ the latter assertion is internal extensionality by Łos's theorem. Current predicates can also separate distinct local entities: at the nonterminal sites current extensions are arbitrary, and both classical hierarchies have singleton predicates. Thus the identity tests do not identify distinct entities merely because their current extensions coincide.

## Barcan and the modal principles

Every transport is onto at every type. For the map to $s$, prescribe its current coordinate and choose representatives of its $B$ coordinate independently. For the maps to the $a_i$ prescribe the indicated coordinate, and for the map to $b$ use representatives. The claims for individuals and for $s<b$ follow directly from the definitions.

Consequently, whenever all current arguments necessarily satisfy a predicate, every argument at any accessible site satisfies its transported predicate: lift that argument along the specified arrow. This proves Barcan at every site and every type, including individuals.

Every site has a terminal successor, allowing the identity at a terminal site. There every proposition is settled, proving McKinsey throughout. The order has finite height and is antisymmetric. For a proposition true at a given site, choose a maximal accessible site where it is true. Any subsequent failure is permanent, which proves Grz. Neither argument requires arbitrary sets of sites to be propositions.

## Boolean completeness at the root

At relational type $\tau$ the entailment order at the root is precisely the componentwise inclusion order on the three displayed factors, using the classical extension orders on the $A_\tau$ coordinates. Indeed, these comparisons are necessary by inspection of the respective sites. They suffice because coordinatewise inclusion implies inclusion of the ultraproduct relations at $b$.

The displayed factors are complete Boolean algebras, so their product has arbitrary meets and joins. In particular, for the current extension of any admitted property of $\tau$-entities, take its componentwise meet or join. This gives the required root entity and the required universal bound property. One must not independently prescribe the intersection or union of the transported family at $b$: the value there is forced by the root coordinates. The order calculation is what justifies the bound. This proves Boolean completeness and, without any restriction on the counting type, countable Boolean completeness.

## Weak rigid comprehension

Recall the local tests for weak rigidity. Current members must remain members, and whenever a tester is necessary on every current member, it must necessarily hold of every member of the relation. The latter is the weak inextensibility test. In contrast, rigidity requires in particular that the inextensibility test hold at accessible sites with their locally available testers.

Let $E$ be the current extension of any root relation, and let $f_u$ denote tuple transport from $r$ to $u$. Choose the root relation $Y$ with coordinates

$$E,\qquad f_s[E],\qquad (f_{a_i}[E])_{i\in\omega}.$$

The last coordinates exist because $A$ is full. Its value at $b$ is their ultraproduct. Each current member remains a member there as well: its transported tuple is represented by its coordinatewise transports. This proves weak persistence.

Now let $Z$ be any admitted root tester necessary on every tuple in $E$. At the root, at $s$ and at each $a_i$, its extension contains the respective extension of $Y$, by the exact-image definitions. Consequently its extension at $b$ contains the extension of $Y$ there, by ultraproduct inclusion. This proves weak inextensibility. Equivalently, every admitted necessary upper test on the original tuples is an entailment upper bound for $Y$. The argument includes the empty tuple and works at every relational type.

The limit extension need not be the external image of $E$. The proof uses only admitted root testers, whose behavior at the limit is constrained.

## Necessary Rigid Rigidity

Write $j$ for the projection from $s$ to $b$. A relation whose later extensions are exactly the direct images of its current extension along every subsequent arrow, at every observation, is rigid: direct inclusion gives persistence and the reverse inclusion gives the tester condition for inextensibility. At $s$ this criterion is also necessary. In fact persistence gives one inclusion; for the other, a tester can be full currently and omit just a specified tuple in $b$. Such a deletion exists in the ultraproduct, by taking coordinate singleton deletions.

Let a rigid relation at $s$ have current extension $F$ and exit $[X_i]_U$. Thus $jF$ is exactly the extension of $[X_i]_U$. If $F$ is empty use the everywhere empty lift. Otherwise choose representatives with all $X_i$ nonempty, changing them on a small set if necessary. At $r$ use the extension of all tuples $a$ satisfying

$$ f_s(a)\in F,\qquad f_{a_i}(a)\in X_i\quad\text{for every }i. $$

Here subscripts denote projections. Its image at $s$ is all of $F$: for a prescribed tuple in $F$ choose coordinate representatives of its exit tuple, modifying them on a small set to belong everywhere to $X_i$. These representatives and the prescribed $s$-tuple lift simultaneously, by the defining product and triple descriptions at each argument type. Its image at any single $a_i$ is all of $X_i$, since one coordinate of representatives can be changed freely without altering the quotient. Its image at $b$ is therefore $jF$. This gives a rigid lift.

For a prescribed nonempty relation at a single $a_i$, use full extensions at all other classical coordinates and at $s$, and the same construction. The empty relation lifts by bottom. At $b$ any relation lifts rigidly to $s$ by taking the inverse image of its extension, and then to $r$. These arguments include the empty tuple case. Rigid relations remain rigid under transport by the leading necessity in rigidity. The property of being rigid thus has exact direct images everywhere, proving necessary rigid rigidity.

## Failure of arithmetic necessitism

Use the counting type $e$. At both nonterminal sites all current extensions are available, and the individual domains are infinite. The current Frege number property therefore picks out precisely the standard numeral orbit. To spell out the induction argument, the orbit contains zero and is closed under the canonical successor, so its available current characteristic predicate bounds the intersection defining the numbers. Conversely every inductive predicate contains every standard iterate by external finite induction. The numeral of index $n$ currently holds of exactly the properties with $n$ members: the zero clause is emptiness, and the successor clause adds one member, equivalently removing one member to obtain the preceding cardinality. All finite sizes occur, so the iterates are distinct, zero is not a successor on numbers and successor is injective there. This reasoning uses actual extensions to distinguish the iterates, not an identification of arbitrary coextensive entities.

The same calculation holds in $A$, and the Peano conditions transfer to $B$ by Łos's theorem. Thus $\Box I_e^*$ holds at the root. Closed numerals transport to the corresponding numerals, by the interpretation of abstraction and the logical operations.

At $b$ there is also the number

$$d=[(\underline i^{\,A})_{i\in\omega}]_U.$$

It belongs to the number property by Łos's theorem and differs from every standard numeral by nonprincipality. In particular it is not the transport of any number at $s$.

At $s$ take a tester on the number-entity type whose current extension is universal and whose $b$ coordinate is the complement of the singleton of $d$. This is an admitted tester: the latter predicate is internal, represented by the complements of the corresponding numeral singletons. Every current number at $s$ necessarily satisfies the tester, but at $b$ the number $d$ does not. Thus the number property fails the inextensibility test at $s$, and is not rigid at $r$.

There is no conflict with weak rigid comprehension at the root. Although the offending tester can be lifted to a root entity by surjectivity, its terminal sequence must then omit the corresponding varying numerals on a $U$-large set of coordinates. It cannot serve as a root test necessary on all the standard numerals. This is precisely the distinction between local weak inextensibility and rigidity exploited by the construction.
