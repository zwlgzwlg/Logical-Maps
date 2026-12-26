# Two-level action models for the contingency of analysis

We describe the terminal construction and give the return case for comparison. For a recurrent model with signature witnesses and Pure B see also [the switching tree](recurrent-boolean-profiles-with-constant-analytical-theory.html). The distinction is whether an extension has an edge back to the ground. The essential domain construction allows such edges without requiring a new subset of a ground domain to belong to the ground.

## The set-theoretic setting

Use a countable transitive ground $M$ satisfying $V=L$ and sufficiently much set theory, and all its Cohen-real generic extensions $M[G]$. Write $a$ for the ground object and $b_G$ for the extension objects. An internal set at these objects means a set in $M$ and in $M[G]$, respectively.

Only the finite-fragment version of this construction is needed. More explicitly, the domain construction below consists of set operations, recursion on $\omega$, and recursion on finite type codes. The interpretation and witness-table constructions are uniform recursions on expression codes. These constructions, the forcing calculations for them, and the set-theoretic facts about constructibility used below have proofs in ZFC, hence use only finitely many axioms and axiom instances. Include the ground requirements for the forcing theorem and for forcing the required extension fragment. Reflect these finite requirements in $L$ and take the transitive collapse of a countable elementary substructure of the resulting level. This yields the indicated $M$ in ZFC; no transitive model of all of ZFC is assumed.

We use the following convention throughout. A pair of carriers consists of a ground set $P$ and a ground name $\dot Q$ for an extension set. All paired constructions are made in the ground, using names on the extension side. Write $N(\dot Q)$ for the set of total names for elements of $\dot Q$, modulo forced equality. This is a set: one can use mixtures of names from the domain of $\dot Q$ along maximal antichains, choosing representatives of the resulting equivalence classes. Equality of classes is equivalently agreement in every generic extension, since every condition belongs to some generic over the countable ground. We use the same convention for names of functions and predicates.

## The categories and individuals

Take the free category on these edges:

* edges $s_i:a\to a$ and $u_{i,G}:a\to b_G$ for $i\in\omega$;
* in the returning variant only, an edge $v_G:b_G\to a$ for each $G$.

Thus arrows are finite paths, including empty paths. Both categories are rooted at $a$. Put $r=0$ in the terminal variant and $r=1$ in the returning variant.

Individuals are $\omega$ at every object. Fix in the ground an enumeration $(f_i)$ of the self-maps of $\omega$ that are the identity off a finite set, repeating each infinitely often. Both outgoing edges indexed by $i$ act by $f_i$; return edges act by the identity. Actions on paths are composites.

## Domains of relations

We give the construction in detail because simply allowing arbitrary extension-side assignments on paths returning to the ground would not justify comprehension.

Suppose the argument types of a relational type have been constructed, with their paired carriers and represented edge functions. Let $U$ be the ground power set of the product of their ground carriers, and $\dot V$ the name for the analogous extension power set. The empty product handles propositions.

For a pair $Z=(P,\dot Q)$ form the pair $TZ$ with sides

$$U\times P^\omega\times N(\dot Q)^\omega,
\qquad \dot V\times(\check P)^r.$$

The second expression is interpreted as a name. These coordinates specify the current extension and one next state per outgoing edge, uniformly by names for the edges into generic extensions. The operation on paired functions is coordinatewise, using composition on names. It preserves injections.

Here is a set construction of the carrier $D$ of all represented behaviours. Start with the singleton pair $Z_0$, put $Z_{n+1}=TZ_n$, and use the truncation maps obtained from the unique map $Z_1\to Z_0$ by iterating $T$. Let $Z_\omega$ be the pair of sets of coherent sequences, formed internally on each side. There is a canonical injection

$$j:T Z_\omega\longrightarrow Z_\omega$$

obtained by truncating all the successor sequences. Injectivity follows coordinatewise, using agreement in every generic for the name coordinates. Surjectivity is not presumed: an extension sequence of ground truncations need not itself be a ground sequence.

Inside $Z_\omega$ put $D^0=Z_\omega$, $D^{n+1}=j(TD^n)$ and $D=\bigcap_nD^n$. These pairs decrease. The operation $T$ preserves their intersection: ordinary products do, a ground element common to all the checked ground sets belongs to their checked intersection, and a total name lying in every named set is a total name for their intersection. The last assertion uses the unchanged $\omega$ and the forcing truth criterion. Consequently $j$ restricts to a bijection $TD\cong D$.

Use its inverse for observation and transport. In particular every transport lands in the prescribed carrier, including every return transport. By composition this holds for every path. A state specifies an intension by reading its observation after each path. This representation is injective: agreement on paths implies agreement at every finite truncation by induction, with the name coordinates again determined by all generics. Thus equality of states is literal equality of intensions, not merely current coextension.

We will also use the following consequence. Any represented pair of state sets $S$ with observations and transitions given by a paired map $S\to TS$ has a represented behaviour map to $D$. Indeed, recursively unfold to each $Z_n$. The coherent sequences so obtained belong to every $D^k$, by induction on $k$ applied simultaneously to all states and their successors. The map respects observations and transitions. This proves the assertion, including its uniformity in the extension names.

These operations construct all relational types by recursion. Constant empty observations give nonempty carriers. Moreover every internal current extension is realized: use it at the first observation and use the everywhere-empty behaviour at all successors. The bijection above supplies these states uniformly.

## Closure under the language

We verify the action-model criterion of *Classicism*, Appendix D. Parameter environments are paired products with coordinatewise transitions. Truth with parameters is represented by an internal predicate on each side, uniformly by a name on the extension side. Atomic observations, actual identity, truth operations, and quantification over the constructed carriers have this property.

For the modal step, given a represented predicate $H$ on environments, start with $H_0=H$ and let $H_{n+1}$ require $H$ now and $H_n$ after every edge. At the ground this tests all self-edges and requires the extension-side tests on the named successors to be forced for each index. At an extension the additional test, if present, is the checked ground predicate on the return successor. These are paired set operations. Their intersection over $n$ tests precisely all finite paths, including the identity, and so interprets necessity.

For abstraction, take the parameter environment as state set, with observation the internal set of argument tuples satisfying the body. Its behaviour map constructed above gives the abstraction, and commutation with transitions gives the required interpretation at every path. Partial application works by the same construction, carrying the relation and supplied arguments together and taking the corresponding sections of its observations. This establishes the simultaneous term and formula induction, including higher quantifiers. In particular the pure satisfaction tables are obtained uniformly before any nonlogical constants are interpreted. The resulting intensions with these actions are models of C.

## A single interpretation witnessing possibilities

Index the countable signature in the ground, and interpret individual constants by distinct naturals. Reserve distinct indices $i$ for every specification consisting of a pure formula, its matching tuple of distinct constants, a tuple of natural values for its individual variables, and a choice of ground or extension target. Require $f_i$ to send the indicated individual denotations to those values. The repetitions in the enumeration make this possible by a ground recursion.

For a ground specification choose a tuple of relational witnesses at $a$ if the formula with the specified individual values has any, and defaults otherwise. For an extension specification choose names giving such witnesses whenever they exist in the extension, and defaults otherwise. This is the forcing maximum principle applied to the conditional witness requirement. All choices can be made together in the ground using the satisfaction tables and choice.

For each relational constant prescribe its $s_i$ successor to be the chosen value at the corresponding ground specifications and its $u_{i,G}$ successor to be the evaluation of the chosen name at extension specifications. Fill unused coordinates by empty behaviours and give it empty current extension. The bijection $TD\cong D$ realizes these prescriptions. Distinctness of the constants prevents conflicting assignments within a specification.

If a pure existential is possible, take its witnesses at the target of a witnessing path. That target is either $a$ or some $b_G$. The reserved edge for that target kind and the individual values witnesses the formula at the constants, since pure truth with parameters depends only on the target and transported parameters. This proves possibly-witnessed-possibility-r in both variants, simultaneously for the entire signature.

## Completeness and rigidity with terminal extensions

Now take $r=0$. Internal subsets of any carrier themselves form a represented state system: transport a subset by direct image. Ground self-images are internal, and images into extensions are computed there from the checked ground subset and the named edge function. There are no return edges.

For an internal subset $S$ of a relational carrier, observe the intersection of the current extensions of its members, with the full tuple set for the empty intersection. The behaviour construction gives the pointwise intersection of their intensions: after any path the state is exactly the direct image of $S$. Hence its lower bounds are precisely their common lower bounds, since the relational order is inclusion at every path. Union gives the dual result. Every admitted property has an internal current extension $S$, so this proves Boolean completeness and unrestricted joins at every object, in particular every countable instance regardless of the counting type.

Instead start with an internal set of argument tuples and observe that set itself, again transporting by direct image. The resulting relation is coextensive with the given set now. At every path its members are exactly the transported original members, and this description holds afresh at every successor. Thus membership persists, and any admitted tester necessarily holding of all current members covers the relation everywhere. These are persistence and the required inextensibility test at every successor, giving rigidity and hence weak rigidity. The construction includes the nullary case. This proves all the asserted comprehension schemas without quantifying over external subsets.

## Analysis and the return edges

Use the analytical sentence $A$ saying that every real is constructible. To recall its analytical formulation, require for each real a countable well-founded extensional membership code containing it, equipped with a countable well-ordered hierarchy starting with the empty level, taking definable subsets with parameters at successor stages and unions at limits, and exhausting the coded domain. Satisfaction tables for the countable levels can be included in the real code. The recursion clauses on formula codes are arithmetical, and well-foundedness is expressible by quantification over reals.

Collapse of such a code yields genuine constructible levels by induction. Conversely in $L$ every real has such a code: take a sufficiently long constructible hierarchy containing it and a countable elementary substructure of the hierarchy equipped with the level and satisfaction data, containing the real and the natural numbers. Collapse gives the required countable hierarchy; the definability clauses are preserved because formulas and all finite tuples of retained parameters are available. These arguments establish the stated equivalence internally. Cohen forcing adds a real not in the ground and preserves ordinals, hence does not change the constructible hierarchy. Thus $A$ holds in the ground and fails in every extension.

At either kind of object the nonmodal structure has all internal extensions at every relational type, as proved above. There are real number structures at $et$: use distinct tagged subsets of $\omega$ for numbers and for the internal reals, realized by the uniform empty-successor construction, and realize the internal arithmetic and membership relations on these representatives. Conversely the internal power sets ensure that the ordinary nonmodal categoricity argument applies internally to every real number structure there. Its analytical truth is therefore exactly the corresponding internal second-order arithmetic truth. This uses current extensions for the relations and actual distinct entities for the representatives.

Both variants consequently refute necessity-of-analysis at $et$. In the terminal variant the pure assertion that a real number structure satisfying $A$ exists is true at the ground and impossible at each extension, refuting pure-b-r there.

In the returning variant every object can reach the ground. Any closed pure sentence true at the ground is therefore possible at the target of every path from it, by taking a return path or the identity. This proves every pure B instance. No direct-image closure across a return edge was used or required in this variant.
