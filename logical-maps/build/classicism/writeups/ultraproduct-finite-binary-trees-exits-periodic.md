# Henkin ultraproduct of finite binary trees with named witnesses [periodic exits]

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, 26 November 2026; recorded by OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, 26 November 2026; checked by Two other OpenAI Codex (GPT-6) agents, prompted by Daniel Kodsi, independently reviewed the finite-fragment construction and its infinity verdicts, 26 November 2026..</p>

## Package

- **Possibly Witnessed Possibility.** For pure formulas P with free variables among a finite tuple x and distinct matching constants c, a possible witness to P entails that P at those constants is possible. Equivalently, P necessary at the constants is necessary universally.
- **□Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.
- **Possible Infinity (type t).** Possibly there are not finitely many propositions: the Axiom of Infinity at this type, under a diamond.
- **Boolean Completeness (type t).** Every property of propositions has a greatest lower bound.
- **Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **¬ Axiom of Infinity (type t).** There are not finitely many propositions. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.

## Definition

Fix a set-sized signature. Index the factors by finite lists of instances of Possibly Witnessed Possibility and take an ultrafilter $U$ containing each cone of lists that include a given instance. Start each factor with a finite perfect binary tree, one individual everywhere, one arrow to each descendant including the vertex itself, and unrestricted extensions on the ordinary vertices. After fixing any exits, take a height at least the list length and large enough for disjoint subtrees witnessing the realizable demands. Evaluate at the root. Give each leaf a copy of the periodic integer action of [[witness-tree-with-collapsed-periodic-leaves]]. Use entrances labelled by $\mathbb Z/k\mathbb Z$, where $k$ is a common period of the chosen terminal witness tuples for the finite list. An ancestor carries a terminal table fixed by $k\mathbb Z$. Regard each enlarged factor as a many-sorted first-order structure, with sorts for the arrows and for each type, composition, transport, application, the logical constants, the constants of Σ, and a predicate on the sort of $t$ for truth at the evaluation point. By Łoś's theorem a first-order sentence holds in the ultraproduct of the factors over $U$ iff it holds in $U$-many factors. The conditions on a model of C (closure under each fixed term among them) and the truth of each fixed sentence of the object language are such sentences, one at a time, so the ultraproduct is a Henkin model of C, and a sentence of the object language is true in it iff it is true in $U$-many factors (see the write-ups). It is not full: its domains consist of the internal entities, hyperfinite where the factors are finite. The model is the ultraproduct $M$ of the factors over $U$ itself, its evaluation point being the class of the factors' evaluation points.

The names of Σ are [[gluing|glued]]. On each chosen subtree or terminal entrance, the specified constants copy the witnessing tuple. Complete the assignments arbitrarily elsewhere, respecting the entrance conditions.

*A member of the group Finite witness trees, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Possibly Witnessed Possibility.

A common period allows each prescribed tuple to enter the periodic site. For the hyperfinite site use Łoś to find finite copies with unrestricted entrances. Reserve distinct branches for the terminal witnesses and the ordinary subtrees, including demands first realized in the added finite copies.

*Write-up: [witness-trees-with-group-exits](witness-trees-with-group-exits.html). Address: `ultraproduct-finite-binary-trees-exits-periodic#terminal-witnesses`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds □Potential Infinity (type t), Possible Infinity (type t), Boolean Completeness (type t). Fails Axiom of Infinity (type t).

Each periodic terminal contributes only finitely many bits at an ordinary ancestor. The terminal itself has infinitely many periodic propositions and realizes every ordinary numeral. All sites have unrestricted current extensions.

*Write-up: [witness-trees-with-group-exits](witness-trees-with-group-exits.html). Address: `ultraproduct-finite-binary-trees-exits-periodic#periodic-counts`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Fails Infinity Schema (type e), Axiom of Infinity (type e).

Let there be $n$ individuals at the evaluation object. The instance of the Infinity schema at type $e$ that asks for $n+1$ individuals, any two of them distinct, is false there: an individual is identical to itself, so individuals that are distinct in the sense of the object language are different members of the domain. The Axiom of Infinity at type $e$ implies every instance of the schema in C ([[axiom-of-infinity-e-implies-infinity-e]]), so it is false too. Nothing is assumed about the relational domains or about later objects, where there may be infinitely many individuals.

*General argument `arguments/infinity-fails-with-finitely-many-actual-individuals`. It requires that There are finitely many individuals at the evaluation object. (Later objects may have more.) Here: The root of the tree has one individual in every factor. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Necessity of Arithmetic, Necessity of Second-Order Analysis.

Fix a reachable object $v$, and argue in $M_v$, where "set", "finite" and "number" have the sense of $M_v$. For any finite number of entities at $v$ some subgroup $H$ in the family fixes them all. If a relation is fixed by $H$ then so is its actual extension, and a set of tuples each of whose members is fixed by $H$ is an actual extension, as are all its subsets.

*Arithmetic.* Let $H$ fix the entities $\mathbf 0_\sigma$ and $\lambda YZ\, .\,Z=\operatorname{Suc}_\sigma Y$. The second relates each $Y$ to $\operatorname{Suc}_\sigma Y$ alone, identity being literal, so if $H$ fixes $Y$ it fixes $\operatorname{Suc}_\sigma Y$. The recursion $s_0=\mathbf 0_\sigma$, $s_{n+1}=\operatorname{Suc}_\sigma s_n$ is carried out in $M_v$, since the actual extension of that relation is a set of $M_v$, and by induction $H$ fixes every $s_n$. So the set of all $s_n$ is an actual extension; it contains $\mathbf 0_\sigma$ and is closed under $\operatorname{Suc}_\sigma$, and it is included in every actual extension with these two properties. It is therefore the extension of $\mathbb N_\sigma$ at $v$. All relations among the $s_n$ are actual extensions too, so $\operatorname{Sum}_\sigma$ and $\operatorname{Prod}_\sigma$ are given by the recursions of $M_v$. If $I_\sigma$ is true at $v$, then so is $I^*_\sigma$ ([[potential-infinity-forms]]), the $s_n$ are all different, and an arithmetical sentence at $\sigma$ is true at $v$ just in case it is true of the natural numbers of $M_v$. An arithmetical sentence is in particular an analytical one, so all the $M_v$ agree about it. Hence it is true at every reachable object where $I_\sigma$ is true, or false at every such object, and the Necessity of Arithmetic holds.

*Analysis.* Let $(N,0,S,X,E)$ be a real number structure at type $\sigma$ at $v$, and let $H$ fix its five members. Since $S$ gives each number one successor, $H$ fixes each term of the sequence that starts from $0$ and follows $S$; the set of these terms is an actual extension, so by leastness it is all of $N$. If $x$ is in $X$ and $h\in H$, then $hx$ is in $X$ and has the same members as $x$, so $hx=x$ by extensionality. Every set of numbers is an actual extension, so by fullness $X$ has exactly one member for each set, in $M_v$, of its numbers. The structure is thus isomorphic to the natural numbers of $M_v$ with all their sets. And every set in $M_v$ of tuples from $N$ and $X$ is an actual extension, so the second-order quantifiers of an analytical sentence range over all relations among the elements of the structure that $M_v$ contains. So the sentence is true of the structure at $v$ just in case it is true of the real numbers of $M_v$, whatever the structure and its type, and all the $M_v$ agree. So the Necessity of Second-Order Analysis holds. No choice is used, in the universe or in the $M_v$.

*General argument `arguments/mathematics-fixed-by-supported-extensions`. It requires that For each object $v$ reachable from the evaluation point there is a model $M_v$ of Zermelo set theory, which may be the universe of sets itself or an internal, even nonstandard, one, such that identity is literal at $v$ and, for any finite number of types, the domains of those types at $v$ are sets of $M_v$ and $M_v$ contains a group acting on them, and a nonempty family of its subgroups any two of which include a third, for which: (a) application at $v$ is preserved, $\bar x$ being in the actual extension of $R$ just in case $g\bar x$ is in that of $gR$; (b) every entity in these domains is fixed by all members of some subgroup in the family; (c) actual extensions are sets of $M_v$, and every set in $M_v$ of tuples from the domains that is fixed by all members of some subgroup in the family is the actual extension of an entity at $v$. Any two of the $M_v$ verify the same second-order analytical sentences of their own real numbers. The simplest case has the universe itself for every $M_v$ and a trivial group: every set of tuples is an actual extension at every reachable object. A closed sentence that is true at every reachable object is necessary at the evaluation point; in a model that is not literally an action model the reachable objects are to be so understood. Here: In each factor every set of tuples is an actual extension at every object (at a periodic object, take the sequence with the same extension at every loop). For $M_v$ take, at every object of the ultraproduct, the ultrapower of the universe: every set of tuples in it is an actual extension, and the group is trivial. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Notes

The 26 and 27 November checks concern the bare tree. The two additional settings use the separate argument for entrances to groups. Compare the Henkin ultraproducts of full S5 models, [[ultraproduct-finite-full-s5]]. The positive implication [[witnessed-possibility-implies-infinity-schema-t]] gives arbitrarily many distinct propositions at the root. The internal finite count does not bound this external size by a standard integer.

## Sources

- **Kodsi and Codex, 26 Nov** — OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, finite binary subtrees realizing the signature witnesses under a Henkin ultraproduct, 26 November 2026.
- **Finite S5 ultraproduct** — The map's ultraproduct-finite-full-s5 model supplies the earlier Henkin ultraproduct separation of the Infinity Schema from the Axiom of Infinity.
- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Finite trees with a periodic or a hyperfinite exit, 25 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/ultraproduct-finite-binary-trees.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §2.5, n. 57, p. 38, and §3.5, pp. 58–61. Signature schemata for possibility and full action models.
