# Henkin ultraproduct of finite binary trees with named witnesses [hyperfinite and finite cyclic exits]

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, 26 November 2026; recorded by OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, 26 November 2026; checked by Two other OpenAI Codex (GPT-6) agents, prompted by Daniel Kodsi, independently reviewed the finite-fragment construction and its infinity verdicts, 26 November 2026..</p>

## Package

- **Possibly Witnessed Possibility.** For pure formulas P with free variables among a finite tuple x and distinct matching constants c, a possible witness to P entails that P at those constants is possible. Equivalently, P necessary at the constants is necessary universally.
- **Potential Infinity (type t).** For every natural number, there could be at least that many propositions: each number counted at type $t$ possibly holds of some property of propositions.
- **□Boolean Completeness (type t).** Necessarily, every property of propositions has a greatest lower bound.
- **¬ Possible Infinity (type t).** Possibly there are not finitely many propositions: the Axiom of Infinity at this type, under a diamond.
- **¬ □Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.

## Definition

Fix a set-sized signature. Index the factors by finite lists of instances of Possibly Witnessed Possibility and take an ultrafilter $U$ containing each cone of lists that include a given instance. Start each factor with a finite perfect binary tree, one individual everywhere, one arrow to each descendant including the vertex itself, and unrestricted extensions on the ordinary vertices. After fixing any exits, take a height at least the list length and large enough for disjoint subtrees witnessing the realizable demands. Evaluate at the root. Give each leaf the ultraproduct of finite cyclic actions from [[absorbing-entrance-hyperfinite-group]] with a single entrance, requiring an invariant terminal value. For each listed matrix realized there, also attach a finite cyclic factor realizing it. Label these latter entrances by the whole finite group at that site, allowing arbitrary terminal values. Regard each enlarged factor as a many-sorted first-order structure, with sorts for the arrows and for each type, composition, transport, application, the logical constants, the constants of Σ, and a predicate on the sort of $t$ for truth at the evaluation point. By Łoś's theorem a first-order sentence holds in the ultraproduct of the factors over $U$ iff it holds in $U$-many factors. The conditions on a model of C (closure under each fixed term among them) and the truth of each fixed sentence of the object language are such sentences, one at a time, so the ultraproduct is a Henkin model of C, and a sentence of the object language is true in it iff it is true in $U$-many factors (see the write-ups). It is not full: its domains consist of the internal entities, hyperfinite where the factors are finite. The model is the ultraproduct $M$ of the factors over $U$ itself, its evaluation point being the class of the factors' evaluation points.

The names of Σ are [[gluing|glued]]. On each chosen subtree or terminal entrance, the specified constants copy the witnessing tuple. Complete the assignments arbitrarily elsewhere, respecting the entrance conditions.

*A member of the group Finite witness trees, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Possibly Witnessed Possibility.

A common period allows each prescribed tuple to enter the periodic site. For the hyperfinite site use Łoś to find finite copies with unrestricted entrances. Reserve distinct branches for the terminal witnesses and the ordinary subtrees, including demands first realized in the added finite copies.

*Write-up: [witness-trees-with-group-exits](witness-trees-with-group-exits.html). Address: `ultraproduct-finite-binary-trees-exits-hyperfinite#terminal-witnesses`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds Potential Infinity (type t), □Boolean Completeness (type t). Fails Possible Infinity (type t), □Potential Infinity (type t).

Every root numeral is realized at the hyperfinite site. There a larger internal numeral cannot be realized, since that site sees only its own internally finite domain. The other sites have finite scalar algebras. Boolean Completeness at the hyperfinite site follows by transfer.

*Write-up: [witness-trees-with-group-exits](witness-trees-with-group-exits.html). Address: `ultraproduct-finite-binary-trees-exits-hyperfinite#hyperfinite-counts`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Fails Infinity Schema (type e), Axiom of Infinity (type e).

Let there be $n$ individuals at the evaluation object. The instance of the Infinity schema at type $e$ that asks for $n+1$ individuals, any two of them distinct, is false there: an individual is identical to itself, so individuals that are distinct in the sense of the object language are different members of the domain. The Axiom of Infinity at type $e$ implies every instance of the schema in C ([[axiom-of-infinity-e-implies-infinity-e]]), so it is false too. Nothing is assumed about the relational domains or about later objects, where there may be infinitely many individuals.

*General argument `arguments/infinity-fails-with-finitely-many-actual-individuals`. It requires that There are finitely many individuals at the evaluation object. (Later objects may have more.) Here: The root of the tree has one individual in every factor. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Notes

The 26 and 27 November checks concern the bare tree. The two additional settings use the separate argument for entrances to groups. Compare the Henkin ultraproducts of full S5 models, [[ultraproduct-finite-full-s5]]. The positive implication [[witnessed-possibility-implies-infinity-schema-t]] gives arbitrarily many distinct propositions at the root. The internal finite count does not bound this external size by a standard integer.

## Sources

- **Kodsi and Codex, 26 Nov** — OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, finite binary subtrees realizing the signature witnesses under a Henkin ultraproduct, 26 November 2026.
- **Finite S5 ultraproduct** — The map's ultraproduct-finite-full-s5 model supplies the earlier Henkin ultraproduct separation of the Infinity Schema from the Axiom of Infinity.
- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Finite trees with a periodic or a hyperfinite exit, 25 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/ultraproduct-finite-binary-trees.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §2.5, n. 57, p. 38, and §3.5, pp. 58–61. Signature schemata for possibility and full action models.
