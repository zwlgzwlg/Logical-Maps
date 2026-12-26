# Variants of finite action models

In each finite factor use full action domains with singleton individuals, and the standard map assumption of at least one nonlogical constant c of a relational sort, as in [[signatures|the signature conventions]]. Finitude holds by ordinary induction on types.

## A folded band

Take the rectangular band of [the finite action models](finite-actions-with-retractions.html) §2 and add an evaluation point R with a unique arrow into its object, no reverse arrow, and only the identity at R. Every loop on the band fixes the entrance. Thus the root frame for propositions is a two-point chain. Grz holds for every truth there. If the truth also holds at the exit, it holds everywhere. Otherwise once it fails it can never return. At the band itself Irrecoverability still fails by the same two-step calculation in §2. This disproves necessary Irrecoverability.

## Freedom with one varying constant

Take the rectangular band itself. Give c a full row at the identity and an empty row elsewhere. Keep all other relational symbols top. Every pure formula applied to constants omitting c has constant truth along all arrows because those parameters are fixed and the target never changes. For Modal Freedom, one of the two disjoint lists omits c, so its possibility makes it true everywhere. Any witness for the other possibility gives the joint possibility. Yet the sentence asserting that c is instantiated holds only at the identity and is impossible after any proper arrow. This refutes Signature B and No Contingency for the signature. For a constant of type t simply use c as the sentence.

## Witnessing at a subtree and hiding a terminal choice

Modify the map's finite perfect binary trees ([the ultraproduct of finite binary trees](ultraproduct-finite-binary-trees.html)). Below each leaf place its own extra object Z with the group of order two acting as loops. There is exactly one arrow to Z from each tree vertex above it, unchanged by either loop. Retain the usual ancestor arrows, with no further arrows. These are finite categories. The descendant category at any tree vertex is exactly the same construction at its remaining height, with the same full domains and pure truths.

Given a finite list of Witnessed Possibility instances, color each natural height h by the bit vector of pure existential antecedents true at the root of this construction. Choose two heights h>d of one color with the gap large enough to provide a distinct subtree of height d for each listed demand. If an antecedent is true at the h-root it holds also at the d-root. Choose a witnessing tuple there. Assign to its matching constants all the corresponding rows on the assigned subtree. Indeed, composing arrows from that subtree root with its entrance from the original root is injective on the outgoing arrows of the subtree root. There is just one arrow from each such root to each reachable Z. No loop at Z is a separate arrow from the tree vertex. Thus even those rows can be prescribed exactly. Distinctness of constants inside each instance and disjointness of the chosen subtrees handle all compatibility issues. Individual constants need no choice. The listed instances all hold at the root.

Write O(x) for current instantiation of x, or x itself for type t. Take the pure formula

$$
Q(x)=[\forall p\,(p\to\Box\Diamond p)]\land O(x)\land\Diamond\neg O(x).
$$

At every tree vertex the first conjunct fails using the identity singleton, since a proper successor cannot see the identity. At each Z the first conjunct holds by the group action. A full row at the identity alone witnesses the existential Q there. But every c transported from the root to Z has identical rows at both loops by the folded entrance, so cannot satisfy Q. Hence the root satisfies ◇∃x Q(x) and □¬Q(c), for the same formula and symbol for every finite list. By finitary Henkin compactness we obtain Finitude and full Witnessed Possibility with this fixed failure of Possibly Witnessed Possibility.

## Infinite extension of the Gallin argument

The [base construction](finite-fork-over-unique-return.html) proves Functional Choice for the finite and infinite versions together. For the infinite version take the disjoint union of the ordinary fork with countably many isolated objects before adding the base B. This gives precisely the additional arrows through B and the same two-element self-atom as in the finite version.

OpenAI Codex, prompted by Daniel Kodsi, 24 December 2026.
