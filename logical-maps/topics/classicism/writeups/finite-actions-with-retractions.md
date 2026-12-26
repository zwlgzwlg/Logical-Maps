# Finite retractions, a rectangular band, and an unbounded family

Use full action models, with singleton individuals except in the last family. Interpret individual symbols by a fixed point and all relational symbols by top. In a finite category with finite individual domains, induction on types gives finite carriers at all objects. Every finite size is witnessed by the corresponding standard Frege numeral there. Thus each full model satisfies Finitude. A proposition is a set of arrows out of the current object. A relation is a set of pairs consisting of an outgoing arrow and an argument tuple at its target. At g, the row indexed by u is the original row at ug, with composition read right to left. Inclusion is ordinary inclusion and atoms are singletons in these sets of tagged tuples.

Use two tests repeatedly.

* At an object X, the proposition d consisting of the identity is the only true atom. It is ND-possible after g exactly if some arrow h returning g to the identity has a left inverse. Indeed, ND possibility of a proposition P means that for every current truth q there is an arrow in P from which q is possible. It suffices to use the identity singleton as q. Apply this at the target to P equal to the transport of d.
* If every nonidentity arrow g out of X lacks a left inverse and has a nonidentity post-stabilizer u, meaning ug=g, then each self-atom of any relational type at X is a strong atom. An occupied row at g would give in the transport two occurrences of its tuple, at the identity and u, contradicting atomicity at a point where the relation is instantiated. Thus only the identity row can be occupied. There it is a singleton. If no nonidentity arrow out of X has a left inverse, this singleton transports to bottom off the identity and is a strong atom.

## 1. Two retractions and a terminal

Take B, W, V with k from B to W, l back, i from W to V, and two arrows j₀ and j₁ back. Impose only lk=1 and j₀i=j₁i=1. This is the [base construction](finite-fork-over-unique-return.html) over the ordinary fork $W,V$ with one entrance per object and $D_X$ all ordinary arrows from $X$ to $W$. Its return arrows are $l,l j_0,l j_1$. The normal forms there are exactly the paths descending and then ascending, possibly with either part empty. Adjoin a terminal object T with its sole identity, one arrow to T from each old object, and no arrows back. Evaluate at W. Write e=kl.

Every arrow can continue to the terminal, with the same terminal composite at a given source. This proves necessary .2. If a proposition is necessarily possible, it holds at the terminal exit and is necessary there, proving necessary McKinsey.

The identity singleton d at W transports along i to precisely {j₀,j₁}, by normal forms. It is no longer an atom. Hence Strong Actuality fails. ND necessity of d fails since i is not the identity yet every truth at W is recoverable along i, via j₀. Two-hat necessity of d holds using d as guard. If d were ND-possible at a nonidentity g, a returning h with left inverse would make g an isomorphism, since hg=1 and a left inverse for h must then equal g. No such g exists, by normal forms. This refutes both the two-hat and the 5 implications to ND necessity by the established comparison of the operators.

For Irrecoverability take p={1_W,e}. At either of its occurrences a the target is W. Choose the local truth q={1_W}. Following l then k gives la=l outside p and kla=e in p. But q is now impossible because e has no left inverse. These are all occurrences, so Irrecoverability fails.

## 2. A rectangular band

Take one object with the identity and four further arrows (i,j) for i,j in {0,1}, composing by (i,j)(k,l)=(i,l). This is associative. Every nonidentity arrow is idempotent and none has a left inverse. Thus the second test applies necessarily. The identity singleton vanishes after each nonidentity arrow, giving necessary Vanishing Actuality. At every object every truth is ND-necessary, using the identity singleton as guard, hence every proposition entails its ND necessity. Closed sentences for the chosen signature are invariant since all arrows have the same target and the constants are fixed.

One column is necessary after an arrow in that column and impossible after an arrow in the other. This refutes .2. Let p be the two nonidentity arrows with first coordinate zero. It is possible after every arrow and necessary after none, refuting McKinsey. Adjoin the identity to p. At every occurrence take q to be the fresh identity singleton. Following (1,0) then (0,0) loses and regains the enlarged p while making q impossible. This refutes Irrecoverability, and the same calculation without q refutes Grz.

## The modal test for a collapsed entrance

In a full action model order the arrows out of a point by postcomposition, $a\preceq b$ if $b=ha$ for some $h$. Grz holds there exactly when this is a partial order with no infinite strictly increasing sequence (working in ZFC). Indeed, take a maximal occurrence of a true proposition. Once lost beyond it, the proposition cannot recur. Conversely, if two distinct arrows reach each other, choose one distinct from the identity and take as true only the identity and the other arrow. From either truth one can visit the omitted arrow and return to the other. For a strictly increasing infinite sequence use the identity together with alternate terms of the sequence, omitting any initial identity before numbering the terms. Fullness makes each of these tests available.

Adjoin a point $R$ with only its identity, no returns to it, and one arrow to each old object. All continuations of an entrance now depend just on their destination. The order at $R$ is the old reachability relation on objects with a new least point. For a finite category Grz therefore holds at $R$ exactly when distinct old objects never reach one another in both directions. The identity singleton vanishes after every entrance. If every old object has a nonidentity loop, that loop stabilizes the entrance, so the second test above gives strong self-atoms at $R$ at all relational types. At old objects nothing changes, including any failure of Irrecoverability.

## 3. A collapsed entrance

Use the full subcategory on W and V from construction 1. In particular e survives as an endomorphism of W. Add a new root R with a unique arrow to each of W and V, no returns, and just the identity at R. Evaluate at R. Each exit has a nonidentity post-stabilizer, respectively e and ij₀. The entrance test gives Vanishing Actuality and strong self-atoms, but $W$ and $V$ reach each other, so Grz fails. At $W$ use the earlier Irrecoverability test with the path $i$ followed by $ej_0$ in place of $l$ followed by $k$. The composite is again $e$, and the intermediate arrow ends at $V$, outside the chosen proposition.

At W the preceding two-return argument still applies, since no arrows between W and V were removed. This defeats necessary Strong Actuality and both necessary comparison implications. At V the proposition {j₀,j₁} is a self-atom but not an atom. Indeed each occurrence jₐ has target W and the only continuation taking it into that pair is 1_W, since ejₐ has longer reduced form. Thus the proposition becomes the identity singleton at each occurrence. This refutes necessary Self-atoms are atoms.

## 4. Varying only the individuals

Use the two-point chain, at its lower point, with n individuals transported identically, for every positive integer n. Finitude holds in each factor. There are four propositions here and two at the terminal. The pure sentence asserting at least three propositions witnesses failure of B for pure sentences. Failure of the five-proposition instance refutes the Infinity schema at t. Each finite part of this theory together with all instances of the external Infinity schema at e is witnessed by one sufficiently large n. Apply finitary Henkin compactness, as in the map's finite-tree ultraproduct construction. The resulting C model has all four signs. The external schema does not assert failure of internal finiteness.

## Related constructions

Full action models in [[models|the model semantics]], the ND and two-hat formulas in [[varieties|Varieties of necessity]], [[full-two-object-retract-at-w1|the two-object retract at W₁]], [the double retraction with glued constants](full-double-retraction-glued-constants.html), and [the ultraproduct of finite binary trees](ultraproduct-finite-binary-trees.html).

## Comparability for the two retractions with a terminal

At W, all arrows are comparable by postcomposition. The identity and i factor through each other. The arrows l, kl and ikl factor through each other and through i, and the terminal exit factors through every arrow. This gives local .3.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.
