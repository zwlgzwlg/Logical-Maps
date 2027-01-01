# Rigid comprehension at a new root is tameness at the old one

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

Use the existing model `symmetric-recurrent-colours` with base individuals. Prepend a single root R to a chosen site S. At R we obtain necessary Barcan, necessary Boolean Completeness and local Weak Rigid Comprehension at every type. **Rigid Comprehension holds at R if and only if Tame Rigidity holds at S.** Thus one choice of entrance gives Rigid Comprehension and the other refutes it. Both have local Strong Actuality, Vanishing Actuality and every truth ND-necessary, while Actuality, Inextensible Comprehension and 5 implying ND-necessity all fail somewhere.

## Two settings of one construction

Recall the old sites Wₘ with countably many individuals, m coloured and infinitely many uncoloured, for m positive finite or countably infinite. Arrows are surjections sending coloured points to coloured points. Symmetries preserve the colouring in both directions. Relational objects are symmetric tables of local extensions on outgoing arrows, pinned by a finite set of individuals. Transport is by precomposition. Use the existing model’s results with base individuals, in particular necessary Barcan, necessary Boolean Completeness, tameness at W₁, its failure at W∞, failure of Inextensible Comprehension at W∞, and failure of 5 implying ND-necessity at W₁. All old sites see one another.

Take S = W₁ for `one-colour-entrance`, S = W∞ for `infinite-colour-entrance`. An extension at S is admissible exactly when finitely supported under its symmetry group. Necessity follows from pinning. For sufficiency let M support the extension. Give an arrow S → S the extension carried along any symmetry agreeing with it on M when one exists. This is well defined. Use the empty set elsewhere, including at other target sites.

R has only its identity as a loop and one entrance to S, together with a distinct composite for each outgoing arrow at S. There are no other new arrows. Individuals at R and S coincide. A relation at R is a pair (E,F) with E any finitely supported set of R tuples and F any S object of that type. Symmetries of S act on both coordinates, by their previously defined actions on tuples and their ordinary transport at S. Thus every R object has finite support. The entrance map p is identity on individuals and projection to F on relations, hence equivariant and onto. Use E as the current extension. Transport on composites is forced.

These clauses give an action model of C. At a lambda abstract take as second coordinate the S abstract on projected parameters. This gives all the required readings, including those on fresh arguments. The current extension has finite support since a relabelling π acts on entrances indexed by h by sending their index to hπ⁻¹, leaving the entered readings unchanged on correspondingly relabelled arguments. This verifies the term clauses by induction, including quantification and necessity. Distinct pairs differ on a tuple here or after the entrance, so identity is separated and the relational order is coordinatewise. Signature constants may use arbitrary fixed meanings at R and their transports.

## Joins and rigidity

Barcan holds here since p is onto and Barcan holds at S. In detail, a predicate necessarily true of every current argument gives at S a predicate necessarily true of every S argument, so all continuations satisfy the universal. For Boolean Completeness, a current family of relations has a finitely supported projection to S, hence an admissible current family there. Pair the union of the current extensions at R with the S join of the projected family. This is admitted and is the least upper bound by the coordinatewise order. Both principles continue to hold at all old sites.

For any E as above form F at S as the join of the singleton predicates of the tuples in p[E]. The family is admissible by equivariance and the extension observation. Thus F is the least relation necessarily containing each such tuple. It is persistent, since its pointwise necessitation is also an upper bound. It is weakly inextensible, since any test necessarily containing each of its current members is also an upper bound.

The pair (E,F) is weakly rigid at R. Its present members persist by construction. A test necessarily covering each of these members has first coordinate containing E and second coordinate bounding all the singletons, so contains (E,F) by the coordinatewise order. This is the unique weakly rigid copy of E, by applying weak inextensibility to each of two such copies against the other. It is rigid precisely when F is rigid at S, because the entrance itself is a move and all further moves factor through it.

Finally every weakly rigid Y at S occurs as F. Take E the inverse image under p of the current extension of Y. This is finitely supported and projects onto that extension. Weak persistence makes Y an upper bound for the singletons, and weak inextensibility gives the reverse inclusion. This proves the equivalence and the two stated verdicts.

## Other signs

The scalar true just at R witnesses both Strong and Vanishing Actuality and makes every truth ND-necessary. Every nonzero scalar at an old site splits by testing a fresh pair for identification beyond its finite pin. Thus Actuality fails there. No nonzero relation at an old site is an atom either, since one can split its existential closure and restrict the relation to the two pieces. Consequently the atoms and the self-atoms at R are exactly the relations consisting of one current tuple with bottom second coordinate. Those are strong. Hence Atoms are Strong Atoms and Self-Atoms are Atoms hold necessarily at every type.

The Axiom of Infinity for individuals holds at all old sites. At R the current individual fields include all finite subsets and the collection of ordinary finite-cardinality predicates is admitted by permutation invariance. The latter collection witnesses standardness of the Frege numerals by induction, so the universal individual property is not finite.

## The same entrance without the join hypothesis

One can use the root and Barcan argument alone. In `class-reflecting-entrance` take S to be `symmetric-class-reflecting-surjections` with base individuals. Use the model's necessary Barcan, necessary ND-necessity of truths and failure of Weakly Inextensible Comprehension. Again arbitrary supported current R extensions are allowed, with supports now taken under automorphisms of the partition and with all S objects available as second coordinates. The action, separation, term and Barcan calculations above are unchanged. The isolated identity still gives Vanishing Actuality and ND-necessity of truths at R. Thus ND-necessity of truths holds necessarily, but Weakly Inextensible Comprehension fails at the immediate successor.
