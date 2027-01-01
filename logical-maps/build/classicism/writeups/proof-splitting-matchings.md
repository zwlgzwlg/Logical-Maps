# Splitting with unused inputs

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 1 January 2027.

Two settings in the catalogue have necessary Atomlessness. In both, split a nonzero proposition without changing the information it reads. The second needs a separate choice of inputs at each new slot.

## Finite matchings

Use the restricted setting in [Finite matchings](finite-matchings.html). Let p be nonzero and fix a finite pin S for its representative. Take an unpaired point x outside S and different from s. Let q test whether the base map sends x to s, independently of the level path.

Every broad tree has a retained level path w with p true on some base map f. At that same path the tree tests **all** base maps. Change f on x alone, once to s and once to another unpaired point at the target. Both choices reflect mating, preserve p and give opposite answers to q. Hence both parts of p are nonzero. This works at every matched site, so Atomlessness holds necessarily. There are no relational atoms either, by existential projection.

The unchanged setting has necessary Weakly Inextensible Comprehension and necessary Finite Weak Rigidity but fails Finite Inextensibility. In particular the condition that scalar atoms are self-atoms cannot replace the two-hat comparison in [the finiteness implication](guarded-persistent-tests.html).

## Held pairs

Use [Holding an ordinary move until the return](proof-held-pairs.html). Every reduced record ends in a slot for an ordinary move f, possibly the identity. Denote the record with this slot freshly initialized by z. Thus z is empty, ends in a leading return, or ends in an entrance. The record in question is z followed by f.

Fix a raw scalar table p. For each distinct **whole raw residual** of p at such a z choose a countable pin and one doublet outside it in coordinate zero, first closing the pin under blocks. There are uncountably many doublets in that coordinate. Use the same choices for identical residuals. At z followed by f let q test whether f identifies the two members of the chosen doublet.

This respects reduction and postcomposition by a symmetry. At a residual z followed by f, a pin for q consists of f's image of the chosen pin and doublet. Indeed two ordinary moves of equal shift agreeing there give identical whole residuals of p and matching images of the doublet. While the slot remains last, any ordinary continuation therefore gives equal tests. If an intervening entrance is undone, its temporary slot is erased. If instead a later slot survives to be last, its choice agrees because the whole residuals of p agreed before that continuation. If the present slot is itself erased by a return, both records coincide afterwards. This checks the pin for arbitrary continuations.

Suppose p is nonzero. In any broad tree take a retained raw path where p holds. If the final slot was created by a surviving entrance or a leading return, keep the prefix through its creation. Otherwise keep the empty prefix. The rest of the reduced effect is exactly the last ordinary map f, since every intervening cancelled entrance restores its preceding slot. From the retained prefix **every** ordinary child is mandatory. Replace the action of f on the chosen doublet by either a bijection to a doublet or a constant into that doublet, in the coordinate prescribed by the shift. Both maps agree with f on the pin of p at z. Thus the tree meets both parts of p. As the model has a single object the same argument gives necessary Atomlessness.

This adds the scalar self-atom hypothesis to the existing counterexample to the implication from 5-necessity to two-hat necessity with necessary Weakly Inextensible Comprehension and necessary Finite Weak Rigidity.

## An example with an atom

The self-atom hypothesis in the first example can be made nonvacuous. Adjoin to the restricted finite matchings a single terminal object with one individual, full extensional domains, and only its identity as an outgoing arrow. From every matched site add one mandatory exit to it. Every path followed by exit is the unique exit from its source. Every profile at a matched site therefore has one further coordinate, an arbitrary terminal extension on terminal arguments. The argument domains in all ordinary rows are constructed anew by induction on type using these enlarged objects.

The exit coordinate is independent of every pin and level record. Equality requires equality there as well as agreement on some broad tree on all the old rows. Ordinary shifts preserve the coordinate and exit reads it. For every term take terminal evaluation on exited parameters in that coordinate. This respects application, abstraction on all terminal arguments, quantification and the path equations, since exiting after any ordinary shift gives those same parameters. On the ordinary rows the original broad-tree argument applies to the enlarged domains. In particular the singletons distinguishing current objects can have empty terminal coordinate. Frege finiteness still agrees with external finiteness, using the invariant set of standard iterates at each matched site.

Here are the checks that depend on the added coordinate.

* The weakly inextensible representative of any current extension uses the old finite-pin prescription with empty exit row. The proof moving an unpaired finite set off a tester's pin works unchanged since all ordinary shifts leave exit values untouched.
* In the common-pin proof the mate test is full at exit. Deleting one point of the source leaves even the exit coordinate of each tuple unchanged. The comparison using the two maps into the extra pair and the retraction therefore gives the same simultaneous pin. The cancellable-entrance tester is full at exit, so pruning still gives Finite Weak Rigidity. The terminal itself satisfies both principles by extensionality and finiteness.
* The infinite inextensible property of unpaired points has empty exit row, preserved after all ordinary moves. The fresh-point argument still tests every active row. There is no obligation to add a terminal member.
* Any nonzero ordinary part of a proposition splits as above. The exit-only bit is an atom, and the only scalar atom. At any relational type an atom must be supported only at exit by existential projection. There it must pick one argument tuple, since every terminal subset is allowed. Throughout the model an exit-only singleton remains such a singleton or becomes an extensional singleton at the terminal. This proves necessary strong atomhood of all atoms.
* At the evaluation site the individuals are infinite. At exit every finite type has finite domain, so at each counting type the necessarily Peano antecedent of Arithmetic Necessitism fails. Arithmetic Necessitism holds vacuously. This last variation does not exhibit rigid infinite arithmetic.

Thus even a possible atom, the strong-atom condition, Arithmetic Necessitism, Potential Infinity at e and the two boxed premises on weak rigidity and weakly inextensible comprehension do not give Finite Inextensibility.
