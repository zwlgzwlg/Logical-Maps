# A Barcan entrance to an ultrafilter model

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

**Theorem.** Local BF at all types, necessary Finite Inextensibility, necessary individual Infinity and necessary propositional Potential Infinity do not give necessary propositional Infinity. With Finite Inextensibility required only locally, one may add Mathematical Possibilism, and even allow Intensional Choice to fail.

Keep the ordinary full return forest, countably many individuals and top and zero constants as in [the preceding construction](proof-barcan-forest-single.html). This time use the **fixed** or **growing** retraction with a stack from [the public ultrafilter construction](ultrafilter-stack.html#adding-a-stack-at-the-site) as the exit. Its root r has four propositions and its site s infinitely many. The failure of local BF at r requires a new treatment of this exit.

## Covering every test

Append as a single record a value $x_w$ at the endpoint of every finite legal **unreduced** word w from r, including the empty word. These are whole component objects. Require the following two conditions at every word.

* For each legal return R or J, the next value is exactly the return of $x_w$.
* For each entrance family $E_i$ or $H_i$, the next value equals the corresponding shift of $x_w$ for U-almost all i. Use any raw representative. Two give identical whole shifts on a large set.

Use exact equality throughout the record. Ordinary forest moves preserve the whole record. The requirements do not equate values at different words simply because they reduce to the same word in the component.

In the fixed case an individual projects to itself everywhere. In the growing case it projects to zero at r. On taking $E_i$ send x to $\max(x-i,0)$ and on taking J or $H_i$ keep the last value. These are surjections separately at every word, and agree with the component moves on a large set at every step for each fixed x. The R move resets to zero.

At a relation type use all records satisfying the two conditions. Component term evaluation at each w satisfies them. Indeed returns commute with term evaluation and shifts commute on a broad tree of a representative for each of the finitely many parameters. Intersect also with their large sets of correct one-step values. This works for the **whole** output, including an abstract with arbitrary local arguments. All ordinary term and box checks of [A common maximalist exit with Boolean intervals](proof-barcan-forest-single.html) therefore apply using an extra test of necessity at every w.

Every individual word projection is onto at all types. For relations, along the desired path work backwards through the return steps, which are onto since each has an entrance right inverse on representatives. At an entrance step freely prescribe that one successor as an exception. Fill out the other words by ordinary shifts. This defines a single admissible record. It can be used with arbitrary ordinary rows on the forest.

If every original argument necessarily passes, then the current universal holds at every w by these separate surjections. For any fixed w the entered universal **is top**, not just true. Indeed take the record of its scalar truth values. Follow the mandatory returns and at each node retain the U-large set of children for which the scalar at that child is the actual shift of the parent scalar. Choose representatives successively as suffixes of the representative at w. This gives a broad tree on which every bit is one. Thus the scalar at w is top, by the component equality criterion. This argument uses one record, without intersecting large sets over the original arguments. The ordinary forest surjections work as in the Boolean interval construction. This proves BF.

## Settings with the cover

**barcan-forest-retraction.** Use the fixed case alone. The positive-height and root finiteness arguments and the failure of Weak Rigid Comprehension in the Boolean interval construction are unchanged, since the entire extra record is kept and the top and bottom records are allowed. Both points of the component satisfy necessary Finite Inextensibility by the cited proof, so this bound holds necessarily. All ordinary sites have infinitely many propositions and individuals. Both component sites have infinitely many individuals, and Potential Infinity at t since all their Frege counts are standard and are realized at s. At r the Axiom of Infinity at t fails.

There is no scalar atom here. Every nonzero ordinary part splits by a fresh ordinal letter as in the full forest. In the extra record take a nonzero entry. It has U-many nonzero entrance children because a return undoes each representative entrance. Retaining just the subtree of one such child and setting everything else to bottom is allowed, with one exceptional first entrance at its parent. This gives a proper nonzero part. Thus even the two-element Boolean algebra cannot be represented, refuting Mathematical Possibilism.

**barcan-forest-stone** and **barcan-forest-shift.** Use the fixed and growing cases respectively. Append also the following independent exits.

1. Use the Stone space of the Boolean interval construction, replacing its terminal by the full integer group action model with ω individuals fixed by all translations. Use locally constant functions into whole group entities. The BF argument is unchanged, since each translation is bijective. For the Boolean interval take the scalar supported at the group identity on all Stone entries, zero elsewhere. Below this scalar the entries are just clopens. Thus the finite-family argument of the Boolean interval construction gives Mathematical Possibilism. The group has infinitely many propositions and individuals throughout.
2. Use a whole entry in the [symmetric return forest](return-forest.html#further-consequences-and-a-symmetric-variant), with ω individuals fixed under every move and label symmetry. The cited proof uses a singleton, but unchanged individuals merely add fixed arguments to its full supported tables. The support intersections, surjectivity grafts and scalar obstruction to Intensional Choice use no restriction on the number of fixed individuals. All ordinary sites have infinitely many individuals and propositions. This is a BF component, so onto projection to its root suffices. For failure of Intensional Choice take its necessarily inhabited unselectable request as this entry and use full requests on the other components and ordinary rows. Any selector projects to a forbidden one.

Both cases retain local Finite Inextensibility, failure of Weak Rigid Comprehension, necessary Potential Infinity at both types and the four-proposition point. In the fixed version individual Infinity holds necessarily. In the growing version r has only one individual but can realize every count at s.

## One further setting of the preceding construction

**barcan-forest-pinned.** Use the symmetric return forest as the ordinary rows, with the infinite individual stock of Dorr's K in [A common maximalist exit with Boolean intervals](proof-barcan-forest-single.html) fixed pointwise. Append only that K, with trivial action of the label symmetries and identity on individuals. Every current supported row is available, and the cutoff and protection requirements are respected because the K entries stay fixed. In a graft the K datum is copied everywhere, also where the ordinary residuals are made empty. Emptiness with the same K entry is still fixed by the required flips. The cited symmetric proof of BF, the omission arguments and failure of Weak Rigid Comprehension therefore apply. The K entry gives pure Possibility+ and the same failures of the boxed bounds as before.

The symmetric forest's two-member scalar sets at a fresh index still refute Relational Choice. Use bottom at K for these scalars and the sets naming them, and use the supported membership request with a fixed default on empty inputs. The flip fixes the input naming the two-member set and exchanges its members. The forest part of the scalar algebra is atomless by the color-blind splitting test. The K part has just one atom, the current-only bit, by splitting any occupied interpretation arrow using a fresh constant. Thus a four-element Boolean algebra cannot be represented, since both atoms of any interval would be atoms of the whole. Such a finite algebra is admitted and small. This refutes Mathematical Possibilism.
