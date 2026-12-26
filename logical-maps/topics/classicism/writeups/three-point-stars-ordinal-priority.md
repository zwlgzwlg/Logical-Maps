# Descending maps with three-point stars

This replaces the unpaired-point argument of [paired and unpaired priorities](paired-and-unpaired-priorities.html) by an order-decreasing calculation. The gain is Grz together with an infinite inextensible field and necessary Finite Weak Rigidity. The priority factor is the free-ultrafilter version of [ordinal priority](ordinal-priority.html).

## Maps and priorities

Take ω₁ consecutive four-element blocks in well-order, with members $x<d<b<u$ in each block. The first point x is isolated. The other three form a star with centre d and tips b,u. Two points are adjacent just if one is the centre and the other a tip in the same star. Write s for the least point and E for the set of isolated points. Take as ordinary moves all maps h satisfying

$$
h(x)\le x,\qquad h(x)\text{ adjacent to }h(y)\implies x\text{ adjacent to }y.
$$

These conditions compose and force h(s)=s. Erasing any one point v to s and fixing all others is an allowed map e_v. In particular, if h sends an isolated point to d it has neither b nor u in its image.

Use ω₁ priorities and columns n in ω. The empty word is the identity. Each nonempty word of letters (i,n) reduces to the first letter of least priority. The ordinary moves commute with this operation. At each relational type a raw table assigns arbitrary extensions to pairs (word,h), subject to one common finite ordinary pin S and a priority cutoff c. At a fixed word the row depends only on h restricted to S. At (i,n) with i>c it equals the empty-word row for that same h. Compare tables on all ordinary moves at the empty word and, separately for each i, on a free-ultrafilter-large set of columns simultaneously for all ordinary moves.

Transport by (w,h) gives the table at (v,g) by reading the old one at (wv,gh). At individuals use h only. Ordinary shifts preserve the rules and give identical whole residuals for maps agreeing on a pin. Priority shifts keep lower rows and repeat the new current row above and at the given priority. Equivalent representatives give equivalent shifted tables on a large set of columns at each priority simultaneously for all ordinary moves. The usual term calculation on shifted parameter classes therefore applies with union pins and maximum cutoff, including under abstraction over every bound object. There is no requirement that one isolated column act on classes. Current extensions are unrestricted by using constant tables. Concatenation gives substitution and both conversions, the ordinary current clauses give H and H-equivalent formulas give identical abstracted tables. This proves C. In particular a box requires current-word truth for every h and, at each priority, a large set of columns on which truth holds for every h. Frege finiteness is ordinary, by the available inductive field of standard numerals and the standard finite deletion rule. Each pure closed verdict is necessary because there is just one site.

## Grz and .2

For a true scalar p take the least priority i for which an ultrafilter-large set of columns has **some** ordinary move making p true. There is such a row by the cutoff. For each of these columns choose a true move h minimizing its finite pin image lexicographically in the individual well-order. Any subsequent move can only decrease each entry of the image. At this column a loss cannot be followed by recovery using only the same or higher priorities and ordinary moves. Indeed those priorities stutter, and on a recovery the image tuple would return to its minimizing value, so it could not have changed at the loss. At each lower priority j, on a large set of columns p is false for every ordinary move. A shift there gives necessary falsity, by the same absence of true columns modulo the ultrafilter at each yet lower priority separately. Thus each chosen h witnesses p ∧ □(¬p → □¬p) at its column. This proves Grz. Neither uniformity of h nor a countable intersection of large column sets is needed.

For .2 let r send all points to s. If p is possibly necessary then p is true at r in a large set of columns of priority zero. Indeed a box at the empty word or any higher priority implies this by continuation, while a box at priority zero implies truth at r in that same column because r composed after any h gives r. Possible occurrence at priority zero means occurrence in a large set of columns by the ultrafilter. Conversely this large set of r-hits ensures □◇p. At every higher priority or the empty word a continuation to those columns suffices. At priority zero itself the r continuation works in every one of those columns for every h. This proves .2.

## The common test at a star site

The next two arguments use only the following features of the site.

* Each ordinary tuple has a finite pin and a priority cutoff. At each priority, necessity tests all ordinary moves on a common large set of columns.
* One can use a tester missing a specified tuple under a finite test on a move, either at all priorities or outside an initial segment. One can also omit a countable list of tuples, one per column at a single priority. The ordinary tests may be activated only while a given finite core survives, provided the tuples considered are already fixed by that cut.
* An extra coordinate unchanged by the ordinary and priority moves does not affect equalities between their images of a fixed tuple. Give omission testers top at a compulsory return. In proving inextensibility, check the compulsory return separately.

The [marked construction](descending-star-returns.html) shows how to obtain the common core before applying these tests. In the [Cohen interpretation](three-point-stars-cohen.html), tests of necessary acceptance require Boolean one. We specify below the only change to the final choice of a sequence.

## The unpaired field is inextensible

Give E as the constant extension at every row. Suppose X necessarily accepts each current member of E. To prove inclusion at the empty word for a given y in E, choose x in E above y outside the pin of X. Modify any h at x alone to output y, a permitted change leaving X unchanged. This proves acceptance of y.

For a fixed priority, suppose inclusion fails on a large set of columns. In each such column choose a missed y(n) in E and ordinary move h(n) there. A single x in E off the pin is above all the y(n), since the sequence is countable. Changing h(n) at x to y(n) in each column contradicts necessary acceptance of x on a large set of columns simultaneously for all ordinary moves. This proves weak inextensibility. The entire E predicate is unchanged by shifts, so the property is inextensible. Its extension is infinite.

## Pinning weakly rigid fields

Let P have weak rigidity and current extension U. Enlarge its finite pin S to contain s and close it under entire four-element blocks. For every ordinary map fixing S, its pointwise action carries U into U by weak persistence. We show e_v y=y for each tuple y in U and each v outside S.

If v has a neighbour w, choose an isolated z above w outside S. If h(z)=w, v is absent from the image of h. Thus all tuples transported by such h, even after any priority move, are fixed by e_v. If y is not fixed, the tester omitting just y whenever h(z)=w accepts every transported tuple. But some such h fixes S, by sending all remaining unspecified points to s. There P still contains y. This contradicts weak inextensibility.

If x outside S is isolated, use the star d,b,u of its own four-element block, which is disjoint from S. Choose an isolated z above u outside S. Call h eligible when it fixes S, sends z to d, and sends no point of the block of x to x or d. Eligibility has a finite pin. Inputs below x cannot go to x or d by descent, so only inputs above u can go to either. It is attained by fixing S, sending z to d and all other unspecified inputs to s. For any eligible h form f by changing every output x to b and every output d to u. Neither tip was in the original image, all altered inputs exceed u, and the new tips have no adjacent output because d has disappeared. Thus f is allowed and fixes S. The map j sending b to x, u to d, d to s and otherwise acting identically is also allowed. Its image omits both tips. We have

$$
jf=h,\qquad j\,e_b f=e_x h.
$$

Consequently if fa belongs to U then e_b fixes it by the first case, so e_x fixes ha.

If y in U were not fixed by e_x, use the tester omitting only y at eligible h and only at the empty word or priorities above P's cutoff, otherwise full. Each a in U passes necessarily. At the empty word fa belongs to U. At any higher priority, weak persistence gives a large set of columns on which P accepts the shifted a for every ordinary move, in particular each f. There P displays U at f, so the same calculation shows that each eligible h sends the shifted a to a tuple fixed by e_x. The tester nonetheless misses y at the empty word and an eligible h, contradicting weak inextensibility. This proves the claim.

Each tuple y of U now has a representative pinned by S. Indeed the map r fixing S and sending everything else to s fixes y since it acts like the product of the finitely many erasures off S on any chosen tuple pin. Applying r to its representatives gives the required pin.

If U were infinite choose distinct tuples y(n) in it with such representatives. More generally it suffices to choose distinct S-pinned tuples with **nonzero** current P-entry. In the Boolean-valued construction choose these in the ground. The ground set of eligible tuples contains the actual U and is therefore infinite. Their representatives have a common countable label support by taking the union of their supports. Take k below i above all their priority cutoffs and that of P. Use a tester full except at (i,n) with h fixing S, where it omits y(n). Every a in U necessarily passes. On its chosen S representatives the ordinary move has no effect. If two distinct n gave hits, a further shift at k on a common large set of columns would equate the same k residual of a to the two distinct y(n), since they are fixed at k and the k priority forgets the i column. Hence at most one n fails. But P at the identity ordinary move repeats its current row at every such column. Each omitted tuple has nonzero entry there, so inclusion fails. This proves Finite Weak Rigidity.

For the two single-site cases this proves necessity as well. In the return constructions the isolated field and its failure of finiteness at the star site refute necessary Finite Inextensibility at the base. For necessary Finite Weak Rigidity the [separate diagonal at the base](descending-star-returns.html) supplies the remaining local assertion. These transfers use that the pure assertion at the star site has the same current truth at each entrance, independently of its index. This remains true for a cofinite entrance filter.

OpenAI Codex, prompted by Daniel Kodsi, 24 December 2026. Common form for the different star sites by OpenAI Codex, prompted by Daniel Kodsi, 25 December 2026.
