# Comparison towers with common terminal rows

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

The root B satisfies Atomicity, Barcan, Boolean Completeness and Rigid Power. Strong Actuality holds throughout. Weak Rigid Comprehension fails at S. We modify the [comparison tower](proof-linked-ultra.html) by changing the intermediate reading and sharing the bottom rows.

## Shared rows and ultrafilters

Working in ZFC, use one individual throughout and interpret constants by that individual and top relations. Let T be a full extensional terminal. S has only its identity and one arrow to T for each free ultrafilter U on the natural numbers. Give a relation at S an arbitrary current extension and a sequence of T extensions modulo eventual equality. Its row at U is the U-limit of this sequence. These limits always exist since every T type is finite. They detect differences modulo eventual equality, since an infinite set of differences belongs to a free ultrafilter.

The root B has its identity, an arrow h to S and direct arrows n to T. Denote the composites via h to T by $\infty_U$. For each U add a separate copy of the tower with $D_0$=T. At $D_k$ for $k>0$ use the two arrows p,q to the preceding level and identify paths of each positive length out of $D_k$ containing q. Use unrestricted tables. All these domains are finite at each type. Write $d^U_{0,n}$ for the common direct n and $d^U_{0,\infty}$ for $\infty_U$. For k>0 give B arrows $d^U_{k,i}$ into this U's level k, for each $i\in\mathbb N\cup\{\infty\}$, subject to the chronological equations

$$
 d^U_{k,i}\,p=d^U_{k-1,i},\qquad d^U_{k,i}\,q=d^U_{k-1,\infty}.
$$

These respect all identifications. No other rows are identified. At B assign free extensions on the current and h rows, the direct n rows and every numbered row of each positive tower level. Prescribe the remaining row at each level of each tower by the U-limit of the corresponding numbered rows, including level zero. This is compatible with transport to S using the class of direct rows.

## Term interpretation and order

At each fixed U,k a parameter's entire transported value on $d^U_{k,n}$ agrees with its ∞ value on a U-large set. Only finitely many lower rows are involved and the rows along paths containing q are constant. Thus current term computations on all argument tuples respect these limits by intersecting for just the free parameters. At S the same calculation on sequence representatives works modulo eventual equality. Changing representatives of finitely many parameters changes only finitely many rows, uniformly on the full set of fresh arguments. Reading tables by composition gives all transport equations, including h since the ∞ rows determine the class. In detail, take application sections at transported parameters and compute abstraction on every local tuple. These rules commute with transport by the composition laws. This gives substitution and both conversions. Equivalence of bodies on all assignments makes the rows of their abstracts equal everywhere, giving Logical Equivalence. Current singleton tests and all observations separate values. At B inclusion is exactly inclusion on free rows by monotonicity of the limits. Hence arbitrary free-row unions followed by recalculation of limits give joins, with singleton observations atoms. Identity-only events give Strong Actuality throughout, since each is the current atom and becomes bottom at every proper successor.

## Barcan

Every S value lifts through h by choosing a representative. At any single numbered entrance to $D_k$ prescribe its current and all-p rows at that number. Prescribe the merged rows at each lower height at every other number of this tower, hence at its limit. The direct rows shared with other towers are prescribed only once, and one recomputes all other limits. This lifts arbitrary $D_k$ objects. Direct n projections also lift all T objects. Every occupation on a limit row recurs on a numbered row of the same kind. Thus if a test fails somewhere it fails at a free row, on the image of some current argument. This proves Barcan at B.

## Rigid Power

A rigid F at B contains the images of its current members by persistence. On a free row any surplus tuple can be omitted by a test with all other free rows full. Recomputing the limits gives full rows there too, since one omission affects only a single index. Every current member therefore necessarily passes. Weak inextensibility gives exact images on the free rows. Every limit row can be reached via a numbered entrance one height above and then q. Those unrestricted tables also have exact images for rigid fields by single omissions. Hence F has exact images everywhere.

For each U and k the extensions of F at $d^U_{k+1,n}$ agree with the corresponding limit extension for U-many n. At that limit every tuple has identical p and q projections, by exactness and the equations. Projecting the numbered images of all original members thus gives

$$
 d^U_{k,n}x=d^U_{k,\infty}x \qquad\text{simultaneously for every current }x\text{ in }F
$$

on this one U-large set. Consequently every subset of the current extension of F has an admitted exact image table. Indeed all required U-limits are respected by the direct images, including the common direct rows whose sequence represents the restriction through h. Exact image tables are rigid by composition.

At any destination a rigid part of the transported F therefore lifts by taking its inverse image among F-members and using this exact table. Its image has the requested current extension and so is the requested rigid part by uniqueness. This also works at S without assuming general exactness of S fields. Since membership in the power persists, the power has exact images and is rigid at B.

## Failure of Weak Rigid Comprehension

At S partition the naturals into infinitely many infinite sets $A_j$. Take all the scalars with current bit false and terminal sequence the indicator of $A_j$, one per j. If their current field had a weakly rigid spelling, take a representative sequence for this spelling's terminal extensions and let L be the indices where that extension accepts the true terminal bit. Persistence requires L to contain all but finitely many points of each $A_j$. Otherwise choose a free ultrafilter on an infinite difference $A_j\setminus L$. At this arrow the corresponding scalar goes to true but the transported field excludes true. Delete from L one point in each $A_j$ and use as tester the full current field with terminal rows always accepting false, accepting true exactly on the reduced L. Each generating scalar passes necessarily, whereas the removed infinite set lies in a free ultrafilter witnessing failure of inclusion. This contradicts weak inextensibility.
