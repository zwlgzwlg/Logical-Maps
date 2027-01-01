# Rigid Power in all three random graph models

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

**Theorem.** The auxiliary, terminal and counted versions of [Random graph embeddings that miss one vertex](counted-random-graph-returns.html) all satisfy necessary Rigid Power. The key is to apply the missing-vertex test to the pins of the members of an arbitrary rigid relation.

Write gf for f followed by g. Keep the target and both counts fixed when comparing arrows, and include the marker in pins at O. Write F_f for the extension of the transported relation at the target. A finite vertex pin for a tuple means a pin determining its **whole** transported value, not just its current extension. We suppress the fixed core and the point recording the counts.

## The weak copy

Use the published amalgamation calculation. For a current tuple field U invariant under the symmetries fixing M pointwise, its unique weakly rigid copy has rows
$$
 K(U)_f = \{f'x:x\in U,\ f'|_M=f|_M\}.
$$
Here and below the agreement includes the same target and counts. Weakly rigid copies are unique by testing each against the other. Thus if F is rigid, this formula holds at its source and again at every visit, using the current extension there. If f is onto on graph vertices, the displayed set is just f[U]. Indeed on a pin of x together with M, the partial map given by the graph map $f^{-1} f'$ extends to a source symmetry fixing M. At O this uses the marker in M. This calculation does not require the inverse graph map to be an allowed return.

## A rigid field at E has a common pin for all members

A finite pin for a tuple at E can be intersected with any other such pin. For pins P,Q and maps f,g agreeing on their intersection, make a copy of Q over that intersection, avoiding all the remaining images under f and g. Prescribe its edges to each of the two images of P as required by the original graph on P and Q. If those images overlap outside their common part, first interpolate a third copy of P disjoint from both outside the intersection and use the argument twice. With disjoint images the prescriptions agree. Extend both partial embeddings into the target, avoiding the marker when required. We have connected the original maps by agreements on P, then Q, then P, without changing counts. Thus the intersection pins. The random graph extension property gives the interpolating map and all the indicated extensions, including into the old part of O.

Now let F at E be rigid with pin M and extension U. For any b outside M, choose a zero-label graph isomorphism k from O onto E with k(∗)=b. Choose a zero-label c from E into old O such that kc fixes M pointwise. Then $F_{kc}=U$. At c the weak-copy formula gives every member a pin avoiding ∗, since every contributing arrow omits ∗ and the image of a tuple pin pins the transported tuple. At k apply the formula **again**, now to cF at O. Every contributing map sends ∗ to b, so the image of a pin avoiding ∗ avoids b. Thus every member of U has some pin avoiding b. Intersect a given member's finite pin with one such pin for each of its points off M. This proves that M itself pins every member individually.

## Passing through E

At any of R, O, E choose a zero-label graph isomorphism k to E, using the identity at E. If F is rigid with pin M and extension U, then $F_k=k[U]$ and k[M] pins kF. Hence k[M] pins every kx for x in U. All arrows f out of this source factor as gk except possibly

* invertible endomorphisms, including pure integer shifts, and
* the arrows from R into O at first count zero.

Indeed after removing k the remaining graph map is allowed from E, with precisely the same counts. For an arrow of the factored kind, every arrow agreeing on M also factors in this way. At O the marker in M distinguishes the invertible zero-count case. Consequently $f'x=fx$ for every x in U whenever f and f' agree on M in the weak-copy formula. Thus $F_f=f[U]$ on all factored arrows.

Take **any** supported subset V of U and form K(V) with its pin enlarged by M. It entails F by weak inextensibility and persistence. On factored arrows its images are exact by the same argument. At invertible arrows the images are exact as well. In the exceptional R to O case the first image need not be exact. But for every noninvertible continuation l the composite lf factors through k. Therefore
$$
 (lf)[V]\subseteq l[K(V)_f]\subseteq K(V)_{lf}=(lf)[V].
$$
The first inclusion uses persistence of the original members, the second uses persistence at every visit, which follows from weak rigidity. For invertible l equality holds by invertibility. Consequently K(V) is rigid. More explicitly, after a factored move all composites still factor, so all further images are exact. After an exceptional move the equality just proved gives the same conclusion. At invertible moves the original weak rigidity transfers by the inverse. At T all moves are invertible.

## Lifting parts

For a factored f=gk take a rigid part at the destination with extension D inside $f[U]$. Its inverse image V inside U is supported by M. A symmetry fixing M acts after k as a graph symmetry fixing k[M], so fixes kx for each x in U. Hence it preserves the inverse image. The rigid K(V) projects to the given part by exactness and uniqueness. At invertible moves use the inverse.

For R to O it suffices first to take graph isomorphisms f. Here $F_f=f[U]$ by the onto calculation. Pull D back as before, adding to M the inverse image of a pin of D including ∗. A source symmetry fixing these points conjugates by f to a target symmetry fixing the pin of D. Thus V is supported and the same lift works. For weak inextensibility of the power predicate, if a tester fails on a rigid part at any exceptional arrow, complete that arrow on the joint pin of F and the tester to a graph isomorphism. Both transported parameters are unchanged, contradicting the lift just proved. This is the only place where a lift at every individual arrow is replaced by agreement on a tester.

So the property of being a rigid part is weakly inextensible at each site. It is persistent because rigidity and inclusion are boxed. Applying this conclusion at every visit proves the theorem.
