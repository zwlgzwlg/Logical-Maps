# When settling words allow recovery

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 1 January 2027.

In [settling words with intervening moves](settling-words-over-partial-isomorphisms.html) allow **any** monoid O of intervening moves and impose just the common settlement condition, with no support condition. Logical Necessity, necessary McKinsey and Modal Well-Ordering hold throughout. Then

* BF at t is equivalent to left cancellation in O, and in that case necessary BF holds at all types.
* Given left cancellation, Irrecoverability is equivalent to O being a group.

In particular one can take O to be the natural numbers under addition. Equivalently, add one freely repeatable move v to the sentence alphabet and require settlement only along branches containing infinitely many sentence letters. This is an instance of the existing construction.

## Details

Use chronological products. There is one object, one individual and the free product of O with the free monoid on sentence letters. An arrow has unique normal form
\(f_0A_1 f_1\cdots A_n f_n\)
where each \(f_i\in O\) may be the identity. Call an arrow positive when it contains at least one sentence letter. At each relational type take tables F of extensions on the already defined argument domains for which along every infinite sequence of successive positive arrows the residual \(F_w(u)=F(wu)\) at some finite prefix w is constant. Evaluate at the identity.

The [common argument](settling-words-glued-constants.html) applies verbatim. Prepending any arrow preserves settlement by merging it with the first positive segment. On each branch the finitely many parameters of an abstract settle jointly, hence have identical whole residuals throughout the remaining cone. This gives identical extensions on all local tuples there. Slicing and composition give application and conversion. Constant tables supply all current tests, and differences are detected at some arrow and tuple, giving C. A constant table of a well-order witnesses Modal Well-Ordering. Following a branch to settlement gives McKinsey, necessarily since the object is unchanged. For each realizable sentence assign a realizing interpretation, and on the sector with this first sentence letter give each constant the corresponding table after the letter, ignoring the initial O move. Use empty rows elsewhere. Settlement follows by passing the first letter and then settling the assigned table. At the assigned letter all prescribed whole values occur. Conversely any possible reading of the constants supplies actual values at this same object. This gives Logical Necessity for any set-sized signature, in particular both witnessed directions.

## Barcan

If O is left cancellative, so is the free product by the normal form. For any arrow a and any table Y define X on the right ideal aM by \(X(au)=Y(u)\), and give it empty extensions off the ideal. It settles. Along a branch, once a prefix contains strictly more sentence letters than a, membership in aM is fixed for every continuation. Indeed the initial letters, intervening factors and the O factor immediately following the last required letter are then fixed, and it is just that last O factor for which left divisibility is tested. This also covers a in O. If in the ideal, pass to settlement of the corresponding residual of Y along the remaining branch. Thus every transport is onto, including at individual type. This proves BF throughout.

Conversely if \(ac=ad\) for distinct c,d in O, the scalar true just at c is admitted, but no residual at a distinguishes c and d. A tester accepting all propositions except this one at a alone is admitted since after one positive step it is constantly full. It necessarily accepts each present proposition but fails to be universal at a.

## Recovery

If O is a group, a passage entirely within O cannot make a present truth impossible, by inversion. Failure of Irrecoverability at p would permit successive passages from p through its loss back to p, each making some truth of its starting point impossible. Every passage must be positive. Settlement along the resulting sequence contradicts the next loss, as in the published involution argument.

Otherwise take a nonunit v. Under left cancellation any right inverse is an inverse, so v has none, and its powers are pairwise distinct. The proposition p true exactly at the even powers of v is admitted, since the first positive step makes it permanently false. It is true here. At each p occurrence take the local truth q true only at the identity. One v loses p, another regains it, and no further continuation can restore q since \(v^2\) has no right inverse. Thus no p occurrence satisfies the recovery condition. This proves the claimed separation.
