# Numbered doublets and proper retracts

Two modifications of the paired-site construction give rather different local modal collapses. In the first, every truth is 5-necessary and the two hats agree, but some truth is not two-hat necessary. In the second, every truth is two-hat necessary and there is a true strong atom, but some truth is not ND-necessary. Both constructions preserve signature Possibility+.

## Modal observations

Write $N=\Box_{\ne}$ and $H=\hat{\hat\Box}$. At an arrow $h$, the condition $\Diamond_{\ne}q$ on the transported proposition has the following useful form:

> For every proposition $b$ true at the target of $h$, there are successive arrows $k,l$ such that $q$ holds at $kh$ and $b$ holds at $lk$.

This is just the dual of the defining existential for $N$. In particular the tests $b$ range over admitted propositions at the target, not merely transports from the source.

Recall the modal facts used in the public paired-site argument, **Paired sites with a Cantor family of pinned-substitution entrances and Stone terminals**, under the separation of 5-necessity from two-hat necessity. For clarity, they follow directly from the S5 laws. If $X$ is an S5 operator with dual $M$, then $Mq\to\Diamond q$ by normality relative to necessity. By B, $q\to XMq$. Hence a witness to $Np$ gives $Xp$. Dually $Mq\to\Diamond_{\ne}q$, so the same argument gives $Hp\to Xp$. These arguments apply at every continuation with the transported operator.

Also, for a property $D$ of propositions,
$$
(\forall u\,X(Du))\to X(\forall u\,Du).
$$
Indeed, put $r=\forall u\,X(Du)$. At every continuation, for each proposition $u$ there, normality and S5 give $Mr\to MX(Du)\to Du$. Thus $Mr$ necessarily implies $\forall u\,Du$, and B gives the result from $r$. This proof does not presume that the underlying necessity satisfies Barcan. We will apply it separately to every S5 operator counted by $\Box_5$.

## A common absorbing entrance

Take the first model of the public construction **Paired sites with unrestricted Barcan** at its evaluation object $w$, with its one public proposition constant. Only its signature Possibility+ and its action-model semantics are needed. Call this old model $K$.

In each new core give every object the individual domain of $w$, with identity transport on core arrows. From every core object provide an entrance to $w$, followed by all old continuations. Precomposition by a core arrow leaves the entrance unchanged. There are no arrows back from the old model.

At a core source $s$, an entity of relational type $\bar\sigma t$ consists of:

* a table assigning to each core arrow $h:s\to v$ a subset of the product of the actual domains $D_{\sigma_i}(v)$;
* one whole old entity of that relational type at $w$.

The parts are independent. For propositions the table consists of truth values. In the first construction require a finite source pin: arrows to the same target agreeing on that pin have identical table entries. In the second impose no restriction. Core transport precomposes the table and fixes the old entity. Entrance transport takes the old entity itself. Give the public constant its old value at the entrance and, for example, constantly false core entries.

These are action models of the form used in the public paired-site construction. Here are the closure details relevant to the modifications. Domains are defined by type recursion. Precomposition transports a pinned table to one pinned by the image of its pin. Two core arrows to the same target agreeing on a parameter's pin transport that parameter to literally the same entity: all further core compositions still agree on the pin, and the entrance components are identical. Composition through an entrance is therefore respected as well. Equality of relational entities is equality of their entire data, equivalently coextension at every continuation, since old entities themselves satisfy the corresponding extensionality condition.

For an abstraction take its table entry at $h$ to be the extension of its matrix with parameters transported by $h$, allowing all arguments at the target. A common finite pin for the parameters suffices, by literal equality of those transported parameters. This argument remains valid for matrices containing quantifiers of arbitrary higher types, since the target and its entire quantifier domains are unchanged. At the entrance take the old abstraction on the old parameter values. Its further transports are correct by old term closure. This gives the abstraction induction, with application, logical operations and identity evaluated by the action semantics. In the unrestricted finite core the same induction needs no pins.

Each new evaluation object satisfies signature Possibility+: use the old witnesses after the entrance, which preserves all individual tuples and the named interpretation. In particular this yields the pure schema including the empty tuple. It also gives signature Distinctness: if a closed identity is not derivable, its negation is consistent and hence possible, whereas literal identity is preserved by every transport.

Finally, if a pure formula has a possible existential witness, its instance at distinct fresh matching signature constants is consistent. Otherwise generalizing the refutation on the fresh constants would refute the existential. Signature Possibility+ for the resulting closed formula supplies the required possibility. This verifies the possibly-witnessed schema, including the empty tuple, for the stated signature.

## Numbered doublets

Let $W$ contain doublets $B_n=\{(n,0),(n,1)\}$ for $n\in\mathbb N$, and let $V$ contain these and one singleton $*$. Use all block-preserving functions subject to this additional condition: whenever the image of a doublet has two elements, the map on that doublet is the identity on its numbered points. A collapsed doublet may be sent to any point, and a singleton may be sent anywhere. These maps contain identities and are closed under composition, since a collapse cannot be undone by postcomposition. Use the finitely pinned construction above and evaluate at $W$.

Enlarge finite pins to whole blocks. For a finite collection $P$ of doublets write $g_P$ for the proposition supported on core endomorphisms of $W$ fixing $P$ pointwise, with old value bottom. It is true. If $\Diamond g_P$ holds at $h$, then $h$ is a core arrow fixing $P$ pointwise: the witnessing return precludes collapse on $P$, and the additional condition precludes every other movement there.

### The missing singleton is 5-necessary

Define a property $D$ of propositions by a target-only table. At $W$ it includes every proposition. At $V$ it includes exactly the propositions whose core tables admit a pin omitting the singleton. Take its old value to be top. This is an admitted empty-pin property; the condition concerns existence of a pin for the whole core table, not its current truth value.

Put $a=\forall u\,Du$. Its core truth value is exactly the condition that the target is $W$. Indeed at $V$ the proposition supported on endomorphisms fixing $*$ has no pin omitting $*$: compare the identity with a map fixing every doublet but moving $*$. At all old continuations $a$ is true.

For any proposition $u$ at $W$, choose a doublet pin $P$. At every arrow admitting a return to $g_P$, the transported $u$ has a pin consisting of the very same doublets. Hence $g_P$ witnesses $N(Du)$. For each S5 operator $X$ we consequently have $\forall u\,X(Du)$, and the modal observation gives $Xa$. Thus $\Box_5a$.

In fact **every truth at $W$ is 5-necessary**. If $p$ is true with doublet pin $P$, then $g_P$ witnesses $N(a\to p)$. For at a core target satisfying $a$ the arrow must be an endomorphism of $W$, and agreement with the identity on $P$ suffices for $p$. No old arrow admits a return to the guard. Combining $X(a\to p)$ with $Xa$ proves $Xp$ for every S5 operator.

### The two hats agree locally

For any true $q$ at $W$ with doublet pin $P$, we claim
$$
\Box(\Diamond g_P\to\Diamond_{\ne}q).
$$
An arrow $h$ satisfying the antecedent fixes $P$. If its target is $W$, then $q$ already holds at $h$, and identity continuations suffice for every true test.

Otherwise its target is $V$. Given any true test $b$ there, choose a doublet $B_j$ outside its finite pin. Let $k:V\to W$ fix all doublets and send $*$ to $(j,0)$. Let $l:W\to V$ fix all other doublets and collapse $B_j$ to $*$. Both maps are allowed. Then $kh$ fixes $P$, so $q$ holds there, and $lk$ agrees with the identity on the pin of $b$, including the singleton if present. This proves the claim by the dual characterization above.

If $q$ witnesses $Hp$, the claim shows that $g_P$ witnesses $Np$. Thus $H$ implies $N$ at $W$. Nevertheless the inclusion $i:W\to V$ satisfies $\Diamond_{\ne}q$ for every true $q$: it fixes every doublet and admits a return to every $g_P$. Since $a$ is false at $i$, no such $q$ witnesses $Ha$. The true 5-necessity $a$ is therefore neither two-hat nor ND-necessary. The necessary version of the first implication fails by reflexivity.

## A proper retract

For the second construction use objects $S,T$ and arrows $i:S\to T$, $k:T\to S$ with $ki=1_S$. The only other arrows are the identities and $e=ik\ne1_T$, with $e^2=e$. This category is realized by inclusion of one point into a two-point set and the unique retraction, taking only the arrows generated by those maps. Use unrestricted tables and evaluate at $S$.

Let $d$ be supported exactly on $1_S$, with old value bottom. It is true and strong. At $1_S$ its support is a single arrow; after $i$ its support is exactly the single arrow $k$; at every old continuation it is bottom. In each case, for every proposition at the target, the transported $d$ entails that proposition or its negation, as witnessed by its truth value at the sole supporting arrow when there is one. This establishes the required boxed universal, not merely current atomicity.

At $i$, the test supported exactly on $1_T$ defeats $\Diamond_{\ne}d$. Indeed the only possible continuation making $d$ true is $k$, and no further arrow returns $k$ to $1_T$: the only candidate gives $ik=e$. At old arrows even ordinary possibility of $d$ fails. Consequently $\Diamond_{\ne}d$ can hold only at $1_S$, and $d$ witnesses $Hp$ for every current truth $p$. All truths are therefore 5-necessary as well; conversely 5-necessity implies truth by T.

But $d$ is not ND-necessary. For every true test $q$ at $S$, the arrow $i$ satisfies $\Diamond q$ by the return $k$, while $d$ is false there. Thus $d$ simultaneously witnesses the failures of 5-necessity implying ND-necessity and of two-hat necessity implying ND-necessity.
