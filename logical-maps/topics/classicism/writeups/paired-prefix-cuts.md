# Paired sites with comparable cuts

We work in ZFC. This modifies [paired individuals](paired-individuals-two-object.html) by requiring that any collapse act on an entire final segment. That orders the arrows out of each object by factorization. The two interpretations below differ only in their evaluation point.

## Moves

Let $W$ consist of pairs $\{b_n,b'_n\}$ indexed by $n\in\mathbb N$. Put $V=W\sqcup\{*\}$. Use these as auxiliary sites, with one object-language individual at each. Between these two objects allow identities, the inclusion $h:W\to V$, and the following cuts from **either** object to **either** object.

A cut $T_{n,z}$ fixes the ordinary pairs of index below $n$. It sends everything else, including any source $*$, to the single target point $z$. The point $z$ can be any ordinary point of index at least $n$, or the target $*$ if present. These functions compose. Two successive cuts give a cut at the smaller index, since a cut at $n$ never brings points at or above $n$ into the fixed prefix. Inclusions cause no problem. Add a third object $o$ with only its identity outgoing, and a unique exit to $o$ from each of $W,V$.

Any two arrows from one object are comparable by postcomposition. Of cuts with indices $n\le m$, the cut at $n$ factors through the one at $m$ by applying the cut at $n$ with the desired output. Every cut from $W$ factors through $h$. Every exit factors through every other arrow from its source. Thus two arrows cannot respectively settle $p$ while falsifying $q$ and settle $q$ while falsifying $p$. This proves .3 everywhere. Also every proposition can be settled at $o$, giving necessary McKinsey.

## Interpretation

Use one individual throughout. At $o$ take the usual full type hierarchy. At a core object $v$ an entity of relational type $\sigma_1\ldots\sigma_k t$ assigns to each arrow out of $v$ an arbitrary extension on the corresponding argument domains at its target, subject to one restriction. There must be a finite pin of source sites such that core arrows to the same target agreeing on the pin have equal rows. The exit row is unrestricted. For $k=0$ rows are bits. The construction is by induction on types. Transport is by precomposition of tables, and the image of a pin is a pin. Arrows agreeing on a pin and with the same target transport the entire entity identically, by comparison after each continuation.

Truth and application use the current extension. The row of an application or abstract at an arrow is calculated with the parameters transported along the arrow, using all target arguments in the case of an abstract. The union of the finitely many parameter pins suffices, including when a bound variable ranges over the entire target domain. The interpretation commutes with transport by composition, giving substitution, beta and eta row by row. Classical operations and quantifiers use their ordinary current interpretations, identity compares entire entities, and singleton extensions are available at the identity row. All individual names denote the unique individual and all relation names denote top. This validates H. An H-provable equivalence gives equal extensions at every row for every assignment of the bound arguments, so the abstractions are identical, as required for Logical Equivalence. Thus C holds. Box tests all arrows since equality to top tests all rows.

We use two C facts from [Varieties of necessity](../index.html#background/varieties). Two-hat necessity implies 5-necessity, and 5-necessity satisfies Barcan at type $t$. Also $\Diamond_{\ne}q$ says that for every true $r$ there is a continuation making $q$ true with $r$ still possible.

## At W, 5 can exceed two hats

Let $P$ be true except at core arrows to $V$. Let $Y^{tt}$ accept every proposition at targets $W,o$ and at $V$ just the propositions with some pin omitting $*$. The rows depend only on the target. The test at $V$ is proper. Indeed, the proposition testing whether a core arrow to $V$ takes $*$ to $*$ has no ordinary pin. Compare the identity with a cut into $V$ beyond any proposed ordinary pin, having an ordinary output. Hence $P=\forall z\,Yz$ as propositions.

Fix any proposition $z$ at $W$, and enlarge its pin to finitely many complete pairs. Let $q$ require a core endomorphism fixing these pairs pointwise. It is true. At any core arrow with $\Diamond_{\ne}q$ the guard $q$ is still possible, so that arrow is injective on the pinned pairs. It cannot send either point of such a pair to $*$, since then it would collapse the pair. Thus the transported $z$ passes $Y$, and the terminal row passes it too. This proves $\hat{\hat\Box}(Yz)$ for every current $z$. Barcan for $\Box_5$ now gives $\Box_5P$.

At $h$ the proposition $P$ fails. Yet for every true $q$ at $W$, $\Diamond_{\ne}q$ holds at $h$. Given also a true $r$ at $V$, choose $n$ beyond the ordinary pins of both. Follow $h$ by $f=T_{n,b_n}:V\to W$, then $g=T_{n,*}:W\to V$. The composite $fh$ fixes the pin of $q$, and $gf$ fixes the pin of $r$, including $*$ if present. Thus $q$ holds after the return and $r$ is still possible there. This defeats every candidate witness to $\hat{\hat\Box}P$.

## At V, two hats can exceed ND

Let $T$ be true except at core arrows to $W$. Use the true guard $q$ requiring an endomorphism fixing $*$. At any arrow to $W$, the singleton has gone to an ordinary point. Test there by the true $r$ requiring an endomorphism fixing its pair pointwise. A return restoring $*$ must collapse that pair, after which $r$ is impossible. Thus $\Diamond_{\ne}q$ fails wherever $T$ fails, proving $\hat{\hat\Box}T$.

For any proposed true ND guard at $V$, take $n$ beyond its ordinary pin. The cut $f$ above falsifies $T$ while the continuation $g$ restores the guard. So $\Box_{\ne}T$ fails.

## At W, two hats imply ND

OpenAI API researchers and OpenAI Codex, prompted by Daniel Kodsi, 24 December 2026.

Let a true $q$ witness two-hat necessity of $p$ at $W$. Enlarge its pin to a nonempty finite union $F$ of whole pairs. Let $r$ hold just at arrows to $W$ fixing $F$ pointwise. This is true and pinned by $F$. At any arrow $a$ with $\Diamond r$, the target is a core object and $a$ is injective on $F$. A cut either fixes or collapses each whole pair, so $a$ fixes $F$.
Given any locally true $s$ there, take $n$ beyond $F$ and the ordinary points in a pin of $s$. Follow $a$ by $f=T_{n,b_n}$ into $W$. Then $fa$ gives $q$. Also $s$ remains possible after $f$. For source $W$ the cut fixes its pin, and for source $V$ composing further with $T_{n,*}$ restores the pin including $*$. Hence $\Diamond_{\ne}q$ holds at $a$ and so does $p$. This makes $r$ a witness for $\Box_{\ne}p$.
