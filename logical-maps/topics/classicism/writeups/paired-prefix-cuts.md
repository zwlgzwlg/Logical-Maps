# Paired sites with comparable cuts

We work in ZFC. This modifies [paired individuals](paired-individuals-two-object.html) by requiring that any collapse act on an entire final segment. That orders the arrows out of each object by factorization. The argument below also treats countable pins, moving pairs and filtered copies of the same cuts.

## Moves

Let $W$ consist of pairs $\{b_n,b'_n\}$ indexed by $n\in\mathbb N$. Put $V=W\sqcup\{*\}$. Use these as auxiliary sites, with one object-language individual at each. Between these two objects allow identities, the inclusion $h:W\to V$, and the following cuts from **either** object to **either** object.

A cut $T_{n,z}$ fixes the ordinary pairs of index below $n$. It sends everything else, including any source $*$, to the single target point $z$. The point $z$ can be any ordinary point of index at least $n$, or the target $*$ if present. These functions compose. Two successive cuts give a cut at the smaller index, since a cut at $n$ never brings points at or above $n$ into the fixed prefix. Inclusions cause no problem. Add a third object $o$ with only its identity outgoing, and a unique exit to $o$ from each of $W,V$.

Any two arrows from one object are comparable by postcomposition. Of cuts with indices $n\le m$, the cut at $n$ factors through the one at $m$ by applying the cut at $n$ with the desired output. Every cut from $W$ factors through $h$. Every exit factors through every other arrow from its source. Thus two arrows cannot respectively settle $p$ while falsifying $q$ and settle $q$ while falsifying $p$. This proves .3 everywhere. Also every proposition can be settled at $o$, giving necessary McKinsey.

## Interpretation

Use one individual throughout. At $o$ take the usual full type hierarchy. At a core object $v$ an entity of relational type $\sigma_1\ldots\sigma_k t$ assigns to each arrow out of $v$ an arbitrary extension on the corresponding argument domains at its target, subject to one restriction. There must be a finite pin of source sites such that core arrows to the same target agreeing on the pin have equal rows. The exit row is unrestricted. For $k=0$ rows are bits. The construction is by induction on types. Transport is by precomposition of tables, and the image of a pin is a pin. Arrows agreeing on a pin and with the same target transport the entire entity identically, by comparison after each continuation.

Truth and application use the current extension. The row of an application or abstract at an arrow is calculated with the parameters transported along the arrow, using all target arguments in the case of an abstract. The union of the finitely many parameter pins suffices, including when a bound variable ranges over the entire target domain. The interpretation commutes with transport by composition, giving substitution, beta and eta row by row. Classical operations and quantifiers use their ordinary current interpretations, identity compares entire entities, and singleton extensions are available at the identity row. All individual names denote the unique individual and all relation names denote top. This validates H. An H-provable equivalence gives equal extensions at every row for every assignment of the bound arguments, so the abstractions are identical, as required for Logical Equivalence. Thus C holds. Box tests all arrows since equality to top tests all rows.

The same .3 proof needs only enough factorization to reproduce the falsifying test after the arrow settling it. For [dense cuts](dense-paired-cuts.html) one reproduces the arrow on the pin of that test. With [columns](tagged-prefix-cuts.html) the reproduction must work on a large set of columns, which uses the tie rule for equal ranks.

## Recovering a pin

GPT-6.3 Astra (OpenAI) via Codex and the API, prompted by Daniel Kodsi, 24 December 2026.

The following calculation works whenever the indicated tests and returns are available. Write $Dq=\Diamond_{\ne}q$. It means that for each local truth $r$ there is a continuation satisfying $q$ with $r$ still possible. Recall from [Varieties of necessity](../index.html#background/varieties) that a true $q$ witnesses two-hat necessity of $p$ when $\Box(Dq\to p)$. ND-necessity instead requires $\Box(\Diamond q\to p)$. Two hats imply 5-necessity, and 5-necessity satisfies Barcan at $t$.

At $W$, let $Y$ accept every proposition except at target $V$, where it accepts just those admitting a pin of ordinary pairs alone. Suppose this test is admitted and proper at $V$. Put $P=\forall z^t\,Yz$. For each $z$ at $W$ take a true guard $u_z$ requiring the survival of the pairs in its pin on a return to $W$. We use three observations.

1. Wherever $u_z$ is still possible, the transported $z$ has an ordinary pin.
2. For true $z$, wherever $u_z$ is still possible, $Dz$ holds. At such arrows with target $W$ the transported $z$ is also true.
3. At the inclusion $h:W\to V$ every $u_z$ is possible.

By 1, $Yz$ is two-hat necessary for each $z$, hence $P$ is 5-necessary by Barcan. But $P$ fails at $h$, where 2 and 3 defeat every proposed two-hat witness. Conversely a two-hat witness $z$ for any $p$ gives an ND witness $u_z$ by 2. In fact every truth $z$ at $W$ is 5-necessary. The guard $u_z$ witnesses two hats for $P\to z$ by the last clause of 2, since exits cannot return. Apply normality with the 5-necessity of $P$.

**Verification for fixed prefixes.** This includes [countable pins](return-series-comparisons.html) and the paired [filtered cuts](tagged-prefix-cuts.html). Complete the pin to a nonempty set of whole pairs $F$. In the filtered case include the pair at the bound of the descriptor, which then goes blank whenever $F$ survives. In every case one can cut strictly above the indices in any two pins. The target-only test $Y$ is invariant, and the test at $V$ of sending $*$ to $*$ at target $V$ has no ordinary pin. Compare the identity with an arbitrarily late plain cut having ordinary output.

Let $u_z$ require a core endomorphism fixing $F$. Any arrow $a$ permitting such a continuation is injective on $F$, so fixes it. This gives 1 and the truth clause at target $W$. Given any local truth $r$ at the target of $a$, choose $n$ above $F$, the ordinary pin of $r$ and both descriptor bounds, if used. Follow $a$ by the plain cut $f=T_{n,b_n}$ to $W$. Then $fa$ realizes the true $z$. If $a$ ends at $W$, $f$ itself preserves $r$. If $a$ ends at $V$ follow $f$ by $T_{n,*}$, restoring the pin of $r$ including $*$. This proves 2. Taking $a=h$ gives 3 directly by $fh$. Only compulsory arrows were needed for the returns, even with filtered comparisons. For moving pairs see [dense cuts](dense-paired-cuts.html).

## At V, two hats can exceed ND

For fixed prefixes, given a truth $p$ at $V$ require an endomorphism fixing its complete pairs as above and also $*$. If $*$ goes to an ordinary point, take the fresh true test of fixing that point's pair. Restoring $*$ must collapse the pair, making the test impossible. Thus ND-possibility of the guard requires both the ordinary pairs and $*$ to survive, giving $p$ itself. Every truth here is two-hat necessary.

The truth of being at $V$ is not ND-necessary. Given any proposed true guard, cut back to $W$ above its pin and bound, then return to $V$ with output $*$ at the same threshold. This loses the truth while the guard remains possible.
