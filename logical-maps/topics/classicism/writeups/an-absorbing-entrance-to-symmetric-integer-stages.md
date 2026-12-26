# An absorbing entrance to symmetric integer stages

There is a site satisfying both sentence B schemas, Vanishing Actuality and Everything Entails Its ND-Necessity, at which the necessary implication from 5-necessity to two-hat necessity fails. The construction also preserves necessary Boolean Completeness and necessary Weakly Inextensible Comprehension at every relational type.

The starting point is **Symmetric integer stages of paired individuals**. We omit its words, add a distinguished individual, and introduce a new site and a new class of arrows. The important distinction is between symmetry under translation on the new arrows and unrestricted dependence on the target stage on the old arrows.

## Sites and arrows

Use the [entrance rule](translation-entrance.html#the-entrance-rule) with returns. There is one symmetric component without words. At integer $n$ the paired points themselves are individuals, with the additional fixed individual $\ast$. There are $\aleph_1$ ordinary doublets in each coordinate $i$ and one singleton block exactly when $i\le n$. Ordinary arrows fix $\ast$, preserve coordinates and send blocks into blocks. Use countable pins and target equivariance. The source $s$ has just $\ast$ and its ordinary identity.

Add $\zeta_{ab}$ between every ordered pair of sites, sending everyone to $\ast$. The translated extension at the integer targets and the separate extension at $s$ are independent of the ordinary rows. Use $\ast$ and empty relations for the signature. The shared construction proves C and shows that every proposition has a constant bit on the new arrows to the integers.

## The entrance

At $s$ the proposition $A$ true just on $1_s$ is admitted. It entails every current truth. Moreover, no continuation of a new arrow can be $1_s$, so $\Box(\Diamond A\to A)$ holds. This proves Vanishing Actuality and gives ND-necessity of every current truth, using $A$ itself as witness.

In fact fix any proposition $p$ at $s$. Its truth value on $\zeta_{sn}$ is independent of the integer $n$, by translation. Suppose it is true there. At $n$ let $q$ select all ordinary arrows out of $n$ and no new arrows. This is an admitted true proposition. If $\Diamond q$ holds after an arrow $h$, then $h$ must be ordinary, hence its target is an integer. The composite $h\zeta_{sn}$ therefore satisfies $p$. Thus $q$ witnesses ND-necessity of the transported $p$. At either arrow from $s$ to $s$, every transported truth is ND-necessary by the earlier argument at $s$. This proves
$$\forall p\,(p\le\Box_{\ne}p).$$

Every site can return to $s$ by a new arrow. Closed sentences of the specified signature have their original truth values on returning there, because the interpretations of the constants are preserved. Consequently both sentence B schemas hold at $s$.

Since $\Diamond_{\ne}q\to\Diamond q$, ND-necessity implies two-hat necessity. We use the C theorem that two-hat necessity implies 5-necessity, as in **Symmetric integer stages of paired individuals**. Hence at $s$ every truth is 5-necessary and the local implication from 5-necessity to two-hat necessity holds by factivity.

## The failure at an integer site

Apply the [singleton test](translation-entrance.html#the-singleton-test) at zero. The extra fixed individual is preserved by every ordinary witness, and the full added rows of $Y$ satisfy the entrance rule. The arrow $\zeta_{s0}$ therefore refutes the necessary implication at $s$. The quantifier at zero ranges over its whole domain.

## Completeness, comprehension and local choice

Apply [amalgamation on pins](symmetric-integer-paired-stages.html) to the ordinary
arrows at integer sites. Close countable pins under partners and add all source
singletons and $\ast$. The same separation of doublets works without words and fixes
$\ast$. At $s$ the only ordinary row is unrestricted. At any source take pointwise
unions and intersections on the added rows. Both target symmetries and
translations on the added arrows act by bijections of the **whole tuple domains**,
so invariance and translation survive these operations at every relational type. This
extends the propositional calculation to necessary Boolean Completeness in full.

For Weakly Inextensible Comprehension at an integer site, take any current extension $E$ of a relation $X$ and enlarge its pin $N$ as above. Give $Y$ empty extensions on new arrows. On an ordinary $f$ put into $Y_f$ all $t a$ with $a\in E$, where $t$ agrees with $f$ on $N$ and embeds some countable block-closed pin $C\supseteq N$ of $a$. Embedding means injectivity with distinct blocks sent into distinct blocks. This rule is pinned and equivariant. At the identity each such restriction on $C$ extends to an automorphism fixing $N$, so the current extension is exactly $E$.

Suppose $Z$ necessarily accepts every current member of $E$. For a contribution $t a$ at $f$, choose a source automorphism $\pi$ fixing $N$ and moving the additional doublets of $C$ off a block-closed pin of $Z$ and off $N$. Take $r$ agreeing with $f$ on that pin and on $N$, and with $t\pi^{-1}$ on $\pi[C\setminus N]$. These prescriptions extend blockwise. Now $\pi a\in E$, so $ta=r(\pi a)\in Z_r=Z_f$. This proves weak inextensibility, including for propositions. At $s$ use the desired current extension at $1_s$ and empty extensions elsewhere. Thus comprehension holds necessarily.

Finally every external subset of a current tuple domain at $s$ is represented by that same identity-only construction. For any current serial binary relation, ordinary set-theoretic choice selects a functional subrelation and the construction admits it. This proves Relational Choice at $s$, without asserting its necessity.
