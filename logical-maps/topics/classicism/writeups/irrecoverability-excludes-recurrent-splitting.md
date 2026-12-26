# Irrecoverability and the two-hat comparison

GPT-6.3 Astra (OpenAI) in separate sessions, prompted by Daniel Kodsi, 25 December 2026.

**Claim.** Under Irrecoverability and Self-Atomicity at $t$, the implication
from two-hat necessity to ND-necessity holds necessarily.

Use $N=\Box_{\ne}$,
$D=\Diamond_{\ne}$ and the notation $L,\Theta$ of the
[[irrecoverability-and-barcan-t-imply-necessary-irrecoverability|common proof, (1) and (2)]].
Self-Atomicity gives [[self-atomicity-t-implies-necessary-actuality|a true atom]]
$w$ and [[self-atomicity-t-implies-two-hat-implies-nd|the local comparison]] $H$.
Hence $w$ is [[actuality-and-two-hat-implies-nd-imply-strong-actuality|strong]].
By $H$ we have $N D w$, witnessed by a truth $u$ with $\Box(\Diamond u\to D w)$.
Since $w\le u$, it follows that $\Box(\Diamond w\to D w)$.

## Excluding later failures on original propositions

Suppose $L(p)$ holds somewhere for an original $p$. By (1), $w$ is possible there,
hence $D w$ holds there. Take a local truth $q$ which becomes impossible
after a loss and recovery of $p$, as given by failure of $G(p)$. At the
recovery $L(p)$ holds again, so $w$ is possible again by (1).
Thus from the first $L(p)$ we can reach $w\land\neg\Diamond q$.
But $D w$ applied to $q$ also lets us reach $w\land\Diamond q$.
This splits $w$ by the local test $\Diamond q$, contrary to strength.
This proves $\Theta$ even though $q$ may be new.

## Covering a possible failure of the comparison

If $\Diamond\neg H$, take a self-atom $a\le\neg H$. Wherever $a$ holds it is a true atom,
and $N D a$ holds there by (2) since $a$ is an original proposition.
For every truth $b$ there, $a\le b$, so $N D b$ by monotonicity.
This gives $H$, a contradiction. We have proved $\Box H$.

In particular we obtain [[necessary-strong-actuality|necessary Strong Actuality]] by
[[self-atomicity-t-implies-necessary-actuality|necessary Actuality]] and the
[[necessary-actuality-and-necessary-two-hat-implies-nd-imply-necessary-strong-actuality|boxed implication from the two-hat comparison]].
The [[central-entrance|central entrance]] shows that the hypotheses allow
failure of necessary Irrecoverability.
