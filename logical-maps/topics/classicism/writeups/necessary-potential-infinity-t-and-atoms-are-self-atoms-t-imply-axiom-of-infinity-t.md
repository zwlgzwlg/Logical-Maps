# A finite cover by self-atoms

Necessary Potential Infinity at $t$ rules out a finite family $F^{tt}$
of self-atoms whose only upper bound is top. This gives the Axiom of
Infinity at $t$ if every atom is a self-atom. Indeed, if the proposition
sort were finite, its atoms would form such a family. Any upper bound
short of top would have an atom below its complement by
[[finite-subrelations-and-minimal-instances|finite minimization]].

## Reaching a point where B holds necessarily

Suppose we have such a cover. Put $B=\forall q^t\,(q\to\Box\Diamond q)$
and consider the propositions $x$ satisfying
$$
J(x)=\Box\Diamond\Box(x\to B).
$$
Every self-atom satisfies $J$. At any point either we can go to a point
with $\Box\neg x$, or we already have $\Box\Diamond x$. In the latter
case wherever $x$ holds it entails each truth there and remains necessarily
possible. Hence B holds there.

Bottom satisfies $J$, and $J$ is closed under binary joins. From any
point go first to one with $\Box(x\to B)$ and then to one with
$\Box(y\to B)$. The first implication still holds necessarily by 4,
so the join works. Finite induction now gives an upper bound for $F$
satisfying $J$. That bound must be top. In particular $\Diamond\Box B$.

## Carrying the cover to that point

Take a [[internally-finite-rigid-power|rigid representative]] $A$ of
$F$ here. It remains finite. By the
[finite cover argument](finitude-r-and-self-atomicity-t-imply-necessary-irrecoverability.html)
its members still cover top at every accessible point. Indeed, persistence
makes every original member entail $\exists x\,(Ax\land x)$, so that
existential is necessary. At any point a local upper bound $b$ for
the members of $A$ therefore satisfies $\Box b$, by weak inextensibility
of $A$ applied to $\lambda x.(x\to b)$.

Each original member satisfies $\Box(x\to\operatorname{Atom}(x))$.
This condition persists, so weak inextensibility of $A$ puts it on all
members necessarily. At a point with $\Box B$ discard impossible members
of $A$, which lie below every upper bound. The remaining family is
finite, still covers top and consists of self-atoms.
Here $\Box B$ gives
[[necessary-modal-b-implies-necessary-distinctness-necessary-r|necessary Distinctness Necessity]]
and hence [[necessary-distinctness-necessary-r-implies-necessary-modal-five|necessary 5]].
Thus these self-atoms are [[necessary-modal-five-implies-necessary-self-atoms-are-strong-atoms-r|strong]].

Apply the [bound for a finite join of strong atoms](potential-infinity-t-and-atoms-are-strong-atoms-t-imply-axiom-of-infinity-t.html).
It supplies an upper bound $j$ for this family and a number $k$ at
this point such that necessarily no property of propositions below $j$
has count $Sk$. Since $j=\top$, this contradicts Potential Infinity
at this very point. The argument never requires the whole proposition
sort to remain finite.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026.
