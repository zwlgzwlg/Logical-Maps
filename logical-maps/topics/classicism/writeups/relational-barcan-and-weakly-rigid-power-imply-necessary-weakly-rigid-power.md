# Carrying powers through tuple codes

Two implications share the same proof after a single relational argument.
In the table $W(F)$ denotes the condition in the first column. In each row
assume the BF premise in the second column and the corresponding power law
at the point of evaluation.

| $W(F)$ | BF premise | Conclusion |
|---|---|---|
| Weak rigidity | [[barcan-relational|BF at relational types]] | [[necessary-weakly-rigid-power-r|Necessary Weakly Rigid Power]] |
| Rigidity | [[necessary-barcan-relational|Necessary BF at relational types]] | [[necessary-relational-barcan-and-rigid-power-imply-necessary-rigid-power|Necessary Rigid Power]] |

Write $P_F=\lambda X.\, W(X)\land X\le F$. The power law is
$W(F)\to W(P_F)$ at every argument list.

## One relational argument

Fix a relational type $\tau$. In both rows $W$ holds of the universal
property of $\tau$. Persistence is immediate, and weak inextensibility
is BF at $\tau$. In the rigid case we have BF at every later point too.
Thus the power law gives $W(B)$ for $B=\lambda Z^{\tau t}.\, W(Z)$.

For each current $Z$ satisfying $W(Z)$, the power law gives $W(P_Z)$.
In the rigid case this entails $\Box W(P_Z)$ by [[rigid-necessary|4]].
In the weak case apply the power law once more to get $W(P_{P_Z})$.
Now $P_Z$ is a current member of $P_{P_Z}$, so weak persistence of
the latter again gives $\Box W(P_Z)$. In either case weak inextensibility
of $B$ applied to $\lambda Z.\,W(P_Z)$ gives
$$
 \Box\forall Z^{\tau t}\,[W(Z)\to W(P_Z)].                 \tag{1}
$$

## Arbitrary arguments

For any fixed list $\bar\sigma$, put
$$
 c(\bar x)=\lambda H^{\bar\sigma t}.\,H[\bar x],
 \qquad
 F^*=\lambda z.\,\exists\bar x\,(F[\bar x]\land z=c(\bar x)).
$$
The code $c$ has relational type $\tau=(\bar\sigma t)t$ and is
necessarily injective at every point by application to equality tests.
For the empty tuple use $c()=\lambda p^t.p$.

For any such necessarily injective term map $f$, direct image $f_*$
preserves and reflects weak rigidity. Indeed a current tuple and its
code have equivalent membership, necessarily, by injectivity. Each
current image member has a current preimage. Thus weak persistence
transfers in both directions. For weak inextensibility in the forward
direction, pull a tester back by composition with $f$ and then use
the image definition to transfer the resulting inclusion. In reverse,
if $T$ necessarily accepts each current member of $F$, then $f_*T$
necessarily accepts each current member of $f_*F$. The inclusion
$f_*F\le f_*T$ entails $F\le T$ by injectivity. These are C arguments
using only the displayed lambda definition. They apply throughout.

Since these arguments apply at each point, they also preserve and
reflect rigidity, which is necessary weak rigidity. Thus in either row
$W(F)\leftrightarrow W(F^*)$ throughout. Moreover
$F\mapsto F^*$ itself has a necessary left inverse
$Z\mapsto\lambda\bar x.\,Z(c(\bar x))$. We claim that
$$
 P_{F^*}=\lambda Z.\,\exists X\,(P_F X\land Z=X^*).         \tag{2}
$$
At every point, direct image preserves and reflects entailment and
$W$. Conversely, if $Z\le F^*$, every member of $Z$ at
every further point is a tuple code. Consequently the inverse just
displayed gives $X$ with $X^*=Z$ by necessary coextension. This proves
(2) by necessary coextension as well. Applying the direct image
argument to $X\mapsto X^*$ now gives $W(P_F)\leftrightarrow W(P_{F^*})$
throughout. Apply (1) at each point to the coded bound $F^*$ and
transfer both sides back. This yields the two conclusions.

In the weak case, [[necessary-weakly-rigid-power-implies-necessary-tame-rigidity|necessary Tame Rigidity]]
follows. [[split-entrances-and-an-intermediate-marker-construction-forward|An entrance with an omitted individual]]
shows why BF at $t$ alone, even when boxed, does not suffice for that consequence.

The tuple argument for necessary Tame Rigidity is by GPT-6.3 Astra
(OpenAI), prompted by Daniel Kodsi. The weak power argument is by OpenAI
Codex, prompted by Daniel Kodsi. The rigid power extension is by OpenAI
Codex (New R-to-T), prompted by Daniel Kodsi. All three arguments are
from 25 December 2026.
