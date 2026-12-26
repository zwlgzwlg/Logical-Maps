# Two applications of witnessing to Irrecoverability

Use $N=\Box_{\ne}$, $D=\Diamond_{\ne}$, and $G,J,L,\Theta$ from the
[[irrecoverability-and-barcan-t-imply-necessary-irrecoverability|common proof of (1) and (2)]].
Fix one relational name $R$ and let $c=C(R)$, where $C(X)$ is existential
closure, or $X$ itself at type $t$. By [[existence-r|Existence]], the closure of a constant-valued
relation is necessarily equivalent to its value. Each schema instance below
uses at most one variable and a pure matrix.

**Witnessed Possibility and Irrecoverability imply $\Theta$.** Suppose
$\Diamond L(p)$ for an original proposition $p$. Apply Witnessed Possibility
to $\Diamond L(C(X))$, using the relation with value $p$ as actual witness.
This gives $\Diamond\Diamond L(c)$, hence $\Diamond L(c)$ by 4.
A separate application to $\Box C(X)$ using the constantly true relation
gives $\Diamond\Box c$ and hence $\Diamond J(c)$. This last truth is
impossible at any $L(c)$ by 4, contrary to (1). This proves $\Theta$.
By (2) and T we obtain $\forall a\,(a\to N D a)$, equivalently the
two-hat comparison.

**McKinsey.** Suppose Logical Necessity and Irrecoverability hold but
McKinsey fails. Choose $p$ with $\Box\Diamond p\land\Box\Diamond\neg p$,
using its negation instead if necessary so that $p$ is true.
Apply Irrecoverability here to reach $p\land G(p)$. Both density
conditions persist.

There every truth $q$ is necessarily possible. From any continuation we
can reach a $\neg p$ point and then a $p$ point. By $G(p)$, $q$ is possible
there, hence possible at the original continuation. Thus the pure sentence
$S=\forall q(q\to\Box\Diamond q)$ is possible. Logical Necessity applied to
$\neg S$ yields $S$ actually, using the empty tuple or a dummy variable.

Contraposition of Logical Necessity also gives Witnessed Possibility. Using the constantly true and constantly false relations as witnesses gives both $\Diamond\Box c$ and $\Diamond\Box\neg c$. Applying $S$ to whichever of $c,\neg c$ is true contradicts one of these possibilities. This proves McKinsey.
