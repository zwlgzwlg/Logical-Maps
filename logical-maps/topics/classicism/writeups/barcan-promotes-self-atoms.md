# Promoting the self-atom implication with propositional Barcan

Assume the Barcan Formula for propositions. Write $A(x)$ and $S(x)$ for atomhood and self-atomhood at $t$. Only the propositional instance of the second premise is needed, namely $\forall x\,(S(x)\to A(x))$.

First, every actual propositional atom $a$ is [[barcan-t-implies-atoms-are-strong-atoms-t|strong]]. For each actual $y$ the disjunction $a\le y\lor a\le\neg y$ persists by 4. Propositional Barcan brings the universal quantifier inside the box. Thus $a$ is necessarily an atom whenever nonzero.

Fix any proposition $x$ and put $d=x\land A(x)$. Necessarily, wherever $d$ is true it is a nonzero part of an atom $x$, hence itself an atom. So $d$ is either bottom or a self-atom here. In the latter case it is an atom by hypothesis and therefore strong. In either case
$$
 \Box(\Diamond d\to A(d)).
$$

At any point where $S(x)$ holds, its defining boxed conditional gives necessary equivalence of $x$ and $d$, hence $x=d$. Since a self-atom is nonzero, this proves $\Box(S(x)\to A(x))$ for each actual $x$. Propositional Barcan now gives $\Box\forall x\,(S(x)\to A(x))$.

Apply the [[necessary-self-atoms-are-atoms-t-implies-necessary-self-atoms-are-atoms-r|boxed type reduction]]. Its key observation is that the [[atom-instance-proposition|instance proposition]] of a self-atom is a self-atom. When that proposition is an atom, every nonzero part of the relation has the same instance proposition. Thus both are instantiated together, where self-atomhood forces equality. This last step also underlies the [scalar guard argument](scalar-atomicity-and-self-atomicity-imply-atomicity.html).
