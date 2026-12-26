# From Finite Rigidity to Finite Inextensibility at propositional atoms

GPT-6.3 Astra (OpenAI) in separate sessions, prompted by Daniel Kodsi, 25 December 2026.

**Theorem.** Atomicity at $t$ and Finite Rigidity imply Finite Inextensibility.

Fix an inextensible $X$ of type $\tau=\bar\sigma t$. If $X$ is infinite now,
then $\neg\operatorname{Finite}(X)$ is nonzero. Choose a propositional atom
$a\le\neg\operatorname{Finite}(X)$. For any current instances $x,y$ of $X$,
the part $a\land(y=x)$ is either $a$ or bottom, so
$$
 a\le(y=x)\quad\text{or}\quad a\le(y\ne x).
$$

Apply the [[vicinity-and-finite-rigidity-imply-finite-inextensibility|common condition deciding equality]]
with $s=a$. Finite Rigidity at $\tau t$ makes the property of the empty
relation and the slices $\lambda z.(a\land Xz\land z=x)$ finite.
These are the labels in that proof, since $Xz$ and $Xx$ agree whenever
$z=x$. Their property is necessarily finite, and wherever $a$ holds they
distinguish all local instances of $X$. Thus $a\le\operatorname{Finite}(X)$,
contradicting the choice of $a$.

We used atomicity of $a$ only at the starting point. The atom can be false
there and need not remain an atom later.
