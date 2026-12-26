# Vicinity and 5-necessity of truths imply Actuality

If every truth is 5-necessary, the assertion that a given proposition witnesses Vicinity provides a single guard entailing every truth.

For a proposition v define
$$
G_v:=v\land\forall z^t\bigl(z\to\Box(v\to\Diamond z)\bigr).
$$
Thus Vicinity is exactly $\exists v\,G_v$. Define by typed abstraction
$$
X_v:=\lambda p^t.\;G_v\to\Box(G_v\to p).
$$

**Lemma.** C proves $\forall v^t\,\operatorname{S5}(X_v)$.

The key observation is the following unconditional theorem of C:
$$
G_v\land p\to\Box\bigl(G_v\to\Diamond(G_v\land p)\bigr). \qquad (1)
$$
Indeed, instantiate the universal quantifier in $G_v$ with the proposition $G_v\land p$. Under the antecedent of (1) this gives
$$
\Box\bigl(v\to\Diamond(G_v\land p)\bigr).
$$
Since $G_v\to v$ is a theorem, necessitation and K give (1).

Now verify the three operator conditions from the background section on varieties of necessity.

* **N.** $\Box p\to X_vp$ follows from $\Box p\to\Box(G_v\to p)$.
* **K.** $X_v(p\to q)\to(X_vp\to X_vq)$ follows by assuming the common guard $G_v$ and applying ordinary modal distribution and propositional reasoning inside the box.
* **B.** By conversion and classical modal duality,
$$
\neg X_v\neg p\leftrightarrow G_v\land\Diamond(G_v\land p).
$$
Consequently (1) gives
$$
G_v\land p\to\Box(G_v\to\neg X_v\neg p),
$$
which is precisely $p\to X_v\neg X_v\neg p$.

All three verifications are theorems with arbitrary parameter v, not deductions requiring the hypothesis $G_v$. Universally generalizing over the operator arguments and necessitating therefore gives the three boxed clauses defining $\operatorname{S5}(X_v)$. This proves the lemma.

**Application.** Assume Vicinity and that all truths are 5-necessary at the point of evaluation. Choose v by Vicinity, so $G_v$ is true. For every true proposition q, the hypothesis on truths gives $\Box_5q$. By the definition of 5-necessity and the lemma, $X_vq$. Unfolding and using the current truth of $G_v$ gives
$$
\Box(G_v\to q),
$$
i.e. $G_v\le q$. Hence
$$
G_v\land\forall q^t(q\to G_v\le q),
$$
so $G_v$ itself witnesses Actuality.

**The guard.** The guard restricts the operator to points at which v is a Vicinity witness. The return condition (1) follows by instantiating Vicinity with the entire guarded proposition, an admitted scalar term. No Barcan principle, transport of current coextensions, or quantification over external families is involved. The operator's vacuity outside the guard is harmless: the definition of an S5 operator requires necessarily N, K and B, all three of which were proved unconditionally.

## The necessary version

Necessitate the closed implication just proved. By modal distribution, if necessarily every truth is 5-necessary and necessarily Vicinity holds, then necessarily Actuality holds. Neither local hypothesis is separately necessitated in this argument.
