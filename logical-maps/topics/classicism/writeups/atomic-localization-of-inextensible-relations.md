# From Finite Rigidity to Finite Inextensibility at propositional atoms

**Theorem.** Atomicity at $t$ and Finite Rigidity at all relational types imply Finite Inextensibility at all relational types.

The important feature of the argument is that an atom need not be true at the evaluation point. Nor need it remain an atom under a change of evaluation point. We use its atomicity to obtain necessary disjunctions of distinctions made at the original point.

### Two finiteness observations

We use finite induction in C, with arbitrary parameters. Recall that the zero cardinality holds of empty extensions, and the successor clause removes one current instance. Consequently a property of extensions which holds of the empty extension and is preserved by adjoining one instance holds of every finite extension. This follows by applying the inductive definition of the finite cardinalities to the property of a cardinality that all its instances have the stated property. In particular, this induction concerns internal finiteness; it does not require a finite external enumeration.

First, a relation admitting a current injection into a finite extension is finite. Indeed, induct on the finite extension, with the assertion universally quantified over the source relation and the injecting graph. For the empty target the source is empty. On adjoining a target member, its preimage is either empty or consists of one tuple. Removing that preimage gives the induction hypothesis, and in the latter case one tuple is then restored. The restrictions of the graph and source used here are given by lambda abstraction.

Second, if $B$ is finite, there is a relation $D$ of its type such that

$$
\Box\operatorname{Finite}(D)\quad\text{and}\quad
\forall x\,(Bx\to\Box Dx).
$$

Here and below a variable in an argument position may stand for a tuple. For the empty extension take the necessarily empty relation. In the adjunction step, replace a witness $D$ by $\lambda z\,(Dz\lor z=x)$, where $x$ is the instance being adjoined. This is necessarily finite, since adjoining a single instance to a finite relation preserves finiteness whether or not the instance is already present. The displayed existential assertion is itself an admitted induction predicate.

It follows that a finite weakly inextensible relation $B$ is necessarily finite. For weak inextensibility applied to this $D$ gives $B\le D$, and the inclusion gives an injection at every point. This observation does not identify relations merely because they currently have the same extension.

### Localizing a relation

Fix an inextensible $F$ of type $\tau=\bar\sigma t$. Suppose that $F$ is not finite. By reflexivity, the proposition $\neg\operatorname{Finite}(F)$ is non-bottom. Choose a propositional atom $a$ with

$$
a\le\neg\operatorname{Finite}(F).
$$

Write $0_\tau$ for the empty relation and introduce the terms

$$
T_x:=\lambda z\,(a\land Fz\land z=x),
\qquad
H:=\lambda R^\tau\,(R=0_\tau\lor\exists x\,(Fx\land R=T_x)).
$$

Thus $H$ is a property of whole relations. All its tests are internal, and its definition at a later point uses the transported parameters and the quantifiers at that point.

We show first that $H$ is inextensible. At any accessible point suppose that $X$ necessarily accepts every current member of $H$. In particular $\Box X0_\tau$, and

$$
\forall x\,(Fx\to\Box X(T_x)).
$$

Apply the inextensibility clause for $F$ there to the tester $\lambda x\,X(T_x)$. It gives $\Box\forall x\,(Fx\to X(T_x))$. Together with the empty-relation case this is $H\le X$. Since the argument applies throughout the accessible region, it gives the necessary clause as well.

### Persistence of the slices

Fix a current $x$ with $Fx$. For every current $y$, atomicity of $a$ gives

$$
\Box(a\to x=y)\quad\lor\quad\Box(a\to x\ne y).
\tag{1}
$$

Indeed, intersect $a$ with the proposition $x=y$. The intersection is either $a$ or bottom. Each alternative in (1) is persistent by transitivity. Hence the admitted tester

$$
P_x:=\lambda y\,\bigl(\Box(a\to x=y)\lor\Box(a\to x\ne y)\bigr)
$$

necessarily accepts every current $F$-instance. Inextensibility gives $F\le P_x$.

Now reason at an arbitrary accessible point. If $T_x=0_\tau$, then $H(T_x)$. Otherwise $\Diamond(a\land Fx)$: the slice would be the empty relation if necessarily it had no instances. There must be a current $y$ satisfying

$$
Fy\land\Diamond(a\land x=y).
\tag{2}
$$

For otherwise every current $F$-instance would necessarily satisfy the tester $\lambda y\,(a\to x\ne y)$. Inextensibility of $F$ at this point would give $\Box\forall y\,(Fy\to(a\to x\ne y))$, contradicting $\Diamond(a\land Fx)$.

For a witness to (2), the already established $F\le P_x$ rules out the second alternative of (1). Thus $\Box(a\to x=y)$ holds at this point. It entails $T_x=T_y$: the two defining relations necessarily agree on all arguments, including where $a$ is false. This is an identity of relations, not an inference from current coextension. Since $Fy$, we have $H(T_x)$ again.

We have proved $Fx\to\Box H(T_x)$ for every original $x$. The empty relation necessarily belongs to $H$, so

$$
\forall R\,(HR\to\Box HR).
$$

In fact this persistence clause holds necessarily. Apply the established inextensibility of $H$ to $\lambda R\,\Box HR$: transitivity makes this tester necessarily true of every current member. The result is $\Box\forall R\,(HR\to\Box HR)$.

Thus $H$ has both persistence and inextensibility, so it is rigid. No necessary distinctness of different slices has been assumed. Slices may coalesce, notably when $a$ becomes impossible.

### Recovering finiteness at the atom

Finite Rigidity, at the property type $\tau t$, now makes $H$ finite. By the second finiteness observation and its inextensibility, $\Box\operatorname{Finite}(H)$.

Necessarily, wherever $a$ holds, the assignment $x\mapsto T_x$ injects the current extension of $F$ into the current extension of $H$. Its graph is given by $\lambda xR\,(Fx\land R=T_x)$. Membership in $H$ follows from its definition. For injectivity, if $Fx$, $Fy$ and $T_x=T_y$, then $T_xx$ holds since $a$ holds, so $T_yx$ holds and $x=y$. The first finiteness observation therefore gives

$$
a\le\operatorname{Finite}(F).
$$

This contradicts the choice of the non-bottom atom $a$. Hence $F$ is finite. The proof is uniform in the argument types. For the empty argument tuple the extension has at most one instance and is already finite.
