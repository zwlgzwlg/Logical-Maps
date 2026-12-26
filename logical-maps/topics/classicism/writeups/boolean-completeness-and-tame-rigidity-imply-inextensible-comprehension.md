# Boolean Completeness and Tame Rigidity imply Inextensible Comprehension

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.
Local Tame Rigidity argument by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi,
25 December 2026.

Fix a relation $E$ of type $\tau=\bar\sigma t$, allowing the empty tuple.
We first generate a rigid relation from the current instances of $E$.
We then restrict it to $E$ wherever that restriction still generates it.

## A rigid bound

By Boolean Completeness take the meet $A$ of the property of tests $T^\tau$
satisfying
$$
 \forall\bar x\, (E[\bar x]\to\Box T[\bar x]).
$$
For any current instance $\bar a$ of $E$, the tuple haecceity
$\lambda\bar x.\,\bar x=\bar a$ lies below every such $T$, hence below $A$.
Thus $\Box A[\bar a]$. In particular $A$ currently contains $E$.

By 4, $\lambda\bar x.\,\Box A[\bar x]$ is itself one of the tests,
so $A$ is persistent. Any test necessarily accepting every current
instance of $A$ also necessarily accepts every current instance of $E$,
so lies above $A$. This is weak inextensibility of $A$. Thus $A$ is
weakly rigid, and Tame Rigidity makes it rigid.

## Restricting the bound

Let $D$ express that the instances common to $A$ and $E$ still suffice
to test $A$. Put
$$
 \begin{aligned}
 D&:=\forall T\,\bigl((\forall\bar x\,((A[\bar x]\land E[\bar x])
          \to\Box T[\bar x]))\to A\le T\bigr),\\
 Y[\bar x]&:=A[\bar x]\land(D\to E[\bar x]).
 \end{aligned}
$$
Here $D$ holds by the meet construction, so $Y$ and $E$ are coextensive.
Also $Y\le A$.

At any accessible point let $T$ necessarily accept every current instance
of $Y$. If $D$ holds there, $Y$ currently agrees with $A\land E$, so $D$
gives $A\le T$. If $D$ fails there, $Y$ currently agrees with $A$, so
weak inextensibility of $A$ there gives $A\le T$. Either way $Y\le T$.
This proves inextensibility of $Y$.

Only the two local premises at $\tau$ were used. Necessitate the discharged
implication and apply K to obtain the [[necessary-boolean-completeness-and-necessary-tame-rigidity-imply-necessary-inextensible-comprehension|boxed theorem]].

For the distinction from Rigid Power, see the
[model with Boolean terminals alone](maximalist-entrances-and-returns.html).
