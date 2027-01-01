# Ultrafilter entrances to a finite second site

OpenAI Codex (GPT-6), prompted by Daniel Kodsi. 31 December 2026.

One individual, two sites and a free ultrafilter on the natural numbers suffice for Barcan and Strong Atomicity together with failure of necessary Self-Atomicity at $t$. Every type at the second site has a finite domain. The extra observation there is determined at the root by a limit, but becomes an independent coordinate after entry.

## The rows

Use sites $R,S$, with $R$ the root. Both individual domains are singletons. For a relational type on a tuple of lower types, write $B$ and $A$ for their tuple domains at $R$ and $S$ respectively. For propositions the tuple is empty, so a subset of its domain is a bit. By induction on type put
$$
 D_S=\mathcal P(A)\times\mathcal P(A),\qquad
 D_R=\mathcal P(B)\times\mathcal P(A)^\omega.
$$
At either site the first coordinate is the current extension. Interpret individual constants by the unique individual and relational constants by top.

Fix a free ultrafilter $\mathcal U$ on $\omega$. For a sequence $X=(X_i)$ in any finite set let $L X$ be the unique value taken on a set in $\mathcal U$. There are identities, a move $h:S\to S$, entrances $f_i:R\to S$ and their composites. On relations take
$$
 h(U,V)=(V,V),\qquad f_i(E,X)=(X_i,L X).
$$
All moves on individuals are forced. Write composition right to left. Then $h^2=h$, and for every finite tuple $p$ of root parameters,
$$
 h f_i p=L\big((f_l p)_{l\in\omega}\big).
$$
Indeed the second coordinate of each $f_l$ is constant in $l$, and its first coordinate equals that constant on a large set. Intersect the finitely many large sets. In particular $h f_i$ is independent of $i$.

## Terms and necessity

For the body of an abstraction let $b_R(p,x)$ and $b_S(q,a)$ be its current truth calculations, with parameters first. Use ordinary truth operations and quantification over the whole local domains. At $S$ take the two extensions on parameters $q,hq$. At $R$ take the current extension on $p$ and set
$$
 X_i=\{a\in A:b_S(f_i p,a)\}.
$$
The $S$ abstraction commutes with $h$ by idempotence. At $R$ the identity above gives
$$
 L X=\{a\in A:b_S(h f_i p,a)\}.
$$
On a single large set of $l$, the parameter tuple $f_l p$ equals $h f_i p$, so the **whole** extension agrees, including answers on every bound argument at $S$. This proves commutation with the entrances.

Application takes sections at the current argument in the current row, at its $h$-image in the second row at $S$, and at its $f_i$-image in row $i$ at $R$. For a root table and supplied argument $p$, the rows $X_l$ and arguments $f_l p$ simultaneously equal $L X$ and $h f_i p$ on a large set. Thus their sections have exactly the required limit. This proves commutation for application too. Scalar operations and quantifiers use the same calculation with empty output tuple.

It follows by term induction that substitution and beta conversion hold in all rows. Abstracting the sections recovers each row, giving eta. Current singleton tests distinguish different entities, and every freely specified row is the current extension at some move. Hence equality of extensions throughout is identity. The ordinary current clauses give H, and equivalent bodies valid on all assignments agree in every row of their abstracts, giving Logical Equivalence for C.

Entailment at each relational type is coordinatewise inclusion. Indeed each coordinate is tested at its own observation, and inclusion of all $X_i$ in the corresponding $Y_i$ implies $L X\subseteq L Y$ by intersecting the large sets. In particular a scalar at $R$ is necessary exactly when true currently and on every indexed row. In that event the common composite bit is automatically true. At $S$ necessity requires both bits.

## Positive principles

**BF at $R$.** For fixed $i$ every $f_i$ is onto. To obtain $(U,V)$ at $S$, take $X_i=U$ and $X_l=V$ for all $l\ne i$. Suppose every current argument necessarily passes a root test. The current row is full, and for each $i$ surjectivity makes row $i$ full. The limit of those rows is also full, so the universal statement holds necessarily. In particular this checks the entire argument domain at the composite $h f_i$, although that composite only reaches pairs with equal coordinates. Surjectivity of the composite would fail already for propositions.

**Choice and completeness.** Full current powersets give transversals and relational selectors at both sites by ordinary Choice. At each type choose a well-order at $R$ and repeat one well-order of the corresponding $S$ domain on all indexed rows. Its limit is the same well-order, proving Modal Well-Ordering. The product orders give arbitrary joins by coordinatewise union of the freely specified rows, proving Boolean Completeness at both sites. At $R$ the limit row of the resulting join is determined after taking these unions.

**Weak Rigid Comprehension.** For a current tuple field $E$ at $R$, take the table with current row $E$ and indexed rows $f_i[E]$. Every old member persists since it is accepted at every indexed row and hence also at the composite. Every test necessarily accepting the old members contains $E$ now and contains $f_i[E]$ on each indexed row. By the order calculation it bounds the table. At $S$ the same argument uses $(E,h[E])$. This proves both clauses of weak rigidity at each site.

## Atomicity

Every nonzero root relation contains a singleton at a single freely specified observation, with all other rows empty. This is an atom by the product order. A current-only singleton becomes bottom on every exit. For a singleton at row $i$ the limit is empty by freeness. It becomes a current-only singleton at $f_i$, an atom at $S$, and bottom at every other entrance and every composite. Thus at every observation it is an atom or bottom, exactly the required strong-atom test. This gives Strong Atomicity and hence Self-Atomicity at $R$. The two independent coordinates at $S$ also have singleton atoms below every nonempty table, giving necessary Atomicity from the root.

At $S$ the scalar $(0,1)$ is an atom. Its sole nonzero part is itself. Under $h$ it becomes $(1,1)$, which is true and has the proper nonzero part $(1,0)$. Thus $(0,1)$ has no self-atom below it. This refutes necessary Self-Atomicity both at type $t$ and across the relational types.
