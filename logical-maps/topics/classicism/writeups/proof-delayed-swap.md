# Choice after a two-way split

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

**Result.** Necessary Well-Ordering, necessary BF, necessary Countable Boolean Completeness, necessary Strong Atomicity and No Pure Contingency together allow Intensional Choice to fail. The difficulty is already present in a choice between two propositions.

Use one object, one individual, and the free monoid on $d_0,d_1$ and $t_i$ for uncountably many indices $i$. Write paths in chronological order. As usual $x_w$ is the whole residual table after $w$ and $x(w)$ its extension there.

Let $\tau$ exchange the first two branches $d_0,d_1$, leaving all deeper labels unchanged. It acts on a relation at the empty word by applying $\tau$ recursively to the tuples in its extension there. It interchanges the two entire residual tables at $d_0,d_1$ and leaves every $t_i$ residual untouched. It fixes the individual.

At each relational type use all tables on the already constructed argument domains subject to the following requirement. For each finite prefix $p$,
\[
                 \tau(x_{p t_i})=x_{p t_i}\qquad
                 \text{for all but countably many }i .
\]
The exceptional set may depend on $p$. Residuals are admitted. The displayed involution preserves admission, since at the root it leaves the inspected residuals unchanged, while below the root it merely permutes prefixes.

**Comprehension and transport.** Abstraction uses the current extension of the body on the transported parameters and all local tuples at each word. The interpretation commutes with $\tau$ when assignments are transformed, by induction. At the identity use the permutation of the argument domains, and for the modal clause interchange the two first branches. On each nonempty path the transformed parameters at the corresponding path are literally unchanged. This also proves the assertion for the whole tables of lambda abstracts. Hence at $p t_i$ where the parameters are fixed, so is the term value. Finite unions of exceptional sets are countable. The argument includes sections, and the row prescription commutes with transport. Every current extension alone is admitted, so singletons distinguish objects. Agreement throughout on all local tuples is literal equality. This supplies C. Top relations and the unique individual interpret the constants. The single object gives No Pure Contingency.

* Every current extension is available, giving Well-Ordering. An extension alone gives Inextensible Comprehension. Any object can be installed after any one letter, with a single possible exception at the root and empty defaults. Hence all transports are onto, giving BF.
* A table occupied only by one tuple on one word is admitted. At each prefix at most one inspected child can be exceptional. Every residual of such a table is again of this form or empty. Thus Strong Atomicity holds. The usual finite cardinalities form an admitted inductive field and there are infinitely many propositions.
* Countable unions are admitted since $\tau$ commutes with unions and at each prefix only countably many indices need exemption. Internally countable families are externally countable by the ordinary finite cardinalities at each type. Hence Countable Boolean Completeness holds. These conclusions hold necessarily.
* Mathematical Possibilism follows by the finite benchmark argument at the end of [Repeated copies](proof-finite-exceptions.html), here with unrestricted current graphs.

**Failure of choice.** Write $u_j$ for the proposition true at the single word $d_j$. Ask for a proposition in $\{u_0,u_1\}$ on the one-letter words $t_i$ and for bottom everywhere else. The request is admitted, since the two-element extension is fixed setwise by $\tau$ and the further rows after each $t_i$ are constant and invariant. Any necessarily unique selection would have a noninvariant singleton extension after *every* $t_i$. This violates the requirement at the empty prefix.

Weak Rigid Comprehension fails too. Take the current field of propositions true just at $t_i d_0$, one for each $i$. At $t_i$ a weakly rigid copy would have to contain exactly bottom and $u_0$. Persistence supplies the two and weak inextensibility excludes every other entry, by testing against a table omitting it at just that word. Such a test is the complement of an admitted singleton. Again the extension fails invariance at every $t_i$.
