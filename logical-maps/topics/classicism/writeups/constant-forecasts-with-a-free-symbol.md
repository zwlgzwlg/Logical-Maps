# Constant forecasts with a free symbol

Finite Inextensibility and Possibility+ for the signature hold at the root.
Finite Weak Rigidity, Tame Rigidity and Weakly Rigid Power all fail there, and
one scalar atom fails to be a self-atom.

## Three sites and a term coordinate

Take a signature $\Sigma$ with a single nonlogical symbol $c$ of type $t$.
Let $L_\sigma$ be the terms of type $\sigma$ in a countable reserve of variables
of each type, modulo identity provable in $C(\Sigma)$. Evaluation in this coordinate
is capture-avoiding substitution, with fresh variables at binders. The identity and
abstraction rules make the result independent of representatives. Quantification is
syntactic here. No truth interpretation with quantifiers over term classes is used.

Write $[M]$ for a term class. For a proposition $P$, $[P]=[\top]$ iff $P$ is a
theorem, by Logical Equivalence and identity substitution. In particular if $Z$
is a property of propositions, $z$ is a fresh propositional variable and
$[Zz]=[\top]$, then $[Z]=[\lambda p\, .\,\top]$ by generalization, abstraction and
$\eta$.

Use sites $R,U,V$ with singleton individual domains and maps
$$
 R\xrightarrow{i} U\xrightarrow{h_n} V,\qquad
 V\xrightarrow{j} U\xrightarrow{r} R,\qquad R\xrightarrow{a}L .
$$
Send the root individual by $a$ to the class of a fixed free individual variable $w$.
For $\tau=\bar\sigma t$ let $A_D$ be the product of argument domains at $D$,
using a singleton for the empty tuple. In order, put
$$
\begin{aligned}
 R_\tau&=\mathcal P(A_R)\times\mathcal P(A_U)\times\mathcal P(A_V)\times L_\tau,\\
 U_\tau&=\mathcal P(A_U)\times(\mathcal P(A_V)^\omega/{\sim})\times R_\tau,\\
 V_\tau&=\mathcal P(A_V)\times U_\tau ,
\end{aligned}
$$
where $\sim$ is eventual equality of whole extensions. Read the first coordinate
currently. Use last projections for $a,r,j$, and set
$$
 i(E,B,D,u)=(B,[\operatorname{const}D]_\sim,(E,B,D,u)),\qquad
 h_n(B,[G]_\sim,x)=(G(n), (B,[G]_\sim,x)).
$$
Read $h_n$ with representatives, using the constant one for each constant class.
Comparisons involving $h_n$ for any finite parameter list are made cofinitely,
since a fixed $n$ alone need not define a map on classes. We have $ri=1$,
$j h_n=1$ and $h_n i=k$ independent of $n$. Interpret $c$ at $R$ by
$(0,0,0,[c])$ and at $U,V$ by its $i,k$ images.

## Interpretation

For application take sections of each extension on the arguments transported to
that coordinate, and apply the last coordinate to the last projection of the
argument. For an abstraction let $H_D(g)$ be the current extension of the body
over the full local domain at assignment $g$, retaining any further arguments.
For the abstraction values $Q_D$ use
$$
\begin{aligned}
 Q_R(g)&=(H_R(g),H_U(ig),H_V(kg),Q_L(ag)),\\
 Q_U(g)&=(H_U(g),[n\mapsto H_V(h_ng)]_\sim,Q_R(rg)),\\
 Q_V(g)&=(H_V(g),Q_U(jg)).
\end{aligned}
$$
Here $Q_L$ uses syntactic abstraction. The current logical clauses are classical
and use the entire local domains. Give each logical operation its corresponding
coordinates by the same prescription. Singletons at each site separate all
distinct entities, so Leibniz identity is literal identity.

Induction on terms gives commutation with $i,k,r,j,a$ exactly and with $h_n$
cofinitely. For $i$ this uses the constant forecast because $h_n i=k$. For $h_n$
the first extension is the forecast entry and the last coordinate is the entire
$U$ value. In the abstraction step the finitely many free parameters agree on one
cofinite set, independently of every fresh bound argument. This proves
substitution and $\beta$. Reabstracting the sections recovers the current and
forecast extensions, and $\eta$ holds also in the term coordinate.
The usual proof induction for C uses truth at the three sites together with
provability of the substituted theorems in the term coordinate. In Logical
Equivalence the body extensions agree at all three sites on every assignment,
hence in the whole forecasts. The last coordinate agrees by the same rule on
terms, taking the substituted variables fresh at the binder.

Thus necessity, being identity to top, at $R$ means truth at $R,U,V$ on the
specified assignments and class $[\top]$ at $L$. At $U$ it requires current
truth, cofinite truth at $V$ and necessity of the $R$ projection. At $V$ it
requires current truth and necessity of the $U$ projection.

For the [[signatures|signature]] scheme, the term coordinate of any closed $P$
at $R$ is $[P]$. For one displayed individual variable $x$ it is $[P(w/x)]$,
renaming bound variables first. If $P$ is consistent with $C(\Sigma)$, neither
its negation nor the corresponding renaming of its negation can be a theorem.
So $P$ is possible. There are no individual names, and with two or more variables
the distinctness antecedent fails. This proves Possibility+ for the signature.

## Finite inextensibility

Use the [first-entrance omission and return tests](return-series-forecasts.html#the-two-finite-bounds). At $U$ take the cofinite filter. Under $j$ at $V$ and $r$ at $U$ one can delete just one tuple in the predecessor's current extension, keeping the other coordinates full. At $U$ one can make independent single deletions in the forecast rows, with top return. Since $jh_n=1$, encountering such a deletion determines the original tuple. The two tests therefore give finiteness at $U$ for inextensible relations, and the fixed entrance $i$ gives finiteness at $R$ since $ri=1$. External finiteness implies Frege finiteness by adjoining one tuple at a time.

## An infinite weakly rigid property

Put $S=R_t$ and
$$
 F=(S,i[S],k[S],[\lambda p\, .\,\top]).
$$
Every $p\in S$ necessarily satisfies $F$. If each necessarily satisfies a root
tester $Z$, its first three coordinates contain the displayed extensions. For
its last coordinate, choose a propositional variable $z$ fresh for a representative
of $aZ$. Some member of $S$ has term coordinate $[z]$, so $[(aZ)z]=[\top]$,
using this representative. Thus $aZ$ is top by the fresh-variable argument.
Consequently $F\le Z$, proving weak rigidity.

Distinct free variables give distinct term classes by classical valuations, so
$S$ is infinite. As all current extensions at $R$ are available, the standard
successor orbit of Frege zero is admitted as an inductive property and none of
its members counts $S$. This refutes Finite Weak Rigidity.
Further, $iF$ cannot be weakly rigid.
In the omission argument take $B=i[S]$ and $G(n)=k[S]$ for every $n$, so
$j[G(n)]=B$ directly. Hence $F$ witnesses failure of Tame Rigidity.
The property of being weakly rigid and entailing $F$ holds of
$F$ here but fails of $iF$ at $U$, refuting even its weak persistence and so
Weakly Rigid Power.

## An atom that splits where true

At $R$ let $p=(0,0,1,[\bot])$. This is an atom since order is coordinatewise
and the third scalar coordinate has two values. At $V$ its image $kp=(1,ip)$
is true but strictly above $(1,\bot_U)$, as $ri p=p\ne\bot_R$. Thus $p$ is
not a self-atom.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026. Signature
expansion, finite inextensibility and atom instance by GPT-6.3 Astra (OpenAI), prompted
by Daniel Kodsi, on the same date.
