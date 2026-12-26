# Choosing representatives at later points

**Theorem.** With Boolean Completeness at the starting point, at every
accessible point Relational Choice suffices for Transversal Choice. More
precisely, put $\ell=(\sigma t)\sigma t$ and $\tau=\ell(\sigma\sigma t)\sigma t$.
Then
$$
 \mathrm{BC}_\tau\ \longrightarrow\
 \Box\big(\mathrm{RC}_{\sigma t,\sigma}\to\mathrm{TC}_\sigma\big).
$$
Thus necessary Relational Choice gives necessary Transversal Choice under
the single unboxed completeness assumption.

The [argument with Modalized Relational Choice](boolean-completeness-and-modalized-relational-choice-imply-necessary-transversal.html)
grows a partial transversal using one selector that remains functional.
Here the selector and the equivalence relation are both arguments of the
partial transversal. This costs a higher type for the join, but allows
either argument to appear for the first time at the point of use.

## One relation for all the choices

Write $A_{L,E}(x)$ for $((AL)E)x$, where $A$ has type $\tau$.
Call a pair $L,E$ suitable if $L$ is functional and $E$ is an equivalence
relation. Call $A$ separated if, necessarily, for each suitable pair its
section contains at most one member of each $E$-class. Suitability is
tested inside the box.

The separated relations are chain complete in the order of necessary
inclusion. To see this, define
$$
 (\Gamma B)_{L,E}(x)\ \longleftrightarrow\
 \big(\mathrm{Suitable}(L,E)\to
       \forall y\, (B_{L,E}(y)\land (Ex)y\to x=y)\big).
$$
By symmetry of $E$ on the sections being tested,
$A\leq\Gamma B$ iff $B\leq\Gamma A$. Separation says $A\leq\Gamma A$.
Any two members $A,B$ of a chain of separated relations satisfy
$A\leq\Gamma B$, by separation of the larger one. Take the join $J$
of the chain by Boolean Completeness at $\tau$. For each member $B$ we
have $J\leq\Gamma B$, hence $B\leq\Gamma J$. Taking the join again gives
$J\leq\Gamma J$. This works for the empty chain too.

In each section apply the same growth rule. Put
$$
 U_{A,L,E}=\lambda y.\neg\exists x\,(A_{L,E}(x)\land(Ex)y)
$$
and define
$$
 (\Phi A)_{L,E}(y) \ \longleftrightarrow\
 A_{L,E}(y)\lor\big(U_{A,L,E}(y)\land (L U_{A,L,E})y\big).
$$
This term is inflationary. On every suitable section it adds at most one
element, and only in a class still missed. It therefore preserves
separation. The Bourbaki–Witt lemma (Background, *Relations, orders and fixed points*)
applied at the starting point to this partial order and the graph of
$\Phi$ gives a separated $A$ **identical** to $\Phi A$.

## Using the relation

At any accessible point with a nonempty domain of type $\sigma$, apply
local Relational Choice to the serial relation
$P(y)\lor\neg\exists z\,P(z)$. The resulting $L$ picks a member of
every inhabited $P$. Take any local equivalence relation $E$.
The fixed point identity holds here, including on these arguments.
If the section missed a class, $U_{A,L,E}$ would be inhabited.
Its chosen member would already be in $A_{L,E}$, contradicting
reflexivity of $E$. Thus this section is a transversal. An empty domain
has the empty transversal.

For coextension on properties this gives necessary Transversal as well.
The earlier argument still uses a lower completeness type when one
necessarily functional selector is available.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, adapting the argument of GPT-6
Astra (OpenAI), prompted by Daniel Kodsi, 26 October 2026.
