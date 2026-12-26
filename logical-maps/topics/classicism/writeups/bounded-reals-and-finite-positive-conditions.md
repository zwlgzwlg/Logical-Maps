# Changing CH while preserving propositional completeness and necessary distinctness

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 26 December 2026.

The same rigid real number structure at each type can satisfy CH at one point and fail
it at another, even with necessary Boolean Completeness at $t$ and necessary Distinctness
at every type. We use the [preservation test](preserving-regular-opens.html) for Bacon's
full Boolean-valued models.

The ground for the Boolean interpretation is a model $W$ of ZF in which every uncountable set of reals contains a copy of the reals. Over it we add an infinite set with no countably infinite subset. The key preservation calculation is about **two copies** of this forcing. It ensures that even new families of ground truth values have ground suprema.

## Bounded reals

Start in $L$ for relative consistency over ZFC. Put $\kappa=\aleph_\omega^L$, a singular strong limit. At stage $n<\omega$ take one copy of each collapse $\operatorname{Coll}(\omega,\aleph_i^L)$ for $i\le n$, using finite partial functions from $\omega$ to the indicated ordinal. Take the finite-support product of all stages, with generic $G$. Thus every bounded block of coordinates has disjoint copies arbitrarily far out. In the extension set
$$
 M_n=L[G_{<n}],\qquad R_n=(2^\omega)^{M_n},\qquad
 R=\bigcup_n R_n,\qquad W=L(R).
$$
Use the constructible hierarchy with transitive base containing $R$ and its elements. This is an inner model of ZF. Every element is definable in the ambient extension from $R$, ordinals and finitely many elements of $R$, by induction through the definitions. No sequence listing the stages is used as a parameter in $W$.

Every real in $W$ lies in $R$. Put the finitely many real parameters in $M_n$. The remaining forcing is weakly homogeneous by permutations of the finite input positions in the factors, preserving the name for $R$. Opposite decisions of a digit could be made compatible, so the real belongs to $M_n$. Conversely $R\subset W$. In particular every sequence of reals in $W$ is coded by a single bounded-stage real. For each $n$ separately, $R_n$ has an enumeration in a later stage, since the set of nice names for the earlier reals has size below $\kappa$ and a later collapse makes it countable. Such an enumeration is coded by a real in $R$, so $R_n$ is countable in $W$.

## CH in the ground of the interpretation

Take $X\subseteq R$ in $W$ with a definition as above, its parameters other than $R$ in $M_n$. If $X\subseteq R_n$ it is countable. Otherwise take $x\in X\setminus R_n$ and a name $\tau$ over $M_n$ for it in the finite block $Q$ from $n$ up to some $m$. There is a condition $q\in Q$ forcing $\tau$ new over $M_n$ and forcing that the remaining product after $m$ makes the defining formula of $X$ true of $\tau$. Indeed the tail is homogeneous preserving $R$, and we can strengthen in the original generic.

We spell out why **every** $M_n$-generic $H$ for $Q$ containing $q$ and belonging to a bounded stage gives $\tau[H]\in X$. Take $k\ge m$ with $H\in M_k$. The intermediate extension $M_n[H]\subseteq M_k$ comes from a quotient of the bounded block's Boolean completion, of size below $\kappa$. Indeed, restrict the block below a condition in the generic forcing that the name for $H$ is a filter meeting every dense set in the ground set of dense subsets of $Q$. The Boolean values of membership in $H$ generate a complete subalgebra of this restricted completion. It gives the intermediate extension $M_n[H]$, leaving the indicated quotient. All bounded blocks and their completions have size below $\kappa$, also after forcing with a bounded block, by the strong limit bound.

Choose a later stage $l>k$ with largest factor $\operatorname{Coll}(\omega,\lambda)$ so large that the quotient and the intervening factors, including the smaller factors at $l$, have size below $\lambda$. The same holds for the block from $m$ up to this largest factor. Here $\lambda$ can be taken a regular uncountable cardinal still preserved over the bounded grounds. Over $M_n[H]$ the actual quotient followed by the intervening forcing through stage $l$, and the intended product from $m$ through $l$, are both equivalent to $\operatorname{Coll}(\omega,\lambda)$.

For the last fact, each forcing has a dense set of size $\lambda$, collapses $\lambda$ to countable and has an antichain of size $\lambda$ below every condition from the final collapse. In the completion take a name enumerating the dense set in the extension. At level $r$ below every node refine by a maximal antichain deciding the $r$th listed condition and whether the generic contains it. Split further to size $\lambda$. The union of the levels is dense, since below any prescribed dense-set condition one can force it to occur at some position in the enumeration and to belong to the generic. The resulting tree is the finite-sequence collapse.

Thus we can present the actual extension with $H$ first and the required subsequent product, keeping all coordinates past $l$. The models from stage $l+1$ onward agree, so $R$ itself has not changed. This proves the claim about $H$.

In a sufficiently late bounded stage all dense subsets of $Q$ in $M_n$ have a single enumeration, again by collapsing a set of size below $\kappa$. Construct there a binary tree of stronger conditions below $q$, meeting the successive dense sets and deciding successively longer initial segments of $\tau$, with incompatible strings at siblings. Each condition allows such a split since otherwise it would decide a single old real. The tree of **strings** has a real code belonging to $W$. For each $y\in R$, its branch gives an $M_n$-generic filter in a bounded stage containing both $y$ and the construction. The preceding claim puts the resulting real in $X$. Reading the strings therefore gives an injection $R\to X$ in $W$. Cantor–Bernstein proves the required CH without using Choice in $W$.

## A forcing whose finite products have small decisions

Work in $W$. Let $P$ consist of pairs $(s,U)$ with $s\subset R$ finite and $U\subset R$ at most countable, disjoint from $s$. An extension enlarges both sets. Compatibility means that neither positive part meets the other's negative part.

For any $n$ put $C=R_n$. For finite $s\subset C$ write
$$
 e_s=(s,C\setminus s).
$$
These form a maximal antichain since any condition agrees with one of these decisions on its positive part inside $C$. We prove that for any sequence in $W$ of regular open subsets of $P^k$, $k=1,2$, some $n$ works for the entire sequence in the following sense. **Every tuple of the $e_s$ decides every one of these regular opens.** A single open can of course be repeated.

Use a definition of the sequence in the ambient collapse extension with all real parameters in $M_n$. Suppose one tuple of those decisions has extensions $p,q$ on opposite sides of an open, meaning inside the regular downset and inside its Boolean complement. Each tuple is coded by bounded reals, using enumerations of its at most countable negative parts. Take bounded block names over $M_n$ for the two tuples and a condition in the tail forcing both assertions and the common decisions. The decisions themselves are parameters in $M_n$, where $C$ is the entire set of reals. Countability of $C$ is available in $W$.

Move the bounded coordinates of the names and condition outside $M_n$ to disjoint fresh copies, using a finite permutation of equal factors fixing the initial block. It preserves $R$ because all sufficiently late intermediate extensions are unchanged. Hence it preserves the definition of the sequence. The original and moved forcing conditions are compatible. Together they put $p$ and the moved $q$ on opposite sides. Yet the two tuples are compatible in $P^k$. Indeed the two blocks are mutually generic over $M_n$, so their common reals belong to $M_n$. To see this, any product condition forcing two real names on separate coordinates equal must already decide every bit on each side, since independent opposite decisions are compatible. All reals occurring in either tuple, including the individual elements of its negative parts, are in the corresponding block extension. A conflict would therefore occur inside $C$, where the decisions agree. This contradiction proves the assertion, using regularity to pass from no opposite extensions to decision.

## Preservation and failure of CH

Let $H$ be $P$-generic over $W$. No new reals are added. Apply the simultaneous decision assertion to the truth values of the bits of a name. The one $e_s$ in $H$ at the resulting stage determines the entire real in $W$.

Moreover
$$
               \mathrm{RO}(P)^{W[H]}=\mathrm{RO}(P)^W .
$$
Regularity of an old downset is absolute, by the density test on the same conditions. For the reverse inclusion let $\dot b$ be forced to be a regular downset, taking it empty outside a condition forcing this if necessary. In $W$ form the following regular downset of the product.
$$
                 U=\{(p,q):p\Vdash q\in\dot b\}.
$$
If $(p,q)$ does not belong, strengthen $p$ to force nonmembership. By regularity of $\dot b$, strengthen further and fix $q'\le q$ forced to have no extension in $\dot b$. This gives an extension disjoint from $U$. The witness is a ground condition, so choosing it below a strengthening needs no maximum principle in ZF.

Take $C$ for this product decision and $e_s\in H$. Then $\dot b[H]$ is exactly the union of the cones below $e_t$ for which $(e_s,e_t)\in U$, regularized in $P$. In fact $e_s$ forces membership of these $e_t$ and forces that the other $e_t$ have no extension in $\dot b$, by the opposite product decision. This gives a definition in $W$. In particular **every** family in $W[H]$ of ground regular opens has a ground supremum, obtained by regularizing the union.

On the other hand, the union $A$ of the finite positive sets in $H$ is infinite by density and meets each ground countable set only finitely, since one may exclude all remaining members of that set in one step. Every sequence of reals is old, so $A$ has no countably infinite subset. It can neither inject into the numbers nor contain a copy of $R$. Thus CH fails in $W[H]$.

## Applying the preservation test

Interpret the types in $W$ with $B=\mathbf 2\times\mathrm{RO}(P)$ and
$D_e=\omega\sqcup R$. Use the number zero and top relations for constants.
The [shared argument](preserving-regular-opens.html) now gives necessary propositional
completeness. Every condition splits by including or excluding a real outside its two
parts. The ground reals cannot be well-ordered in $W$, since a ground well-order would
still be a well-order in the extension by its ground isomorphism to an ordinal. It would
supply a countably infinite subset of $A$.

Here the fixed labels for numbers and reals exist at **every type**. At $e$ use the
two summands. At $t$ send $x$ to the Boolean value of $x$ belonging to the generic set,
using first coordinate zero. Distinct $x,y$ have different values since the condition
$(\{x\},\{y\})$ separates them. Use first coordinate one and any fixed sequence of
distinct such second coordinates for number labels. Constant functions lift the labels
to every higher type. Thus Analytic Necessitism holds. On the same structure, the ground
and generic readings of CH disagree, as required.

Both forcing calculations can be read as forcing arguments over ZFC, with the second performed internally to $L(R)$. The C structure and the calculations of its Boolean values are sets there. No assumption of an inaccessible cardinal or of a transitive model of full ZFC is required.
