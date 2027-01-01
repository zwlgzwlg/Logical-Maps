# Witness trees at every hyperfinite stage

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

We adapt [Trees above increasing hyperfinite stages](increasing-stage-witness-trees.html). Repeating the heights at every stage gives B for pure sentences. Choosing the evaluation height last allows the names to witness every **current** demand, even though later sites have additional demands.

## Sites and tables

Take a finite list of $m$ instances of Witnessed Possibility. Put $H=m+1$ and $b=\max(1,m)$. At each stage take sites of heights $0,\ldots,H$. A site of positive height has $b$ independent arrows to the next lower height. A leaf, at height zero, can move to any height of any later stage.

Use the [increasing hyperfinite stages](increasing-hyperfinite-stages.html), starting at the first generic size. Let $K$ be the positive integers and $U$ a free ultrafilter on $K$. Starting from $M_{-1}=(V_{\omega+\omega},\in,U)$, take successive elementary extensions $M_i$ with $k_i$ in every $U$-large set from $M_{i-1}$. Compactness gives each step, and $k_i$ exceeds every natural number of $M_{i-1}$. All set constructions at stage $i$ are internal to $M_i$.

Take a singleton individual domain. At size $k$ and height $h$ put
$$
 R_\tau(k,h)=\mathcal P\left(\prod_{a=1}^r D_{\sigma_a}(k,h)\right)
 \quad(\tau=\sigma_1\cdots\sigma_r t).
$$
With $G_k$ the cyclic group of order $k$, use
$$
 \begin{aligned}
 B_\tau&=\left(\prod_{y\in K}\prod_{\ell=0}^H R_\tau(y,\ell)\right)/U,\\
 D_\tau(k,0)&=R_\tau(k,0)^{G_k}\times B_\tau,\\
 D_\tau(k,h)&=R_\tau(k,h)^{G_k}\times D_\tau(k,h-1)^b\qquad(0<h\le H).
 \end{aligned}
$$
These are finite-rank constructions for each fixed type and fragment. At stage $i$ use $k=k_i$. Group loops translate the first factor only and the identity row is current. Child arrows take the projections in the second factor.

Given a representative $f$ of a leaf germ, form the repeated value at $(y,\ell)$ with constant group row $f(y,\ell)$. Each child is the repeated value at $(y,\ell-1)$, and at height zero use the germ $[f]$ itself. From a leaf at stage $i$ enter height $\ell$ at stage $j>i$ by this prescription for $y=k_j$ in $M_j$. A change of representative on a small set has no effect. Group and child moves then give the repeated value at the resulting height, and further stage changes still use the same germ. Thus transport composes. Distinct objects differ on some observed row, since different germs already differ at some height at the next stage.

## Terms and counts

As in the stage construction, evaluate terms by set-theoretic formulas uniform in $k,h$ and the whole parameters. For an abstraction compute the extension on all local tuples for each group row with the shifted parameters. Compute child components by the same prescription at lower heights with the projected parameters. At a leaf with parameter germs represented by $f_1,\ldots,f_r$, use as output germ the function assigning to $(y,\ell)$ the extension of the matrix on all tuples at that size and height, with parameters given by the repeated values of the $f_i$. This uses only current evaluation of the matrix, a proper subterm. Changes of representatives leave all $H+1$ extensions unchanged on a common large set.

At a later size elementarity gives the recomputed rows. Indeed the repeated parameters are group-fixed, project to repeated parameters at each child and retain the original representatives at the leaves. Induction on height thus gives agreement of whole objects. Application takes sections on the corresponding transported arguments. This proves term transport, substitution and conversion. Current singletons distinguish values. H-equivalence gives agreement on all observed rows and tuples, hence identical abstracts. This verifies C, with necessity testing all observations.

The scalar germ is $H+1$ bits since $H$ is standard finite. Thus the scalar count is internally finite, with
$$
 L(k,0)=2^{k+H+1},\qquad L(k,h)=2^k L(k,h-1)^b .
$$
For each internal natural $n$ define $C_n$ at type $(tt)t$ by the repeated prescription using the extension at $(y,\ell)$ of the test for exactly $n$ current instances. Zero has this form. Deleting one instance gives $S C_n=C_{n+1}$ on every group row and also in the germ calculation with this representative. These identities hold internally for every $n$. The $C_n$ are distinct by the germ test at sufficiently large $y$. Their internal set is an admitted current inductive field, and internal induction puts every $C_n$ in every such field. Thus these are precisely the Frege numbers and transport takes the corresponding elementary image of $n$.

The number $C_{L(k,h)}$ counts the whole proposition field at each site. Consequently the Axiom of Infinity at $t$ is nowhere possible. Every present count is realized at the next stage since its size exceeds that count. This proves necessary Potential Infinity.

## Heights and witnesses

For a pure sentence and a fixed height, the truth set of sizes $k$ is defined in the ground structure by the uniform evaluation above. Either it or its complement belongs to $U$. Thus the verdict at this height is the same at every stage. From every observation one can descend to a leaf and regain the initial height at a later stage, proving B for pure sentences.

At stage zero mark for each request the least height at which its pure existential antecedent holds, if any. There are at most $m$ marks. Choose an unmarked positive height for evaluation. Every demand triggered there has witnesses at a strictly smaller height in the same stage. Reserve a different immediate child for each such demand and prescribe the constants along that branch down to its witness height. The projections are unrestricted and independent. Names in a given request are distinct, and there is only one individual. The prescriptions therefore coexist.

Apply many-sorted Henkin compactness as in the [earlier witness trees](increasing-stage-witness-trees.html) to obtain all instances simultaneously, retaining B for pure sentences and both cardinality assertions.
