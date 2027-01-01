# Omissions on a return with countable supports

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

A root D has Boolean Completeness, necessary Actuality and necessary Tame Rigidity. Inextensible Comprehension fails at the next site R. We first build R and S, which can return to each other, and then give the common entrance from D.

## Returns on countably supported objects

Work in ZFC. Use the [permutation argument](proof-comparison-with-side.html) with countable pins. At R and S the individuals are an uncountable set X of labels together with one further individual d. Let G be all permutations of X, extended to fix d. Pins are countable subsets of X. A pin fixes a value when all permutations fixing the pin pointwise fix that value. Fix a countably supported injection i of X onto X minus one label b. A shift here means an injection that is the forward shift on a sequence of distinct labels and fixes everything else. Let K consist of all shifts and identity 1. The support of a shift is the set it moves.

There are arrows $h_k$ from R to S for k in K, and j from S back to R. On individuals these are k and i respectively. All injections used here fix d. In the next displays E and V denote extensions on R and S argument tuples, respectively.

$$
    R:\ (E,(V_k)_{k\in K}),\qquad S:\ (V,r)\quad(r\text{ an R object}).
$$

Use the natural action of G on R, relabeling the index k by conjugation. At S act by g on the extension and by $i\star g$ on the R tag, where $i\star g$ here denotes the permutation fixing b and acting as g in the i-coordinates. Require each whole object to have a countable pin. At R also require that for some countable pin M

$$
    \operatorname{supp}(k)\cap M=\varnothing\quad\Longrightarrow\quad V_k=V_1.
$$

These domains are G-invariant. Every R value is permitted as an S tag since the inverse image of a pin suffices. Each $V_k$ has a countable pin by adjoining the support of k to a pin for the family.

On R objects let $u_*$ for any injection u of the labels act by a permutation implementing u on a pin. This is independent of all choices since a partial injection on a countable set extends to a permutation, and two countable pins can be combined. It acts by one permutation on each finite tuple, respects composition (the image of the pin pins the result), and is injective. Put

$$
 h_k r=(V_k,(i k)_*r),\qquad j(V,r)=r.
$$

Thus $j h_k = (i k)_*$. Also $h_{gkg^{-1}}(gr)=g(h_k r)$ with the indicated S action. If the support of k misses a sufficiently large countable pin of r, $h_k r$ equals $h_1 r$ as a whole S object.

Use current computation on all current arguments, filling $V_k$ by the current S computation on the $h_k$ parameters, and the S tag by the R computation on returned parameters. For each compound expression compute the R result first, since the current computations need only subterms. The displayed equivariance of h and the intertwining of j give equivariance of both calculations. The common countable pin of all free parameters suffices for the extra constraint on $V_k$, including at binders, since whole parameter values agree. Equivariance at R implies commutation with $u_*$ by implementing u on the parameters and output together. Thus j $h_k$ gives the required tag equation to verify commutation with $h_k$. The ordinary section and abstraction rules give substitution, conversions and equivalence. Current singleton tests exist, and every displayed coordinate is observed, giving C. Use d and top constants. Order is componentwise. One step from R tests each S row, and return after that step acts as a common permutation on the pair, preserving comparison. Starting at S, one tests the present row and compares the tags at R.

At R the current bit alone isolates the present truth and entails every current truth. At S use the current bit with bottom tag. Thus Actuality holds at both sites.

## Failure of Inextensible Comprehension at R

Suppose an individual predicate at R with universal current extension were inextensible. At S after $h_1$ take the tester full now and returning to an R predicate with current extension all except b and all S rows full. Every S individual necessarily passes, since j sends it into the indicated R extension, and all S rows of the returned test are full. More explicitly, a tuple at R necessarily passes a test exactly when it passes now and its $h_k$ images pass at S for all k, by applying the order calculation to its application proposition. But the predicate transported from R into S returns to the $i_*$-image of the original, still currently full. Thus weak inextensibility fails at S, contradicting inextensibility at R.

## Tame Rigidity at both sites

Let F at R be weakly rigid, with current extension E and pin M enlarged for the extra constraint. Its S extension at each nonidentity k equals $h_k$[E]. Persistence gives one inclusion, and the tester full except for imposing this set at the single k gives the other. The tester is admitted since M together with the support of k pins this coordinate and its indicated set. At the identity index we need the same equality despite the constraint. Persistence and the constraint give $h_1[E]\subseteq V_1=h_k[E]$ whenever k is a nonidentity shift whose support misses M. Applying j yields $E\subseteq k_*[E]$ by injectivity of $i_*$.

In fact $k_*[E]$ is the same set for all nonidentity k missing M, since its $i_*$ image is $j[V_1]$. It equals E. For a tuple y in this common set choose a shift avoiding both M and a pin of y. Its action fixes y, hence injectivity gives y in E. Conversely use the inclusion just proved. Also if $v\in V_1$ write $jv=i_*y$ with $y\in E$. Choose a nonidentity k whose support misses M and a pin of y. Then $v=h_k x$ for some $x\in E$, and $k_*x=y=k_*y$ gives $x=y$. Hence v=$h_1$ y. This proves exactness also at 1.

For an arbitrary k choose a nonidentity shift l missing M. There is a permutation g with i k = g l if k=1. For a nonidentity k use instead a product L of two shifts on disjoint sequences missing M, so i k = g L since both ranges omit two points. In each case the rightmost injection fixes M pointwise and carries E onto E by the preceding paragraph. So $(i k)_*F$ has current extension $g[E]=(i k)_*[E]$. It is itself weakly rigid, since it is a permutation translate of F. On the first step from R the image is exact by the preceding calculation at every k. The image on return is therefore $j[h_k[E]]=(i k)_*[E]$, exactly the field just computed. Since the returned value is again weakly rigid, iteration gives exact images at every step and proves rigidity of F.

For a weakly rigid field at S with extension U and tag r, the current extension of r is exactly j[U]. It contains this by persistence. The R tester with this current row and all S rows full is admitted (adjoin b to the i-image of a pin for U). Use it as the tag of a full-current S tester to get the reverse inclusion. Furthermore any R tester necessarily covering j[U] can likewise serve as tag and thus lies above r. Hence r is weakly rigid and hence rigid. This proves Tame at S too.

## A common entrance

Prepend an object D with just d. A relation has a free current row and one invariant row at R and one invariant row at S. Enter R with that R row and the S row constant across k. Enter S with the S row and that entire invariant R value as tag. These entrances commute with all further moves since injections act on an invariant R value by a permutation. Their projections are invariant, so the current computations on entered parameters are invariant, including on new arguments, and the usual independent-row prescription gives C at D. Arbitrary rowwise unions give Boolean Completeness. Current fields have rigid exact image tables since all their projections are fixed pointwise. Every weakly rigid coextension equals the rigid exact image by mutual testing. Thus Tame Rigidity holds here as well. The isolated current atom gives Actuality here, so necessary Actuality and hence necessary Weakly Inextensible Comprehension hold. Since D sees R, Inextensible Comprehension fails to hold necessarily at D.
