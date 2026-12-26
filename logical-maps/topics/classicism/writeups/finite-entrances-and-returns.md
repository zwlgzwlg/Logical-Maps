# Finite entrances and returns

Each of three models of C has ND and B for sentences of the signature. At the indicated type the Axiom of Infinity holds at the root and its necessitation fails.

| Model | Type | Further principles at the root |
|---|---|---|
| Finite individual domains | $e$ | Gallin Extensional Comprehension, Functional Choice and Plenitude |
| Finite labels | $t$ | Gallin Extensional Comprehension and Plenitude |
| Translations | $t$ | Atomlessness |

The constructions use ZFC and work for any signature. The idea is to make each particular root object recoverable on return from almost every entrance. The threshold may depend on the object. This allows the entrance domains to be finite at one type while every fixed pair of distinct root objects stays distinct.

## The data

Use the two kinds of domain of the [reduced-power retraction](reduced-power-retraction.html), with a different site domain at each finite stage. We give the direct interpretation of C, as in the [one-ultrafilter retraction](ultrafilter-stack.html).

Fix a free ultrafilter $U$ on the positive integers. At a relation type $\tau=\sigma_1\ldots\sigma_d t$, write $B$ for the product of the lower argument domains at the root $R$, and $B_i$ or $B_F$ for its analogue at a site. For $d=0$ take a singleton, so an extension is a bit. First form the root domain at $\tau$, then the site domains at $\tau$. The return $J$ of a site relation always reads its root coordinate. We use the same letters for maps on argument tuples, applied componentwise. All individual names denote zero or the unique individual and all relational names denote top.

### 1. Finite individual domains

The root individuals are $\mathbb N$. At $S_i$ take the numbers less than $i$, with return by inclusion. Entrance $H_i$ fixes these numbers and sends all others to zero. For relations take
$$
 D_\tau(R)=\mathcal P(B)\times\left(\prod_i\mathcal P(B_i)/U\right),
 \qquad
 D_\tau(S_i)=\mathcal P(B_i)\times D_\tau(R).
$$
Read the first entry as current extension. For $x=(X,[Y])$, using any representative, put $H_i x=(Y_i,x)$. One fixed $i$ need not give a map on classes. Different representatives agree on a large set of indices, with equality of the entire extensions there. For each fixed finite tuple $\bar x$ we have $JH_i\bar x=\bar x$ for all sufficiently large $i$.

### 2. Finite labels

Here and below take a single individual everywhere. Let $A$ be a countably infinite set of labels acted on by all permutations. A finite support is a finite set whose pointwise stabilizer fixes the object in question.

The sites are $S_F$ for nonempty finite $F\subset A$. For a fixed label $a$, test a finitely supported condition on sets $F$ containing $a$ as follows. Include $a$ in a support $D$ of the condition. For each size at least $|D|$, all $F$ of that size containing $D$ give the same answer, since they are conjugate over $D$. Say the condition holds for almost all $F$ if this answer is positive for $U$-almost all sizes. Enlarging $D$ does not change the verdict. Taking common supports thus gives an ultrafilter on the supported conditions, and we can require $F$ to contain any prescribed finite set.

A root relation is represented by a current extension $X\subseteq B$ and an array
$$
 Y_{a,F}\subseteq B_F \qquad(a\in F).
$$
Require a finite support for the whole record, under simultaneous permutation of labels, sets and arguments. Identify records with the same current extension and with equal array rows for each $a$, each on almost all $F$. Permutations carry the tests into one another, so this defines their action on the quotient.

At $S_F$ take any current extension on $B_F$ and any root return coordinate fixed over $F$. The permutations carry domains to domains, and the pointwise stabilizer of $F$ fixes every object of $S_F$, by induction on type. For a representative of $x$ supported inside $F$, put $H_{a,F}x=(Y_{a,F},x)$. Thus $JH_{a,F}x=x$ wherever defined. For each $a$ the definition applies simultaneously to any fixed finite tuple of representatives on almost all $F$.

### 3. Translations

Use the group $G=2^{\mathbb N}$ under bitwise addition. Let $F$ run through the nonempty finite initial segments of $\mathbb N$, with $U$ applied to their lengths. A root relation has two tables
$$
 X(g)\subseteq B,\qquad Y(g,F)\subseteq B_F \qquad(g\in G).
$$
Both depend on $g$ through one fixed finite initial segment, uniformly in $F$. Identify records with the same $X$ and the same entire function $Y(-,F)$ for almost all $F$. Read $X(0)$ at the root. Translation $T_h$ replaces $g$ by $h+g$ in both tables. This is an invertible motion of the root.

At $S_F$ take any current extension on $B_F$ and any root return coordinate fixed under all translations vanishing on $F$. For $F$ containing the dependence segment of the chosen representative of $x$, put
$$
 H_{g,F}x=(Y(g,F),T_g x).
$$
The return is admissible and $JH_{g,F}x=T_g x$. This holds simultaneously for all $g$ once $F$ suffices for the given parameters.

## Interpretation of C

Current evaluation uses ordinary Boolean operations, equality of whole objects, and quantification over the full local domains. Current singleton tests exist at every type. In the labelled root a tuple supports its singleton in the sense that any common support of the entries suffices. In the translation model one may use a constant first table for any prescribed current subset.

For an abstract $\lambda\bar z.\phi(\bar z,\bar x)$ use the following clauses, including the empty tuple for a proposition.

* At the root take the current extension. In model 3 take at $g$ the current extension on parameters $T_g\bar x$.
* In each entrance row use the extension of $\phi$ at the site on the entrance images of $\bar x$, ranging $\bar z$ over **all** site tuples. In models 2 and 3 use the empty row where $F$ is too small for the chosen representatives.
* At a site take the local extension and, as return, the root abstract evaluated on the returned parameters.

At a given term compute the root case first. It uses only evaluations of proper subterms at the two kinds. Application takes sections at the corresponding arguments in each row. At a site its return is the returned operator applied to the returned argument.

Here are the checks for these clauses. Changing representatives of finitely many parameters preserves their entrance images on a common large set, separately for each $a$ in model 2 and uniformly in $g$ in model 3. This yields equality of whole rows without any intersection over newly bound arguments. In model 2 evaluation is equivariant by induction, since permutations act by bijections of the domains and the tests on rows respect relabelling. Thus the root tables have the common parameter support and the root result on returned site parameters is fixed over $F$. In model 3 the translated representatives and entrance images depend only on the common finite segment. Translation commutes with evaluation by addition of the indices, so the root result on returned parameters is invariant under translations vanishing on $F$.

Evaluation commutes exactly with $J$. It commutes with entrance on the indicated large sets. Indeed the current site row of the computed abstract is correct by construction, and the return is correct by the recovery equations for $\bar x$, using translation in model 3. For application the current row uses the section at the entrance argument and the return uses precisely its recovered value. In model 1 the eventual recovery of each fixed individual suffices. These induction clauses give substitution. Beta follows by taking the sections and eta by reconstructing the rows on all their arguments. H-equivalent bodies have identical extensions at every assignment at both kinds, hence equal abstracts including their return coordinates. This gives Logical Equivalence and verifies C.

In particular, since necessity is equality to top, at the root it requires current truth and truth on almost all entrances in model 1. Model 2 uses current truth and, for each label, truth on almost all corresponding entrances. Model 3 requires truth at all translations and on almost all $F$ at all translated entrances. At a site it requires current truth and root necessity on the returned parameters.

## The modal and cardinal verdicts

ND holds at the root. A given distinction survives all the required entrances because the return recovers both objects, up to a common invertible translation in model 3. A true closed sentence of the signature is possible at every site by return, since the names return unchanged. It is true at every ordinary root translation as well. This proves B for signature sentences.

In the counts below, the standard successor iterates of Frege zero count the ordinary finite sizes by the successor clause. Their set has a current predicate at every kind. At the labelled root it is invariant, and elsewhere every current subset is available. It is inductive, so these iterates exhaust the Frege numbers. Thus it suffices to check actual domain sizes.

* In model 1 the individuals are infinite at $R$ and finite at every $S_i$.
* In model 2 a root proposition consists of a bit and a finitely supported subset of $A$. For each $a$ the row gives one bit by the ultrafilter test. Conversely each supported subset gives such rows by testing $a$ alone. In particular all singleton labels occur. The subsets fixed over $F$ are determined by their intersection with $F$ and one bit outside $F$. So the site propositions, each a local bit and one such fixed root proposition, form a finite set.
* In model 3 the array of a proposition gives one finite-coordinate bit function on $G$ modulo $U$, since only finitely many functions use its prescribed segment. Thus a root proposition is a pair of independent finite-coordinate bit functions. The root algebra is infinite and atomless, since in any nonzero part one may split an occupied cylinder with one further bit. A root proposition invariant under all translations vanishing on $F$ uses only the bits in $F$. There are only finitely many such pairs, so again the sites have finitely many propositions.

In each case the indicated infinity sentence holds at $R$ and fails the entrance test for its necessity.

## Gallin comprehension and operations

In models 1 and 2 let $X$ be a given current root extension. Keep $X$ and give it the entrance rows $J^{-1}X$. In model 2 these are jointly supported by any support of $X$. For each fixed root tuple the bit persists on the required entrances by recovery. At a site every tuple, even a fresh one, has exactly the bit of its return, which in turn persists at the root. This works for both signs. Thus the predicate and its pointwise negation are persistent, giving Gallin Extensional Comprehension.

For Functional Choice in model 1, choose an allowed whole relational output $f(x)$ for each current input and a representative of each output. Use the current extension of $f(x)$ as section at $x$. In row $i$, at local input $b$, use the $i$th row of the representative of $f(Jb)$ as section. For each fixed $x$ this recovers $f(x)$ as a whole object by eventual recovery of $x$. This also proves Plenitude.

For Plenitude in model 2, a total single-valued current relation gives a function $f$ equivariant over some finite support $P$. The same section construction, now at $(a,F)$, works provided the representatives of $f(x)$ can be chosen equivariantly over $P$. We finish by proving this.

Choose one $x$ per orbit under the pointwise stabilizer of $P$. Write $H$ for the stabilizer of this $x$ within that group. Then $H$ fixes $f(x)$. Take a representative with array $Y$ for $f(x)$ and enlarge its finite support $D$ to contain $P$ and a support of $x$. Retain the current extension, and replace its array by
$$
 Y'_{a,F}=\bigcup_{\substack{h\in H\\ hD\subseteq F}}(hY)_{a,F}.
$$
The result is $H$-fixed and hence supported by $D$.

Fix $a$. For $F$ containing $D$ and $a$, the identity contributes. To see that all contributions agree with the original row on a common large set, group the restrictions $h|_D$ up to postcomposition by permutations fixing $D$ and $a$ pointwise. There are only finitely many patterns, determined by which entries land at which points of $D\cup\{a\}$. For a representative $g\in H$ of each pattern, $gY$ agrees with $Y$ on almost all $F$ containing $D,gD$ and $a$, since their classes agree. Intersect these finitely many sets of good sizes. If $h$ contributes at such a size, write $h|_D=kg|_D$ with $k$ fixing $D$ and $a$ pointwise. The set $k^{-1}F$ contains $D,gD$ and $a$. Transport the equality there by $k$, using $kY=Y$ and $kgY=hY$. This proves the claimed simultaneous agreement.

Consequently $Y'$ still represents the required output. Translate the chosen representative along its orbit. The $H$-invariance makes this unambiguous, so assembling over the orbits gives the required equivariant assignment. Its operation has support $P$ and represents the given relation.
