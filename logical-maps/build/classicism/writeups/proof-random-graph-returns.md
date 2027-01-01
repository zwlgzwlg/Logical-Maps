# Graph embeddings with two returns

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

This uses the finite extension argument of [Random graph embeddings that miss one vertex](counted-random-graph-returns.html). Here the marker is a vertex omitted by a particular embedding. It can be removed by either of two returns, and the two choices separate the transported true atom.

## Arrows and tables

Take a countably infinite simple graph $A$ in which any prescription of adjacencies and nonadjacencies to finitely many vertices is realized by infinitely many other vertices. Construct it in finite stages by adjoining one vertex for each prescription on the preceding stage. Finite induced isomorphisms extend to automorphisms by back-and-forth. Likewise a finite induced embedding avoiding a finite set $C$ extends to an isomorphism onto $A\setminus C$.

There is one site. An arrow $m=(w,C,\gamma)$ consists of a finite binary word, a finite list of distinct vertices and an induced embedding $A\to A$ whose image avoids all listed vertices and may also omit other vertices. Read the list as outstanding markers, oldest first, and the word as unmatched returns in travel order. The identity has empty word and list and identity embedding.

To follow $m$ by $n=(v,D,\eta)$ cancel the first $\min(|v|,|C|)$ letters of $v$ against as many final entries of $C$. Append the remaining letters to $w$. Apply $\eta$ to the surviving markers and append $D$. The embedding is $\eta\gamma$. The resulting list is disjoint from the image and has no repetitions. Composition is associative. In a string of arrows, reducing adjacent marker-return pairs terminates and the reductions do not overlap. Each surviving marker is carried by all subsequent embeddings.

Regard graph automorphisms $G$ as arrows with empty word and list. Individuals are $A$ and one extra point $d$. Arrows act by their embeddings and fix $d$. Name $d$ and top relations.

At each relational type take tables of extensions $T(m)$ on the full local tuple domain of the lower argument types, using the singleton domain of empty tuples for propositions. Require
$$
 T(gm)=g[T(m)]\quad(g\in G),
$$
and a finite pin $M\subset A$ such that $T(m)$ depends only on $w,C,\gamma|_M$. Transport is $(mT)(n)=T(nm)$. It preserves equivariance, and $C\cup\gamma[M]$ pins $mT$ by the composition formula. Two arrows agreeing on the stated data give identical **whole transports** of a finitely pinned parameter tuple. In particular a symmetry fixing its pin fixes the tuple.

Evaluate at identity. An abstract at $m$ uses all local tuples and the transported parameters. Its row depends only on their combined finite data. Under postcomposition by $g$ the parameters transform by $g$ and so do the rows, since $g$ permutes all local domains, including those quantified over. Application slices the rows on the transported argument. Composition gives substitution and the conversions. Current singleton tests exist by taking one tuple on the empty word and list and moving it there by the embedding. Indeed on this shape each embedding acts on a fixed tuple as an automorphism extending its restriction to a pin. Equality is detected by all rows on all tuples, so equivalent bodies give identical abstracts. This verifies C with entailment as rowwise inclusion.

Closed sentences on the chosen names have the same truth after every arrow. This gives Converse Witnessed Possibility by taking the very same witnesses at the source, and makes the closed positive instances below necessary.

## Weak copies and joins

Let $E$ be a current field of tuples or of relations, invariant under automorphisms fixing a finite $M$. At $m=(w,C,\gamma)$ let $\ell=(w,C,\delta)$ range over arrows with $\delta|_M=\gamma|_M$. In the tuple case use the row
$$
 \{\ell x:x\in E,\ \ell\text{ as above}\}.
$$
In the relation case use the union of $X(\ell)$ for $X\in E$ and all such $\ell$. Both prescriptions have pin $M$ and are equivariant since postcomposition bijects the allowed variations. At identity the first gives $E$, since on each tuple the permitted embedding acts there as some automorphism fixing $M$. Taking $\ell=m$ gives persistence in the first case and an upper bound in the second.

For minimality let $B$ be any test necessarily accepting each tuple of $E$, or any upper bound for the indicated relations. Enlarge a pin $N$ of $B$ to contain $M$. For one contribution at $\ell$ let $P$ contain $M$ and a pin of its contributor $x$ or $X$. Choose $\eta$ agreeing with $\gamma$ on $N$ and mapping $A$ isomorphically onto $A\setminus C$. Extend $(\eta^{-1}\delta)|_P$ to an automorphism $g$. It fixes $M$, so $gx$ or $gX$ belongs to $E$. With $n=(w,C,\eta)$,
$$
 B(m)=B(n),\qquad \ell x=n(gx),\qquad X(\ell)=(gX)(n).
$$
The first equality uses $N$. The other two use agreement of $\ell$ and $ng$ on $P$. Thus $B$ contains every contribution. This proves weak inextensibility for the first table and leastness for the second. Complementation supplies meets.

## Atoms and returns

No atom has an occupied row with nonempty $C$. Fix such a row and a pin $M$ of the relation. For $a\notin M$ test adjacency of $\gamma(a)$ to the newest marker, taking false for the empty list. Both answers are possible with $w,C,\gamma|_M$ fixed by extending the finite embeddings avoiding $C$. The original row remains occupied in both cases, so the relation splits.

For an occupied row with empty list, replace its embedding by an automorphism agreeing on the pin. By equivariance there is a tuple $x$ at $(w,\varnothing,1)$. The relation contains the table on just this word and empty list whose row is the singleton transported from $x$ by the embedding alone. Each embedding acts there as a common automorphism on pins of $x$ and the relation. This table is an atom. Any part agreeing at $(w,\varnothing,1)$ agrees everywhere on this shape by equivariance and finite pinning, and likewise for any part empty there. Whenever instantiated it becomes a singleton table on just the empty word and list, since only continuations of that shape preserve the occupied word with empty list. It is again an atom. Thus all atoms are self-atoms.

The unique true scalar atom $u$ is supported on the empty word and list. It witnesses Actuality. After one marker is added, the transported atom holds on both single returns. An admitted scalar separates these by their bits, refuting Strong Actuality.

Every truth remains possible after the addition of that marker, since a single return gives the empty shape. Thus $u$ is not ND-necessary. Yet it is two-hat necessary with witness $u$. Wherever $u$ is false but still possible, the word is empty and the list nonempty. Every continuation restoring $u$ has nonempty return word, making the **local** true atom permanently impossible. Thus the transported $u$ is not ND-possible there. This proves $\Box(\Diamond_{\ne}u\to u)$, giving 5-necessity by the comparison of modalities.

Finally suppose an inextensible $Y$ agrees currently with the universal individual field. By weak inextensibility it lies below the weak copy constructed above. After one marker $c$ the latter omits $c$ since every allowed variation avoids it. There take a tester full except on the shape with one return marked $0$ and no markers, where it omits just $\eta(c)$ for that row's embedding $\eta$. The tester is equivariant and pinned by $\{c\}$. Injectivity makes every current member of the entered $Y$ pass necessarily. Yet after this return the composite has empty word and list, acts on $Y$ as an automorphism, and has universal extension for $Y$. This contradicts weak inextensibility at the marked observation.
