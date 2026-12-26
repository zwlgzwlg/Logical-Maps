# Integer stages with blocks of new markers

Logical Necessity and necessary Rigid Power can hold while Tame Rigidity fails. In this model a rigid relation has a single set of coordinates that pins every tuple in its actual extension. The resulting uniformity gives exact rigid representatives for arbitrary subsets of a rigid bound. A weakly rigid relation need not have that uniformity.

## Pins in the single pool

Use the [one-pool version of the injective integer stages](injective-integer-stages.html), including its common proof of the modal and Boolean results and of the failures on entry. The individuals at $n$ are $O\sqcup M_n$, with $|O|=\kappa^+$ and $M_n=\{i\in\mathbb Z:i\le n\}\times\kappa$. Each pin has size at most $\kappa$. Include all of $M_n$ when using a pin to distinguish kinds.

An arrow pin gives a group support, a set whose pointwise stabilizer fixes the tuple in question. The [two-support calculation](injective-integer-stages.html#atomicity-transversal-and-intensional-choice) applies equally to tuples and to extensions. In particular the intersection of two group supports on the ordinary pool is a support.

Conversely, suppose $x$ is fixed by the pointwise stabilizer of $N\supseteq M_n$. Then $N$ is an arrow pin for $x$. To see this at a relation type, let $S$ be any existing arrow pin. For arrows $f,f'$ agreeing on $N$ with the same target and word, use their common kind representative $d$. Choose target symmetries $g,g'$ matching $gd,g'd$ to $f,f'$ on $N\cup S$. Then $g^{-1}g'$ fixes $dN$. The image of $d$ consists of the whole ordinary pool and some fixed markers, so it is invariant under every target symmetry. Conjugating $g^{-1}g'$ along $d$ on this image yields a source symmetry fixing $N$, in particular fixing every source marker. Thus $(g^{-1}g')x_d=x_d$ by equivariance, pinning and the assumed fixity of $x$. It follows that $x_f=x_{f'}$. This establishes the extension pin and hence equality of whole transports. At individual type the same assertion is immediate: an ordinary individual fixed by the stabilizer of $N$ belongs to $N$, while all markers already belong to $N$. The result applies componentwise to tuples.

## A common pin for every member of a rigid relation

Let $F$ be rigid at $n$, let $E$ be its actual tuple set and let $N$ be an arrow pin for $F$ containing $M_n$. Write $B=M_{n+1}\setminus M_n$ and let $b:n\to n+1$ be the inclusion with empty word.

Apply the [missing-marker lemma](one-new-individual-upper-point.html#missing-marker-lemma) to tuples via their pins. At arrows into $n+1$ take a first tester requiring a pin disjoint from $B$, full elsewhere. It is empty-pinned and equivariant since target symmetries fix $B$. Every source tuple passes, since any transported pin avoids the fresh markers. At $n+1$ take the $B$-pinned equivariant tester requiring at each $k$ a pin disjoint from $k[B]$. Injectivity carries disjoint pins to disjoint pins, so this accepts all tuples allowed on entry. Thus for every return $c:n+1\to n$, each tuple in $F_{cb}$ admits a pin disjoint from $c[B]$.

Fix $x\in E$ and one of its pins $S$. The set $S\setminus N$ consists entirely of ordinary points, at most $\kappa$ of them. Choose $c$ preserving every old marker and fixing the ordinary points of $N$. Use the $\kappa$ fresh markers to cover $S\setminus N$ by their ordinary images, filling any remaining such images with distinct points outside $N$. Map the remaining ordinary inputs injectively into the untouched ordinary reserve. Then $cb$ agrees with the identity on $N$, and hence $F_{cb}=E$. The second tester gives $x$ another pin $T$ disjoint from $S\setminus N$. The group-support intersection lemma shows that $x$ is fixed by the stabilizer of $N$, since $S\cap T\subseteq N$. The converse pin lemma makes $N$ an arrow pin for $x$. The same $N$ thus pins every tuple in $E$.

## Necessary Rigid Power

For any external $U\subseteq E$, take the extensions
$$
 H_U(f)=f[U].
$$
They are equivariant, and the common pin $N$ pins them because it controls the whole transports of all members of $U$. This gives an admitted relation. Its extensions are exact images both now and after every transport, so it is rigid. At $U=E$, rigid coextension yields $F=H_E$.

Given a future weakly rigid $Z\le hF$, let $U=E\cap h^{-1}[Z_1]$. By exactness $h[U]=Z_1$. The relation $hH_U$ is rigid and has that same actual extension, so $Z=hH_U$ by weak persistence and weak inextensibility in the two directions. Every target rigid subrelation of $hF$ is therefore exactly the transport of a rigid source subrelation. Conversely these transports are rigid subrelations, by persistence of both defining conditions. The rigid power predicate for $F$ consequently has exact images along all source arrows, and these identities are hereditary by composition. It is rigid. This proves Rigid Power at every stage, for all finite arities including the empty tuple.

Independent review of the original construction covered the two successive tests, uniform pin reduction, exact powers and modal separation. The extension of the selection argument to the full block reuses the same pool of probes.
