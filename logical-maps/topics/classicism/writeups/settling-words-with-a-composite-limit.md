# Composite limits and the local character of tame rigidity

## Action semantics

Write products in reverse chronological order. Individuals are singletons. At each object, a relation of type $\bar\sigma t$ is an admitted profile $X$ assigning to every outgoing arrow $h$ an extension $X_h$ on the entire tuple domain at its destination. For propositions use the empty tuple. Transport is $(hX)_k=X_{kh}$, applied componentwise to tuples. The domains are defined by induction on types. All profile restrictions below concern extensions, not invariance under transport.

Here are the semantic checks used throughout. The restrictions are preserved by precomposition. Wherever convergence is required, it means eventual equality of **whole transports**, not just current extensions. Thus finitely many parameters simultaneously agree in transport eventually. A lambda matrix evaluated with those transported parameters has the same extension on all target arguments, including arguments not in the image of the starting domains; the same holds at every continuation. This proves the convergence condition for abstraction. The additional conditions of settlement and finite coordinate dependence are checked below. Application takes the indicated extension slice, and composition gives substitution and the modal clauses, with quantifiers ranging over the entire current domains. These interpretations give the lambda conversions. Arbitrary current extensions are available by taking constant extensions by destination. In particular current singleton tests separate distinct entities, so equality is literal identity. Agreement of matrices at every observation on every target tuple gives identical abstracts. These are separated action interpretations of C.

We use the following extension form of the rigidity tests. Weak persistence of $F$ requires $h[F_1]\subseteq F_h$ for every $h$. Weak inextensibility requires $F_h\subseteq H_h$ for every admitted tester $H$ satisfying $j[F_1]\subseteq H_j$ at all $j$. Rigidity requires the weak tests also after every transport. Thus exact images everywhere suffice for the weak tests. At an observation where arbitrary single-tuple deletions from top are admitted, the weak tests force exact images there. This last inference uses only the tester deleting the particular missing tuple at that observation.

## Settling words

Take one object and the free monoid on $a,d,c_n$ ($n\in\mathbb N$) and an additional set of letters. Impose, for all words $u,v$,

$$ (u c_n v)X=(u a d v)X\quad\text{eventually in }n. \tag{1} $$

Also require that along every infinite sequence of successive letters some finite initial journey reaches a cone on which the extension is constant. A cone at $h$ consists of all $kh$. Both conditions survive transport. On a constant cone all further transports of the profile coincide; finitely many parameters therefore settle together along each path, which proves settlement for lambda profiles. The condition is on each parameter separately, not a common bound on all quantified entities.

Call a word isolated if it contains no $ad$. A singleton extension at just one isolated word and one tuple is admitted: a replacement in (1) introduces a letter $c_n$ which persists under further prefixing, and the singleton settles. Every observation can be replaced by an isolated one preserving any prescribed finite list of transports, by replacing occurrences of $ad$ successively using (1). Hence every nonbottom relation contains such a singleton. Under right translation the singleton has at most one supporting word, itself isolated, by free cancellation and factorization. The transported profile is bottom or a singleton and consequently decides every relation or its complement in the entailment order. This proves necessary Strong Atomicity at every relational type.

The [settlement and first-letter argument](settling-words-glued-constants.html)
gives necessary Grz and Logical Necessity. Take the extra letters as
the witness sectors. Their initial position on the right is unchanged
by (1), and inside each sector (1) holds by the choice of the table.

Write $0$ for the bottom proposition, $\delta_w$ for the scalar singleton at an isolated word, and $S=\{0\}\cup\{\delta_{c_n}:n\in\mathbb N\}$. Define a property of propositions by

$$ F_1=S,\qquad F_{c_n}=F_{ad}=\{0,\delta_1\},\qquad F_h=\{0\}\text{ otherwise}. $$

These prescriptions satisfy (1), including all continuations, and settle. They contain the images of $S$ everywhere and are exactly those images except at $ad$. Any admitted tester containing the images must accept $\delta_1$ at $ad$ by (1). Thus $F$ is weakly rigid. At $d$ its extension is just $\{0\}$, but at the subsequent $a$ it includes $\delta_1$. The constant tester $\{0\}$ refutes weak inextensibility there. This disproves both rigidity principles.

## Atomless variant

Use the same free monoid, without needing additional letters, times $G=\{0,1\}^{\mathbb N}$ under coordinatewise addition modulo two. Drop settlement, retain (1) at each group component, and require each profile to depend on only finitely many group coordinates, uniformly over words. Translation preserves this restriction, and the union of the parameter coordinate sets controls the entire lambda profile, since agreement on those coordinates gives equal parameter transports. The preceding $F$ construction works unchanged with all scalar singletons replaced by their word cylinders, independently of the group component. In particular the extra value at $ad$ is still forced at each component.

A nonempty scalar extension splits into two nonempty admitted parts on a fresh coordinate. The proposition supported on the empty-word group is true and entails the possibility of every current truth: each of its observations has an inverse. Both arguments apply at the sole object, proving necessary Atomlessness and necessary Vicinity.

## Convergent entrances

We now distinguish a root $R$ and an object $C$. At $C$ use the monoid $M$ on $a,d,c_n,b_n,r_n$ with just the reductions $ab_n=a$. Normalization deletes the indicated $b$ letters; it is unique, since the terminating rules have no overlapping redexes. Use (1) in this monoid, without settlement. Isolated normal words are again those without $ad$. Multiplication on the right by each generator is injective: for $b_n$ it leaves words ending in $a$ unchanged and appends $b_n$ to all others, with disjoint outputs. Thus right multiplication is injective. A normal occurrence of $ad$ persists under multiplication on either side. In particular a factor of an isolated product is isolated. Singleton profiles at isolated words satisfy (1), since an inserted $c_n$ cannot be erased. Successive replacements give density as before.

The only root endomorphism is its identity, and there are no arrows back from $C$. Construct the left $M$-set $E$ of entrances $R\to C$ in stages. Start with a free generator $z_0$. For every isolated entrance $y$ with $ay$ nonisolated, once only, attach generators $z_{y,n}$ and $z_{y,\infty}$ with the sole new identifications

$$ r_n z_{y,n}=b_n y. \tag{2} $$

At each stage process all eligible entrances not yet processed, and take the countable union. Normal entrances are $wz$ with $w$ normal and no applicable terminal reduction (2). An entrance is isolated precisely when $w$ is isolated and $z$ is not an infinity generator. These conventions are recursive on the stages. Indeed a new copy for $z_{y,n}$ is free except that the words ending in $r_n$ are mapped into the old set by $v r_n\mapsto v b_n y$. This subset is closed under left multiplication, and the map is equivariant. This describes the attachment as a left action without any further identifications of old elements. Nonisolated entrances remain nonisolated under left multiplication: infinity generators have no reduction, and an existing $ad$ survives even when a terminal $r_n$ is removed.

At $R$ take arbitrary identity extensions and require the restriction along every entrance to be an admitted $C$ profile. Require also

$$ z_{y,n}X=z_{y,\infty}X\quad\text{eventually}. \tag{3} $$

These are whole-transport conditions, giving transport and lambda closure by the initial argument. Every entrance can be approximated with the same transports of finitely many profiles by an isolated entrance: replace an infinity generator using (3), avoiding any terminal reduction, and replace occurrences of $ad$ using (1).

We verify carefully that isolated entrance singletons are admitted and strong. For each entrance $x$, the map $k\mapsto kx$ has at most one preimage of any isolated output, and that preimage is isolated. For generators this follows by induction on attachment: on the new free part it is immediate, while on the reduced part it follows from the old assertion at $y$ and injectivity of $v\mapsto vb_n$. Outputs of the two parts are disjoint. For a general $x=wz$ use right cancellation in $M$ and the factor property. Consequently the restriction of an isolated singleton along an entrance is bottom or an isolated singleton at $C$. For (3), a fixed isolated output can occur in the new free part for at most one $n$ of the family. In the reduced part it would have to equal $v b_n y$. Here $v$ cannot end in $a$, since $ay$ is nonisolated. Thus $v b_n$ ends in $b_n$, and uniqueness of the preimage at $y$ permits at most one $n$. No isolated output occurs through the infinity generator. This proves (3). Root identity singletons are also admitted. Density now supplies a singleton below every nonbottom relation at both objects, and the preimage check proves the strong-atom test at every type, including after every transport.

Let $F$ be weakly rigid at $R$. At isolated entrances $x$ we have $F_x=x[F_1]$ by the single-deletion testers. Therefore for any generator $g$ with $x,gx$ isolated,

$$ F_{gx}=g[F_x]. \tag{4} $$

The only generator that can turn an isolated entrance into a nonisolated one is $a$: a terminal reduction by $r_n$ gives $b_n y$, isolated by construction. Suppose then that $x=y$ is isolated but $ay$ is not. By (3) choose distinct sufficiently large $n,j$ so that the whole transports of $F$ along $z_{y,n},z_{y,j}$ coincide. The entrances $z_{y,j},r_n z_{y,j},a r_n z_{y,j}$ are isolated. Thus

$$ F_{ay}=F_{a r_n z_{y,n}}=F_{a r_n z_{y,j}}=a[F_{r_n z_{y,j}}]=a[F_{b_n y}]=a b_n[F_y]=a[F_y]. $$

Here (2), $ab_n=a$, and exactness at the isolated entrances justify the equalities. This proves (4) for every isolated $x$. Approximation preserving the whole transport of $F$ extends it to every entrance. Iterating gives exact images along every continuation from every entrance. Together with the initial weak tests this proves Tame Rigidity at $R$ for arbitrary relation types.

Finally at $C$ put $S=\{0\}\cup\{\delta_k:k\text{ isolated}\}$. Define $F_h$ to contain $0$ and all $\delta_k$ for isolated $k$, except that when the normal word $h$ begins with a possibly empty string of $b$ letters followed by $d$, omit the $k$ ending in $a$. This condition on the beginning of a word is unchanged by replacing $ad$ by $c_n$ in any context, even after further prefixing and normalization: both replacement blocks begin with a non-$b$ letter other than $d$, and neither ends in $a$. Thus (1) holds. For isolated $h$ the prescription is exactly $h[S]$: the only new forbidden adjacency in $kh$ arises when a final $a$ of $k$ erases the initial $b$ letters of $h$ and meets $d$. For nonisolated $h$ the image is just $\{0\}$. Hence weak persistence holds, and density together with (1) forces any admitted tester containing the images to contain all of $F$. Yet $F_d$ omits $\delta_a$, so $a[F_d]$ omits $\delta_1$, which belongs to $F_{ad}$. A single deletion at the isolated observation $a$ refutes weak inextensibility of $dF$. Tame Rigidity therefore fails at the accessible object $C$, while holding at the root. This proves the asserted failure of necessary Tame Rigidity.
