# A cover by isolated observations of a settling component

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.

Both versions satisfy Strong Atomicity at every relational type, necessary Grz, Second-Order Analytic Necessitism, Arithmetic Necessitism, Modal Well-Ordering and necessary Inextensible Comprehension. Nevertheless Atomicity and BF at $t$ each fail at an accessible site. The first version has Barcan locally at every type and the second refutes even local BF at $t$.

## Sequence covers

The [periodic entrance](sequence-cover-of-periodic-integer-entrance.html) and [pair and fork](sequence-covers-of-a-pair-and-a-fork.html) freely copy an old observation. The same construction allows the observation to vary with the index, the copies to be related by an action, and paths to return to the source.

Write $kh$ for $h$ followed by $k$. For each family of parallel observations $b_n,a_n$ require
$$
 b_n h X = a_n h X\qquad\text{for all sufficiently large }n
$$
at every prescribed history $h$ reaching their source. Here $X$ is one entity. Equality is of **whole target values**. In a free cover $a_n$ is a fixed old projection following the first entrance. In the model below $a_n$ samples a locally constant family. In a returning fan we impose the rule after every history, so precomposing a table preserves the rule.

**Closure.** Once the target clauses for terms commute with transport, this rule is preserved by term formation. For fixed $h$ take the union of the exceptional sets of the finitely many parameters, including names. The resulting assignments agree even at every continuation. Thus an abstraction agrees on all local tuples, including fresh arguments. No common bound for the exceptions of those arguments is needed.

**Isolating a row.** Suppose a limit step $a$ in a path can be replaced by $b_n$ without changing the transported value up to and including that step. It suffices that $a_n h X=a h X$ for arbitrarily late $n$. The remaining path then gives exactly the old row. If each replacement reduces the number of limit steps, every occupied row can be reproduced on a path $w$ with none. To obtain Strong Atomicity check two facts for these paths.

* A single tuple in that one row, empty elsewhere, is admitted.
* For each prefix $h$ there is at most one arrow $k$ with $kh=w$.

Indeed every transport of the singleton has at most one occupied row and one tuple there. It therefore entails any given relation or its complement. For independent copies with symmetries one can instead install a strong atom of the target in a single free coordinate. The coordinate order gives an atom at the root, and further images are bottom or images of that target atom.

**Barcan.** For a tester missing a tuple at a limit, apply replacement to the tester itself. If at the resulting observation every argument lifts, an original tuple already fails somewhere. This proves Barcan when it covers every possible miss. The singleton check alone does not give this lifting, as the gap version shows.

## The settling component

Here the comparison values are constant sequences, although the target also admits nonconstant ones.

## Sites and profiles

Use the same individual domain $D$ of cardinality continuum throughout and identity individual transport. Relation types are constructed by induction. Each displayed extension at a site is a set of tuples from the whole local argument domains already constructed there. At $t$ it is a bit.

* The site $K$ has additive time $\mathbb N$. A relation there is any sequence of extensions which is eventually constant as a sequence of **whole sets**. The first gives its actual extension. Transport to time $n$ is the suffix beginning at $n$. Write $\widehat E$ for a constant sequence.
* Let $M$ be a Cantor space with an additional isolated point $*$. Choose a sequence $(d_n)$ that meets every nonempty open set infinitely often. A relation at $S$ has an arbitrary actual extension and a locally constant family $f$ of $K$ extensions indexed by $M$ (discrete codomain). Each $d\in M$ gives an arrow to $K$ with image $\widehat{f(d)}$. The whole family has finite range by compactness.
* A relation at the designated root $R$ has an arbitrary actual extension, a whole $S$ value $X$, and a sequence of whole $K$ values $Y_n$ such that
\[
 Y_n=\widehat{f_X(d_n)}
 \quad\text{except at finitely many }n.
\]
Use the corresponding arrows to $S$ and separately to $K$ at every $n$. Include postcomposites and identities. For example, following the $n$th arrow to $K$ by a shift takes the suffix of the actual sequence $Y_n$, even at exceptional $n$.
* In the **gap version** add a site $A$ with an arbitrary actual extension and a single unrestricted $K$ value as the exit. Add an arrow $R\to A$ and require for root values that the indicated $A$ exit be a constant $\widehat B$. Add to the root data another sequence of whole $K$ values $Z_n$, with arrows to them, requiring $Z_n=\widehat B$ except at finitely many $n$. The $A$ actual extension and $B$ are arbitrary, independently of the $S$ data.

Take uniform names, for example one fixed individual and top relations. At $K$ assign to a term the extension obtained by the ordinary current clauses on each shifted assignment. After the finite list of parameters stabilizes under suffixes, all the computations agree, including on entire extensions of abstractions. On constant parameters the term likewise has constant value. At $S$ this makes all the $K$ images constant with the required locally constant dependence, by a common finite clopen partition for the parameters. At $R$ use the same construction with whole $S$ and $K$ terms. The sequence rule above applies at both sets of $K$ observations. The $A$ entrance in the gap version is handled in the same way. Thus terms, including application and abstraction on all local bound arguments, are admitted and commute with transport. Substitution, beta and eta follow rowwise. Current extensions are unrestricted and singleton predicates separate distinct objects. Distinct entities differ on an observed extension. The usual local classical clauses give H and H-equivalences at every observed assignment give Logical Equivalence, proving C.

## Strong Atomicity at the root

The rows to isolate are the actual rows at $R,S$ and, when present, $A$, and each time in each separate $Y_n$ or $Z_n$. Singletons there are allowed by current freedom or one finite exception. A remainder is unique because the separate entrances are independent and the remaining time is determined by subtraction. For an occupied row via $S$, local constancy gives the same whole $K$ value at arbitrarily late $d_n$. Via $A$ the comparison value is always $\widehat B$. Thus the sequence-cover argument gives Strong Atomicity throughout the root types.

At $S$ the scalar with only the $*$ bit true is an atom. At the corresponding entrance to $K$ it becomes the top sequence, which is currently true and not an atom. Thus this atom is not a self-atom. The nonzero scalar supported on the Cantor component has no atom below, since every nonempty clopen subset there splits. This gives the two required failures at the same $S$.

## Barcan

At $S$ use the tester on scalars with full current extension and at every $K$ entrance the constant extension consisting of the constant scalar sequences. Every $S$ scalar necessarily passes, whereas the universal fails at $K$ on nonconstant scalars.

At $R$ in the first version, every value at $S$ lifts. Every value at $K$ lifts at any separately specified $n$ and any fixed subsequent time, by prescribing the desired suffix and using the finite exception permission. For the composite via $S$ at $d\in M$, a tester has a whole $K$ image constant on some neighborhood of $d$. Pick an exact observation at $d_n$ in that neighborhood outside its finitely many exceptions. There the same tester has the same entire image and every local argument lifts. These facts prove BF at all types by testing the universal on every observation.

At $R$ in the gap version use the tester with full extensions everywhere except at the $A$ actual extension. There accept just the $A$ scalars whose exit value is constant. This tester is allowed because its own $A$ exit is full and constant. Each original scalar necessarily passes and the universal fails at $A$.

## Remaining signs

Every proposition along a path has only finitely many alternations. There are at most two site changes before entering $K$, and there the sequence settles. In particular from any true occurrence some true occurrence can be reached without a further loss and regain. Otherwise iterating the loss and regain gives an infinite alternation. This gives Grz at every site. The root fails .2, by two separate exact $K$ entrances with all-one and all-zero sequences. Countable Boolean Completeness at $t$ fails by the singletons at even times in one exact $K$ coordinate. Any upper bound there must include a tail and can lose one unneeded odd time by another finite exception.

Use one well-order on each type at each site, identically across all $K$ images and times. This gives Modal Well-Ordering. Any current relation at any site has a spelling supported just at the identity observation, using at $K$ the current entry with the empty sequence thereafter. Such a spelling is weakly inextensible and becomes bottom at every proper continuation. Hence Inextensible Comprehension holds throughout.

Every site has full current extensions, so numbers are standard, Peano relations on numbers have their ordinary second-order interpretation, and real structures have all the ordinary finite-arity relations on numbers and reals. All types are infinite. The fixed finite cardinalities of any type transport to the corresponding cardinalities at every observation by their pure finite definitions. They exhaust each local number field by ordinary finiteness and the available standard inductive set. Thus at every site the actual instances of the number property project exactly onto the number property throughout. Equality of each such image with its target extension gives persistence and weak inextensibility (test at each observation using a preimage). Applying this at all sites proves Arithmetic Necessitism.

For Second-Order Analytic Necessitism at $t$ the antecedent fails. The scalar domains are countable. At $K$ use eventual constancy. At $S$ there are countably many clopen sets, since each is a finite union of basic clopens. The added exit of $A$ still gives only countably many possibilities. At $R$ the sequences are determined up to finitely many exceptions by those countable data. A real number structure here requires continuum many literal reals by full current extensions.

For each other type take continuum many distinct codes coherently at all sites. At $e$ use individuals. At a positive-arity relation type there are continuum many possible extensions at $K$ because the tuple set is infinite. Use distinct constant profiles there. Use those profiles in every exit and exact coordinate at the other sites, with any fixed current extension there. This gives one copy of each code at each site, carried always to the corresponding copy. Use these codes for the numbers and reals. Spell their fields, successor, membership, and every desired finite-arity relation by the extension on these codes at each site, with no other tuples. Use those same assignments at all $K$ times, and the indicated entire profiles at the earlier sites. The prescriptions are admissible by constancy. A collection of all the chosen relation spellings of any fixed arity is represented in exactly the same way. All these relations, including the properties of the selected spellings, project precisely onto their target extensions at every observation, hence are rigid by the preceding projection argument. The codes stay distinct, and any local relation restricts on them to one of the represented relations. This supplies all represented powers and finishes the proof.
