# Atomic entrances, rigidity and recovery

## The tower

We use action tables as in *Two returns with a common image on all parameters from the entrance*. Two changes are important: continuity is imposed on **whole transports**, and every level has a further split retraction.

Put $C=2^{\mathbb N}$. Take objects $n\in\mathbb N$ with arrows
$$h_{n,c}:n\longrightarrow n+1,\qquad j_{n,b}:n+1\longrightarrow n,\qquad j_{n,b}h_{n,c}=1_n$$
for $c\in C$ and $b=0,1$. Composition is right to left. Add an object $d$ with endomorphism group $(\mathbb Z,+)$ and exits $u_{n,k}:n\to d$. Precomposing an exit with any tower generator preserves its integer index, and postcomposing by $l$ adds $l$.

The entrance $Z$ has an arrow $w$ to level zero. Recursively, for each arrow $a:Z\to n$, its children to level $n+1$ are the ordinary composites $h_{n,c}a$ and new arrows $e_{a,c,i}$, $i\in\mathbb N$, subject to
$$j_{n,b}e_{a,c,i}=a.$$
All exits after an entrance arrow agree for each fixed index. There are no other generators or equations.

Indeed, tower arrows other than exits have unique forms consisting of a descending string followed by an ascending string, by cancellation of adjacent down-after-up pairs. Entrance arrows to the tower are precisely the nodes of the indicated tree: an up step takes the ordinary child and a down step takes the parent. These rules respect the tower equations and distinguish all the nodes. Exit composition is compatible with every reduction.

## Admission and comprehension

There is one individual, transported identically. Recursively in type, a relational table at an object has at each outgoing arrow an extension on the entire argument-tuple domain of its target. Its current extension is its identity row. Transport is restriction by composition: $(aX)_b=X_{ba}$. Equality is equality of whole tables. Use full tables at $d$.

At a tower object require, for every outgoing $a$ to a level $n$, that
$$c\longmapsto h_{n,c}aX$$
be locally constant as a map into the discrete set of whole raw tables. At $Z$ impose the same condition and also require, for every $a:Z\to n$ and $c\in C$,
$$e_{a,c,i}X=h_{n,c}aX\quad\text{for all sufficiently large }i.$$
No restriction is imposed on the current extension at $Z$. These definitions use raw tables before testing admission, so involve no recursion at the same type. They give admitted transports: the tower condition after restriction is an instance of the original condition, and exits have full domains.

For clarity, the usual rowwise interpretation of an abstract at $a$ evaluates its body at the target, with transported parameters and arbitrary arguments there. Consequently its transport is the abstract evaluated on the transported parameters, by associativity. Wherever the whole transports of the finite parameter list agree, these resulting whole tables agree, including at every continuation and every bound argument. This proves both admission conditions by structural induction, including abstracts using identity, modality and quantification over the full admitted domains at the target. Application is evaluation on the relevant tuple; the same composition rule gives substitution and the conversions. Necessarily coextensive abstracts agree at all rows, giving the H-equivalences of C. Constants can be interpreted by the individual and the full tables. In particular no support or continuity assumption on a single argument extension is needed.

We record some elementary row modifications. In a tower table one may prescribe a fixed extension on a fixed descending string followed by a fixed positive number of up steps whose indices range over a clopen rectangle, leaving all other rows empty. One may also prescribe a single pure descending row, including the identity, or a single exit row. These tables are admitted: in testing an up step, continuations starting with a down step cancel it, and the others either test membership of its index in a fixed clopen factor or are independent of that index. At $Z$ a single row at the identity, $w$, any extra child $e_{a,c,i}$, or an exit is likewise admissible. For an extra child, a comparison of two children of the same parent agrees on continuations starting down, and on purely ascending continuations the exceptional row can occur only at that extra child itself. Thus it affects at most one index of the relevant approximating sequence. The same observations apply to complements of these tables.

## Atoms and the modal verdicts

At a tower object an occupied row involving an up step cannot support an atom. For a fixed descending string, the whole transport along a finite ascending string is locally constant jointly in its indices: first hold the whole transport after the first step fixed on a neighborhood, then repeat. An occupied tuple therefore persists on a clopen rectangle. Splitting a factor of that rectangle gives two disjoint nonzero subentities by the row modifications above. The remaining atoms are precisely single tuples on single pure descending rows or exit rows. At their realizations they transport to current-only singletons: a nonempty continuation cannot return a pure descending string to itself, and the exit group acts freely. At $d$ the same claim follows from full tables and translation.

At $Z$ any occupied ordinary child forces occupancy at an extra child by eventual equality. Every nonzero table thus contains a single-tuple table at one of the allowed exceptional rows listed above. Each is an atom and a self-atom, since no nonidentity continuation fixes such an arrow. This proves local Self-Atomicity at all relational types, ordinary propositional Atomicity, and the boxed schema that atoms are self-atoms.

At level zero the only true propositional atom is the identity singleton. Its transport along $h_{0,c}$ is true at both $j_{0,0}$ and $j_{0,1}$, distinguished by an admitted single-row proposition. Hence it is not strong, and no other true proposition is strong since strength implies atomicity when true.

Every arrow from any object has continuations to every exit index of that object. Thus if a proposition is possibly necessary it holds at all those exits and is possible after every arrow. This proves necessary .2, including at $d$.

## Rigidity

We show at every object that a weakly rigid relation $F$ has at each arrow $a$ exactly the direct image of its current extension $S$ under tuple transport:
$$F_a=a[S].$$
Weak persistence gives the inclusion from right to left. Moreover weak inextensibility applied to the admitted tester $\lambda\bar x.\Box F\bar x$ gives persistence throughout the cone. We use also its direct consequence that any admitted tester necessarily accepting every current member bounds $F$ at every row.

At a tower object, suppose $y\notin a[S]$. For a pure descending arrow or an exit, omit just $y$ at that row from the full tester. For a descending string $v$ followed by an ascending string $H$ of positive length, take a fixed string of left inverses $J$ of the latter steps, so $JH'=1$ for all choices of the indices in $H'$. If $y=H'vx$ for some $x\in S$, then $vx=Jy$, and therefore $y=H'Jy$. If $Jy\notin v[S]$, no indices work. Otherwise $HJy\ne y$, and by local constancy of whole tuple transports this inequality holds throughout a clopen rectangle around the given indices. Omit $y$ throughout that rectangle on the specified string. In either case we obtain an admitted tester accepting every transported member but excluding $y$ at $a$. This proves the equality. At $d$ use the unrestricted single-row test.

At $Z$ the same single-row test gives equality at the identity, $w$, exits and every extra child. Now let $a:Z\to n$ be arbitrary and $y\in F_a$. Fix $c$. Persistence gives $h_{n,c}y\in F_{h_{n,c}a}$. For sufficiently large $i$ this extension equals $F_{e_{a,c,i}}$, which is exactly $e_{a,c,i}[S]$. Choose $x\in S$ with $e_{a,c,i}x=h_{n,c}y$. Applying either return gives $ax=y$. This proves equality even at ordinary children. It is here that the absence of a last tower level matters.

The direct-image equations persist under every restriction, since $(ba)[S]=b[a[S]]$. They imply both persistence and inextensibility there: every future member is the transport of a current member and hence passes any tester necessarily accepting those members. Thus $F$ is rigid. This proves necessary Tame Rigidity, not merely the local instance.

## Cardinal principles

At every object arbitrary current extensions are available, by current-only tables. There are infinitely many propositions, already from the distinct exit singletons. The predicate picking the standard Frege numeral denotations counted at $t$ at each target is admitted: its rows depend only on the target, so all the whole-table comparisons required for admission agree. It is an inductive test, since the numerals are closed terms and all their standard finite sizes are realized by current extensions. It excludes any other members of the inductively defined natural numbers. Each such numeral therefore has a current witness, proving necessary Potential Infinity at $t$.

For Mathematical Possibilism we use the singleton-individual ordinal calculation in *An actual S5 point with Rigid Comprehension and no necessary Transversal*. Its bound uses the three closed well-order thresholds on the empty and singleton individual fields: zero, successor and limits of rigid subcollections stay within those thresholds. The same inductive bound applies here: the individual field is identically singleton, the closed thresholds transport as closed terms, and rigid subcollections of them have exactly their transported members, by the direct-image argument above. The test for membership among the three closed thresholds is itself admitted by abstraction. Thus the inexact ordinal benchmark at $Z$ is finite.

At $Z$ every external subset and graph on current entities is an admitted current extension. If a carrier were infinite, a countably infinite subset $Y$ would strictly exceed the benchmark. Its strictly smaller subsets are finite, since all external injections are available. For each finite $A\subseteq Y$ choose $2^{|A|}$ elements of $Y$ and use the actual extension of a relation coding each subcollection of $A$ by its extension, assigning the same code to all coextensive predicates. This covers nonrigid predicates too. Hence $Y$ is power-closed, contradicting smallness. Every small complete Boolean algebra is therefore finite, with its ordinary Boolean order. For an algebra with $m$ atoms take the union of $m$ distinct exit singleton propositions. Its principal interval is exactly the powerset of those rows, with all subsets admitted. The usual representation by sets of atoms has an admitted current graph; the trivial algebra uses bottom. This works independently of the carrier type.

## Irrecoverability and strong atoms

We now work in C without the model assumptions. Write
$$S(p)=\exists x\,[\Diamond(p\land x)\land\Diamond(p\land\neg x)].$$
Not splitting is exactly deciding every proposition by entailment. A true atom does not split. Self-Atomicity at $t$ implies necessary existence of a true atom: otherwise a self-atom below the possible absence of a true atom contradicts that absence at its realization. Also every current atom is a self-atom, by applying Self-Atomicity below it.

Let $a$ be a current true atom. If $S(a)$ were possible, choose a self-atom $b\le S(a)$ and realize it. A splitting test $x$ there gives two possibilities $\Diamond(a\land x)$ and $\Diamond(a\land\neg x)$, both entailed there by the true atom $b$. Originally $a\le\Diamond b$. At a realization of $a\land x$, the true atom $a$ entails $x$, persistently excluding $a\land\neg x$. This makes $b$ impossible, a contradiction. Thus $a$ is strong.

Suppose now that failure of Strong Actuality is possible. Choose a self-atom $p$ below that failure and put $T=S(p)$. Wherever $p$ holds it is a true atom but not strong. Hence
$$p\le\Diamond T,\qquad p\le\neg T,\qquad p\le\neg a.$$
The last entailment uses the persistence of the strength of $a$.

At any realization of $T$ choose a local splitting test $x$ and let
$$U=\Diamond(p\land x)\land\Diamond(p\land\neg x).$$
At either indicated realization of $p$, the true atom $p$ entails the corresponding side of $x$, making $U$ permanently impossible. Moreover at least one of those two realizations makes $a$ impossible. Otherwise continue each to a realization of $a$. Originally $a\le\Diamond p$, since $p$ is possible. Consequently at the first continuation $\Diamond(p\land x)$ holds, whereas at the second it fails by the persistent entailment $p\le\neg x$. This splits $a$ at the site of the test, contrary to its strength.

Apply Irrecoverability to the original truth $P=a\lor T$. At a proposed witness satisfying $T$, use the truth $U$ there. Pass to one of the indicated $p$-realizations, where $P$ is false, and then to a realization of $T$, where $P$ is regained but $U$ remains impossible.

For the other case, $T$ is originally possible since $p$ is possible and entails $\Diamond T$. At a realization of $T$ take the side making $a$ impossible, then regain $T$ after that $p$-realization. This establishes the original truth
$$\Diamond(\neg P\land\Diamond(P\land\neg\Diamond a)).$$
The original true atom $a$ entails this truth. Thus every proposed witness satisfying $a$ violates the recovery requirement for $a$ itself. Both cases are impossible, proving necessary Strong Actuality. All splitting tests in this argument are chosen at their respective sites; no identification of different quantifier domains is required.
