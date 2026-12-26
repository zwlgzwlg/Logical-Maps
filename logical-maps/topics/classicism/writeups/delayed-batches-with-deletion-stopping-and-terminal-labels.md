# Delayed batches and weakly rigid power

We construct one action model in which Self-Atomicity at every relational type holds together with Weakly Rigid Power, both forms of Analytic Necessitism, and necessary .2, but necessary Strong Actuality fails.

The two useful features of the construction are different. A stopping map permits an arbitrary source arrow to be recovered from an isolated arrow by a retraction. Disjoint alphabets permit two source arrows to be recorded together, continuously in either argument. The first feature establishes exact images for weakly rigid relations; the second supplies the lifting needed for their powers.

## 1. The category

There is a source $O$, with no incoming arrows except its identity. The ordinary upper objects $B$ are the nonempty finite standard sets, with disjoint unions identified with standard sets by fixed bijections.

An ordinary upper arrow $f:B\to C$ assigns each letter of $B$ a letter of $C$, a deletion symbol $d$, or a stop symbol $s$. Extend it by fixing $d,s$, and compose these extended maps. In particular deletion and stopping are distinct and irreversible.

An arrow $a:O\to B$ is a sequence of finite ordered batches of letters of $B$, indexed by $\mathbb N$. Empty batches are allowed; no letter occurs twice anywhere in the sequence.

Postcomposition by $f$ acts as follows:

- At the first batch containing a letter mapped to $s$, discard that entire batch and all subsequent batches.
- In the preceding batches apply $f$, remove deletions, and retain only the first occurrence of each output letter, preserving the order and the original batch positions.

If no stop occurs, use the second rule throughout.

This is an action. In a composite $gf$, stopping occurs at the earlier of an $f$-stop and a batch containing an $f$-output on which $g$ stops. Suppressing repeated $f$-outputs cannot change the first such batch, since its first occurrence was retained. Before stopping, deletion and first-occurrence suppression in two stages give exactly the first surviving occurrences for the composite. The identity acts unchanged.

Add distinct objects $D_n$ for $n\in\mathbb N$, with exactly one arrow from every object to each $D_n$, and no arrows from them to ordinary objects or to $O$. Composition into these objects is forced.

## 2. Individuals, domains and interpretation

At $O$ take individuals $\mathbb N\sqcup\{*\}$. At $B$ take the disjoint union of $B\sqcup\{d,s\}$ and the finite set of histories over $B$, where a history is an ordered sequence of nonempty batches without repeated letters. The empty history is the distinguished blank. Ordinary arrows act on the first summand by the extended letter map and on histories by the batch rule, omitting empty batches in the resulting history.

A source arrow sends $n$ to the history through position $n$, and $*$ to the empty history. These actions compose: the history of the transformed sequence through $n$ is precisely the transformed history through $n$. The actions distinguish parallel arrows, since consecutive histories recover the batches and the letter summand records the ordinary maps. At each $D_n$ take one individual, with the unique possible actions.

Use the ideally full action interpretation of *Classicism*, Appendix D, with finite pins. At $A$ an entity $F$ of relational type $\bar\sigma t$ assigns to each $h:A\to B$ a set $F_h$ of tuples from the indicated domains at $B$. For propositions use the empty tuple. Admit exactly those assignments for which some finite set of individuals at $A$ pins the assignment: arrows to the same codomain agreeing there have equal assigned extensions. Transport is
$$ (h\cdot F)_k=F_{kh}. $$
The image of a pin pins the transport. Every upper object has finite individual domain distinguishing parallel arrows, so every upper intension is admitted. At every object every set of local tuples is available as a current extension, by assigning it throughout the identity's codomain and empty extensions at other codomains.

For the interpretation of terms, use literal identity in the local domains, application with transported arguments, and necessity over all outgoing arrows. Entailment is inclusion at every arrow. For abstraction, arrows agreeing on pins of its parameters transport those parameters identically: for relational parameters postcompose the two arrows by each further arrow. The body is therefore evaluated with identical parameters and the same domains of bound variables at the common codomain. Its extensions agree, including when the body contains higher quantifiers or modalities. Application likewise uses the union of the pins of its operands. Associativity gives compatibility with transport and the abstraction equations. Thus the finite-pin restriction is closed under the required term formation, without requiring a common pin for an infinite collection of witnesses.

Interpret individual constants by the distinguished blanks and relational constants by bottom. These interpretations commute with every transport.

## 3. Self-atoms and actuality

Call an arrow out of $O$ good if it is the identity, goes to a terminal label, or displays every letter of its ordinary target. Each good arrow is isolated by a finite pin: in the ordinary case read the histories through its last nonempty batch. No further letter can occur. Each has trivial stabilizer. Indeed, preserving a full display requires fixing every letter in its displayed position, with neither stopping nor deletion.

Good arrows are dense in the pin sense: given an arrow and a finite pin, append all missing letters in a batch beyond the pin and all existing nonempty batches. This preserves the required histories.

If $X$ is nonbottom at $O$, choose $b\in X_h$ and then a good $a$ agreeing with $h$ on a pin of $X$, with the same codomain. The intension $Q$ supported just at $a$ with extension $\{b\}$ is admitted, is an atom by inclusion minimality, and entails $X$. Its only instantiation arrow is $a$, and $a\cdot Q$ is supported just at the identity by triviality of the stabilizer. It is an atom there as well. This proves Self-Atomicity, including the propositional instance. Applying the argument to an atom $X$ gives $Q=X$, proving that all local atoms are self-atoms.

Every two arrows with common source have equal composites to $D_0$. A proposition necessary along the first arrow is therefore possible along the second. This proves .2 at every object.

The proposition supported at $1_O$ is a true strong atom, since its other transports are bottom. But let $i:B\to C$ include an ordinary alphabet in one with an additional letter. There are distinct retractions $r,u:C\to B$, sending the additional letter respectively to $d,s$. For every true $p$ at $B$, the proposition $i\cdot p$ is true at both $r$ and $u$. The admitted proposition supported just at $r$ separates them. Hence $B$ has no true strong atom, refuting necessary Strong Actuality at $O$.

Also the atom at $B$ supported just at $i$ is not a self-atom: its transport along $i$ holds at both $1_C$ and $ir$, and upper intensions are unrestricted. Thus the necessary form of Atoms Are Self-Atoms fails.

## 4. Exact images

We use the weak rigidity criterion in *Paired-individuals two-object models: Barcan, rigidity and comprehension*. Write $E=F_1$ and $hE=\{h\cdot x:x\in E\}$, using tuples when appropriate. Weak persistence requires $hE\subseteq F_h$. Weak inextensibility requires $F\le Z$ for every admitted $Z$ satisfying $hE\subseteq Z_h$ throughout.

Exact images $F_h=hE$ suffice for weak rigidity, and are preserved under transport. At upper objects they are necessary too, by testing with the unrestricted exact-image intension. At an isolated source arrow $a$ they are necessary by testing with the intension assigning $aE$ at $a$ and universal extensions elsewhere.

Weak rigidity also implies persistence: the admitted test $Z=\lambda x.\Box Fx$ contains all transported members of $E$ by weak persistence, so $F\le Z$. In particular $kF_h\subseteq F_{kh}$.

**Lemma.** Every weakly rigid relation at $O$ has exact images at every arrow.

Only an ordinary target $B$ needs consideration. Given $h:O\to B$, enlarge $B$ by one fresh letter to $C$, with inclusion $l:B\to C$. Let $k:C\to B$ fix the old letters and send the fresh letter to $s$, so $kl=1_B$.

Choose a pin of $F$ and extend $lh$ to a full display $v:O\to C$ by appending all missing letters, including the fresh letter, in **one batch** beyond that pin and all existing batches. Then $F_v=F_{lh}$, and $kv=h$ because the entire appended batch is stopped. Since $v$ is isolated, $F_v=vE$. Persistence now gives
$$ F_h=klF_h\subseteq kF_{lh}=kF_v=kvE=hE. $$
The reverse inclusion is weak persistence. This uses no unrestricted image test at the source. $\square$

## 5. Lifting and Weakly Rigid Power

Let $F$ be weakly rigid at $O$ with extension $E$. For any nonidentity arrow $a:O\to B$ and any subset $L\subseteq aE$, put
$$ E' = \{x\in E:a\cdot x\in L\}. $$
We claim that the exact-image assignment $Y_h=hE'$ is admitted.
At the identity only the lifting of an already admitted weakly rigid
subrelation is needed below.

If $B$ is a terminal label, then for every ordinary $h:O\to C$, writing $j:C\to B$ for the unique arrow, we have
$$ hE'=\{z\in F_h:j\cdot z\in L\}. $$
This is pinned by a pin of $F$.

Suppose instead that $B$ is ordinary. For ordinary $h:O\to C$, form $b:O\to B\sqcup C$ by concatenating the $a$-batch and the $h$-batch at each position in their disjoint alphabets. The two projections $p,q$ delete the other summand, so $pb=a$ and $qb=h$. Exactness gives
$$ hE'=q\{z\in F_b:p\cdot z\in L\}. $$
Indeed $F_b=bE$, and both projections act on the same transported tuple. For fixed $a$, histories of $b$ through any given position are determined by the histories of $h$ through that position together with their batch times. Consequently an initial segment containing a pin of $F$ pins the displayed assignment, uniformly over ordinary codomains. Arrows into terminal labels and the identity are unique to their codomains, imposing no further condition. This proves admissibility. In particular $Y$ is weakly rigid, $Y\le F$, and $Y_a=L$.

Now form the admitted property
$$ R=\lambda X.\operatorname{WeaklyRigid}(X)\land X\le F. $$
Every actual instance has exact images by the lemma, so every transport remains weakly rigid and below the corresponding transport of $F$. Thus $aR_1\subseteq R_a$.

Conversely, for nonidentity $a$ take $X\in R_a$. Its upper-object current extension $L$ is a subset of $F_a=aE$. The lifting just proved gives $Y\in R_1$ with $Y_a=L$. Both $a\cdot Y$ and $X$ have exact images from this same extension, so they are literally identical. Hence $R_a=aR_1$, also trivially at the identity. Exact images prove the required weak rigidity of $R$ at every relational type.

## 6. Analysis and represented powers

For every relational type $\sigma$ and $A\subseteq\mathbb N$, define $y_A^B$ at each object $B$ by universal extensions precisely at arrows into $D_n$ for $n\in A$, and empty extensions elsewhere. These are empty-pin intensions, with $h\cdot y_A^B=y_A^{\operatorname{cod}(h)}$. They are pairwise distinct at every object because every terminal label is reachable and all tuple domains are nonempty.

Use these codes as reals, the singleton codes as numbers, and $y_{\{0\}}$ as zero. Assign the number and real predicates, successor, and membership their prescribed extensions at each codomain, with successor indexed by $n\mapsto n+1$ and membership by $n\in A$. These assignments have empty pins and exact images throughout, including after every transport. They are rigid, and their instances remain distinct. At each object ordinary induction proves the leastness condition for the numbers; every property of the numbers determines a subset of $\mathbb N$ represented by its code. Extensionality and the successor conditions follow immediately from the indices.

For every $m\ge1$ and $T\subseteq\mathcal P(\mathbb N)^m$, assign at each codomain exactly the tuples of codes indexed by $T$. These relations, and the property comprising all of them at each codomain, have empty pins and exact images throughout. Every relation agrees on the codes with the relation indexed by its current trace. This establishes the represented powers simultaneously for every finite bound.

At type $e$ all individual domains are at most countable. Every local subset is available as a current extension, so a real structure would require continuum many individuals by its induction and fullness conditions. The antecedent is therefore impossible at this type. Both analysis schemas follow.

## 7. Limits of the construction

For an ordinary singleton alphabet let $p_n$ at $O$ hold exactly at arrows to that alphabet displaying its letter at position $n$. These propositions are finitely pinned. The set $E=\{p_n:n\in\mathbb N\}$ is an available current extension. At the blank arrow to the singleton all its members transport to bottom, whereas at an arbitrarily late full display one transports to a nonbottom proposition. Thus the assignment $h\mapsto hE$ has no finite pin. By the lemma no weakly rigid property has extension $E$, refuting both forms of Weak Rigid Comprehension.

Finally a functional graph on propositions can assign top to the identity-supported proposition and bottom to every other proposition, since its current extension is unrestricted. An operation representing it would have to preserve these output identities under transport. But along an arrow to a terminal label the identity-supported proposition and bottom become identical, whereas top and bottom remain distinct. Thus Plenitude fails as well.
