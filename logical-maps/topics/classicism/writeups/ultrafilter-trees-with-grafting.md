# Ultrafilter columns and the canonical numbers

Two kinds of one-site construction separate arithmetic necessitism from, respectively, necessary Barcan with signature constancy and scalar Boolean completeness with Logical Necessity. The common device is to allow a different finite cardinality to be omitted in each of a family of ultrafilter columns. Agreement of whole extensions, rather than agreement separately at each fixed argument, makes the omission visible.

These are the local tables of the [front construction](iterated-ultrafilter-fronts.html#path-equations-and-labelled-branching), with either unrestricted branching or one of two equations for paths with markers. Here is a direct verification on those tables.

Fix a nonprincipal ultrafilter $U$ on $\omega$. All constructions are in ZFC.

## Tables and the interpretation of C

We give the common interpretation first. Each construction specifies a monoid $M$ with identity $1$ and a filter of large subsets of $M$, every large set containing $1$. Individuals form a singleton, with trivial shifts. Recursively, at a relational type $\tau$ let $A_\tau$ be the product of the already constructed argument domains, with the empty product for $t$. A raw table is an arbitrary function

$$P:M\longrightarrow\mathcal P(A_\tau).$$

Identify two tables when the set of words at which their **whole extensions** agree is large. Write $[P]$ for a class. Its current extension is $P(1)$. In particular every subset of the current argument domain is available as a current extension. Put $P_s(v)=P(sv)$.

The following condition, verified separately below, is important:

$$[P]=[Q]\quad\Longrightarrow\quad
\{s:[P_s]=[Q_s]\}\text{ is large}.\tag{1}$$

Shifting is performed on representatives; it need not be a well-defined operation on classes at every individual word.

By the [front interpretation](iterated-ultrafilter-fronts.html#comprehension-and-truth-at-each-object), abstraction on the profile at $s$ takes all tuples satisfying the formula with shifted parameter classes there. Condition (1) provides one comparison for the parameters that works for every bound tuple. Thus $\Box p$ holds when the truth set of a representative is large, and inclusion compares whole extensions by the same test. Pure sentences are constant. In the unrestricted branching case the broad-tree comparison coincides with front comparison. Indeed, mark bad nodes where a comparison fails, and repeatedly mark a parent if $U$-many children are marked, taking unions at limits. Each marked node admits a well-founded front witnessing failure, by grafting at the step of marking. Unmarked nodes admit broad subtrees of agreement by always retaining the unmarked children. This proves the equivalence.

## Ultrafilter trees

Take $M=\omega^{<\omega}$ under concatenation. A set is large if it contains a prefix-closed tree $T$ containing the empty word such that

$$\{n:s^\frown n\in T\}\in U\qquad(s\in T).$$

These sets form a proper filter by finite intersection. If two tables agree on $T$, then at each $s\in T$ their shifts agree on the tree of continuations of $s$ in $T$. This proves (1).

Interpret each relational constant by the everywhere-full table, and each individual constant by the unique individual. All these representatives are fixed by every shift. Consequently every closed signature sentence has a constant truth table, giving No Contingency for the signature and Signature B. For Converse Witnessed Possibility, if the existential closure of a pure formula is false, every assignment to its displayed variables makes it false. In particular the shifted constants make it false everywhere, precluding the stated possibility.

We prove Barcan at an arbitrary type. Fix a representative $X$ of a current predicate and suppose $\forall x\,\Box Xx$. Let

$$B=\{s:X(s)\ne D\},$$

where $D$ is the argument domain. If $\Box\forall x\,Xx$ fails, every admissible tree meets $B$. It therefore meets the set $B_0$ of prefix-minimal elements of $B$, by prefix closure. Choose $b_s\in D\setminus X(s)$ for $s\in B_0$.

For a relational argument type choose a representative of each $b_s$ and graft it onto the cone of words beginning with $s$. These cones are disjoint because $B_0$ is an antichain. Fill all remaining entries arbitrarily. The resulting single raw argument $a$ satisfies $[a_s]=b_s$ for every $s\in B_0$. For an individual argument the unique individual already works. Thus the truth set of $Xa$ misses $B_0$ and contains no admissible tree, contradicting $\Box Xa$. This proves Barcan. Its universal closure is pure, so the same argument gives necessary Barcan at every type.

## Reset columns

Take a set $J$ of markers with a distinct marker for every syntactic instance of Logical Necessity for the fixed signature and infinitely many spare markers. Write $W=J^{<\omega}$. Adjoin columns $z_n$ for $n\in\omega$. Use either of the following multiplication laws, for $a\in J$.

* **Reset.** $z_nz_m=z_n$ and $z_n a=a$. Retain all markers and the first column of the final block of columns, if any.
* **Stationary.** $z_nz_m=z_m$ and $z_n a=z_n$. Retain the markers preceding the first column and the last column, if any.

In both cases the normal forms are $w$ and $wz_n$ for $w\in W$. Reducing any subword first leaves the described output unchanged, so multiplication is associative. A large set contains all $w$ and, for each $w$, contains $wz_n$ for $U$-almost every $n$.

Equivalent tables have equivalent shifts at every $w$. At $wz_n$ the same holds whenever their extensions at this particular entry agree. In the reset case any further column repeats the entry until a marker erases the column and resumes at $w$. In the stationary case all further markers are absorbed. Each further column $m$ reads $wz_m$, where agreement holds for a large set of $m$. This proves (1) in both cases. In the latter case the residual has a constant table of ordinary rows and one unchanged germ at every word. This also gives the [ultrapower presentation](a-compressed-terminal-ultrapower.html#free-word-loops-and-stationary-germs).

At scalar type a class is specified exactly by its bit at each $w$ and its $U$-large bit in the columns after each $w$. All such specifications occur, using constant columns for the second bits. Moreover inclusion is precisely coordinatewise inclusion, since $U$ decides every set of columns. Thus the scalar algebra is

$$\mathcal P(W\times\{0,1\}).$$

Every current family of scalars has its meet and join in this algebra. This proves Boolean Completeness at $t$ and, without restrictions on the counting type, Countable Boolean Completeness at $t$.

For Atomicity at every relational type, any nonzero record has either an occupied ordinary row or a column occupied on a large set of indices. In that coordinate alone choose one tuple per occupied entry and use empty rows everywhere else. This gives an atom. Indeed, intersect any proposed part with this table. The ultrafilter decides whether it retains the chosen singleton or discards it, and a single ordinary singleton needs no decision. This proves necessary Atomicity by purity.

For Logical Necessity use the [signature argument](iterated-ultrafilter-fronts.html#logical-necessity) with the singleton individual. A first marker $a$ identifies a copy of all normal forms by prefixing and the copies are disjoint. Each can therefore carry its own falsifying assignment for a failed universal closure. This also gives Converse Witnessed Possibility.

## Failure of rigidity in both constructions

Apply the [front omission test](iterated-ultrafilter-fronts.html#the-numerical-counterexample) at counting type $t$. In the tree model place the omission at each one-letter word $i$, in either column model at $z_i$. Each fixed numeral passes necessarily but inclusion fails on every first column.
