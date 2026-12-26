# Ultrafilter columns and the canonical numbers

Two one-site constructions separate arithmetic necessitism from, respectively, necessary Barcan with signature constancy and scalar Boolean completeness with Logical Necessity. The common device is to allow a different finite cardinality to be omitted in each of a family of ultrafilter columns. Agreement of whole extensions, rather than agreement separately at each fixed argument, makes the omission visible.

Fix a nonprincipal ultrafilter $U$ on $\omega$. All constructions are in ZFC.

## Tables and the interpretation of C

We give the common interpretation first. Each construction specifies a monoid $M$ with identity $1$ and a filter of large subsets of $M$, every large set containing $1$. Individuals form a singleton, with trivial shifts. Recursively, at a relational type $\tau$ let $A_\tau$ be the product of the already constructed argument domains, with the empty product for $t$. A raw table is an arbitrary function

$$P:M\longrightarrow\mathcal P(A_\tau).$$

Identify two tables when the set of words at which their **whole extensions** agree is large. Write $[P]$ for a class. Its current extension is $P(1)$. In particular every subset of the current argument domain is available as a current extension. Put $P_s(v)=P(sv)$.

The following condition, verified separately below, is important:

$$[P]=[Q]\quad\Longrightarrow\quad
\{s:[P_s]=[Q_s]\}\text{ is large}.\tag{1}$$

Shifting is performed on representatives; it need not be a well-defined operation on classes at every individual word.

For clarity, compute a term with raw representatives of its finitely many parameters, including its nonlogical constants. Its extension at $s$ is obtained by the current interpretation with these parameters shifted to their classes $[P_s]$. Current application reads the appropriate slice of the operator extension, and abstraction computes the body on every tuple of bound values. Quantifiers range over the entire corresponding domains of classes. Truth operations are classical on current bits, and identity is equality of classes. Singletons are available as current predicates, so this is also Leibniz identity.

These rules give a term interpretation by induction. In the abstraction step, (1) supplies a common large set on which the shifted outer parameters agree in class. On this set the resulting extensions agree on **all** bound tuples at once: the bound domain is unchanged and the same bound values can be used on both sides. This requires no infinite intersection of large sets. The same argument applies to current application and quantification. Thus changing representatives does not change the output class. With coherent representatives, shifting a computed table amounts to computing with shifted parameters, since $(P_s)_v=P_{sv}$. This gives substitution, including beneath binders, and the row calculations give beta and eta. The current interpretation validates H; H-equivalent bodies agree at every shifted assignment on every bound tuple, giving identical abstracts as required by C.

In particular $\Box p$ holds just when the truth set of a representative of $p$ is large, by identity with top. Relational inclusion compares entire extensions by the same largeness test. Every closed pure sentence has a constant truth table. Hence a true such sentence is necessary, and Pure B holds as well.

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

For the second construction take an infinite set $J$ of markers, large enough to assign a different marker to each syntactic instance of Logical Necessity for the fixed signature. This choice depends only on syntax. Write $W=J^{<\omega}$. Adjoin letters $z_n$ for $n\in\omega$, with reductions

$$z_nz_m=z_n,\qquad z_nj=j\quad(j\in J).$$

The normal forms are $w$ and $wz_n$ for $w\in W$. Indeed reduction retains all markers and, if there is a nonempty final block of column letters, its first letter. This description is unchanged by reducing any subword first, so multiplication of normal forms is associative.

A large set contains every $w\in W$ and, separately for each $w$, contains $wz_n$ for $U$-almost every $n$. This is a proper filter. Equivalent tables have equivalent shifts at every $w$. At $wz_n$, their shifts agree in class whenever their extensions at $wz_n$ agree: continuation by columns alone repeats that extension, whereas a continuation containing a marker erases the chosen column and uses the corresponding continuation after $w$. This proves (1) also here.

At scalar type a class is specified exactly by its bit at each $w$ and its $U$-large bit in the columns after each $w$. All such specifications occur, using constant columns for the second bits. Moreover inclusion is precisely coordinatewise inclusion, since $U$ decides every set of columns. Thus the scalar algebra is

$$\mathcal P(W\times\{0,1\}).$$

Every current family of scalars has its meet and join in this algebra. This proves Boolean Completeness at $t$ and, without restrictions on the counting type, Countable Boolean Completeness at $t$.

It remains to interpret the constants. For each instance $\Box P[\bar c/\bar x]\leftrightarrow\forall\bar x\,P$ whose right side is false, choose a falsifying assignment in the domains just constructed. This is independent of the interpretation of constants since $P$ is pure. At the marker $j$ reserved for this instance, prescribe the entire shifted representative of each displayed relational constant to be a representative of its assigned value. Equivalently, fill its table on $jM$ by that representative, removing the initial $j$ from the index. The map $v\mapsto jv$ is injective, and these cones for different markers are disjoint. Distinctness of the displayed constants prevents conflicts inside a cone. Individual assignments are automatic. Fill unused entries arbitrarily.

If the universal closure is true, every shifted assignment satisfies the pure body, so the indicated box holds. If it is false, the assigned marker gives a false entry at an ordinary word, which every large set must contain. The box therefore fails. This verifies the full Logical Necessity schema. Converse Witnessed Possibility follows by applying it to negations.

## Failure of rigidity in both constructions

The scalar domain is infinite in both cases. In the tree model the indicators of the separate word lengths give distinct classes, since every admissible tree reaches every finite level. In the reset model use the ordinary-word coordinates.

At $\sigma=t$ let $a_k$ be the constant table whose extension consists of exactly the properties of propositions with current extension of size $k$. The canonical zero has this form for $k=0$. The successor calculation by deletion of one member gives $a_{k+1}$ from $a_k$: at every word the predecessor parameter is unchanged, and the calculation on an arbitrary local property counts its current extension. The $a_k$ are distinct, since all current finite subsets of the infinite scalar domain are available.

The current extension of the canonical numerical predicate is exactly $\{a_k:k\in\omega\}$. Every inductive property contains all these iterates, and the set of iterates itself is an admitted current extension of an inductive property. Thus zero is not a successor on the numbers and successor is injective there. The Peano infinity sentence is pure, so $\Box I_t^*$ holds. Likewise the canonical numerical predicate has the same extension at every word, being a closed pure term.

Now form a predicate $F$ on the type of the $a_k$. Its table is full except at the following words: in the tree model at the one-letter word $n$, and in the reset model at $z_n$, omit exactly $a_n$.

For each fixed $k$, the truth set of $Fa_k$ is large. In the tree model take the tree excluding the first-letter branch $k$; in the reset model only one column at the empty marker word is lost. Hence

$$\forall x\,(\mathbb N_t x\to\Box Fx).$$

But the extension of the numerical predicate is not included in that of $F$ at any of the indicated one-letter words. In the tree model no admissible tree avoids all of them, and in the reset model the inclusion fails on every column at the empty marker word. Consequently

$$\neg\Box\forall x\,(\mathbb N_t x\to Fx).$$

This is a failure of the inextensibility required for rigidity, witnessed by a single admitted predicate. It is not a failure of stability of any individual numeral. Together with $\Box I_t^*$ it refutes arithmetic necessitism in each construction.
