# Exact images and rigidity at later sites

## Table semantics

We use the table semantics of the public *A translation-invariant entrance to paired Cantor observations*, with admission conditions given below. An observation is an arrow out of a site, including its identity. At a relational type a table specifies at each observation a row of tuples of the target domains. At $t$ a row is a bit. Transport along an arrow restricts the table to its continuations, using composition. Individuals have the specified transport maps. Domains are constructed by type, so the argument domains are already available when rows are specified.

Term evaluation uses transported assignments, application takes sections, and abstraction forms rows over the whole target argument domain. Quantification likewise uses the whole local domain. We verify the nontrivial admission conditions separately for each construction. Restriction to continuations then commutes with evaluation by structural induction, giving substitution, beta and eta. All domains admit current singleton tests, including at the terminal sites. Thus identity is literal identity of entities, whereas current coextension is equality of identity rows. The local classical clauses give H, and agreement on all argument tuples at every observation gives identical tables, validating Logical Equivalence for H-equivalent matrices. These are models of C. Entailment is rowwise inclusion throughout the cone of observations.

Here is a useful common verification of rigidity. For any current field $E$ of tuples, prescribe the row $a[E]$ at every arrow $a$, where brackets denote direct image under tuple transport. Call this the exact-image table. Whenever admitted, it is rigid: its transported tables are again exact-image tables by composition. At each site it is persistent, and any admitted test necessarily accepting all its present members contains every prescribed image, proving weak inextensibility. Moreover a weakly rigid relation with the same current field equals this table: persistence gives one inclusion and weak inextensibility, testing with the exact-image table, gives the other.

## 1. A chain with progressively finer observations

Read the four-point chain $R<S<H<T$ starting at $R$ or at $S$.
A restriction on the last row controls both which parts of a field
can be recognized and which witnesses can be singled out.

### Terminal supports

Let $U$ consist of countably many countably infinite blocks. Choose
one block $L$, put $D=U\setminus L$ and fix $d\in D$. The individuals
at $T$ are $U$. Use all permutations carrying blocks to blocks, with
the induced actions on tuples and relations. At each relational type
allow every extension supported by finitely many blocks, that is,
fixed by their pointwise stabilizer. Conjugation carries supports to
supports, so these actions permute whole domains.

Give $L$ the order of the rationals with zero doubled into two tied
points. Colour the nonzero positions red and blue, both dense in
every interval. Write $C$ for the red points. Use individual inclusions.
At any relational type allow arbitrary rows at all remaining
nonterminal sites, with just the following restriction on the
$T$-row.

| Site | Individuals | Symmetries required to fix the terminal row |
| --- | --- | --- |
| $R$ | $\{d\}$ | All permutations in the block action fixing $d$ |
| $S$ | $D$ | Those fixing a finite list of ordinary blocks pointwise |
| $H$ | $D\cup C$ | As at $S$, also preserving $L$ with its order and colours and fixing a finite list of red points |

Ordinary blocks are those in $D$. The finite lists can depend on
the entity. At $H$ the two zeros can still exchange. In each open
interval cut out by zero and the fixed red points, the points of a
given colour form one orbit. Indeed a finite increasing colour-preserving
match extends by back-and-forth using density.

Transport drops earlier rows. The restrictions are nested and the
individual images respect them. Interpret individual names by $d$
and relational names by top. Term evaluation at $T$ is equivariant,
including abstraction and quantification since the whole bound domain
is permuted. Hence the subgroup fixing the parameters fixes the
resulting row. At each earlier site take the union of the finitely
many blocks and red pins used by the parameters. This checks closure
for the terminal row and completes the verification by the table
semantics above. All scalar tables are allowed. Single-site bits are
strong atoms throughout the chain and every later proposition lifts
by filling earlier bits. Thus Strong Atomicity and Barcan at $t$ hold
necessarily, as does .3 by linearity.

### Fixed supports at $R$

For any field at $R$, all terminal tuple images are individually
fixed by the stabilizer of $d$. The exact-image table is therefore
admitted, proving Rigid Comprehension and Tame Rigidity. For Weakly
Rigid Power take a weakly rigid $F$, hence the exact-image table of
its field $E$. At any arrow $a$, every subset $B$ of $a[E]$ admits
its exact-image table, since its terminal tuple images are still
individually fixed. Thus the weakly rigid parts there are precisely
such tables. Each lifts by taking the exact-image table at $R$ of
$\{x\in E:ax\in B\}$. Conversely the parts at $R$ remain weakly
rigid parts on transport. The power property is itself an exact-image
table, as required.

The property of individuals with full rows before $T$ and terminal
row consisting of all points outside the block of $d$ is necessarily
inhabited. No allowed terminal singleton lies in that row. This
refutes Intensional Choice at $R$.

### Movable supports at $S$

For any nonempty allowed terminal row choose a tuple in it. Its entries
have a common finite block support. Fix the ordinary blocks supporting
the row and move the remaining blocks supporting the tuple into
unused ordinary blocks. The new tuple still belongs to the row and
its singleton is allowed from $S$. Hence every occupied coordinate
has an admitted singleton below it. Such singletons stay atoms or
vanish on transport, giving Strong Atomicity at $S$ at all types.
For a necessarily instantiated property choose a witness in each
row, using this argument at $T$. The singleton rows form an admitted
necessarily unique subproperty. This gives Intensional Choice at
every argument type at $S$.

Consider the property of individuals with rows $D,D,U$ at $S,H,T$.
It is persistent. A test necessary on every present individual
contains $D$ in both later rows. Its terminal support leaves an
ordinary block free, so the orbit of a point in that block covers
$L$ too. Thus the test includes the displayed property, proving weak
inextensibility. At $H$ the test with full current row and terminal
row $D$ is allowed, since its symmetries preserve $L$. It witnesses
failure of weak inextensibility there. Thus Tame Rigidity fails at $S$.

### Finite observations at $H$

The orbits above give three tests, all on properties of individuals.

* Take only the two zeros in the terminal row and nothing currently.
  This is an atom because every permitted subgroup includes their
  exchange. At $T$ the two singletons split it, so the atom is neither
  strong nor a self-atom.
* Take just the blue points in the terminal row. Each nonempty
  permitted part includes all the blue points in some open interval.
  Adding a red pin inside it splits this part. There is no atom below
  the property.
* Use the red points $C$ at both $H$ and $T$. This is a rigid
  exact-image table. Divide $C$ into two dense sets by meeting each
  rational interval twice with fresh points. One half is an allowed
  rigid part at $T$, supported by $L$. It cannot be the terminal row
  of any $H$-property, by transitivity between consecutive pins.
  The test on properties that accepts everything currently and
  exactly the possible terminal rows from $H$ at $T$ is admitted.
  Indeed, the family of permitted terminal rows is invariant under
  the permutations preserving the coloured order on $L$, which
  carry finite red pins and ordinary blocks to others of the same
  kind. This test necessarily accepts every current rigid part but
  misses the indicated part at $T$. It refutes Rigid Power at $H$.

## 2. Finite-resolution exits

Use singleton individuals throughout. Put $L=\mathbb N\cup\{\infty\}$ and let $\pi_k$ partition $L$ into the singletons below $k$ and the remaining tail, including $\infty$.

The terminal site $T$ has the full extensional hierarchy. The site $H$ has one exit to $T$ and unrestricted rows. The site $S$ has arrows $h_z$ to $H$ for $z\in L$, each with its own continuation to $T$. Admit arbitrary current and $H$ rows at $S$, requiring the family of terminal rows to be constant on the cells of some $\pi_k$. Thus the terminal family is eventually constant with its limit value.

At $R$ use a free monoid of loops on an alphabet $A$ of infinite cardinality at least $|\Sigma|$. There is an exit $j_k:R\to S$ for each natural number $k$. The arrows out of $R$ are words $u$, exits $u j_k$, and their continuations in the fan, written in traversal order. There are no additional identifications. Admit arbitrary rows at words and independently an $S$ value at every $u j_k$ whose terminal family is constant on $\pi_k$. This describes entire tables, including all their continuations. Loop transport removes a word prefix.

At $S$ any finite parameter list has terminal projections constant on a common finite partition of the indicated kind. Evaluation at $T$ therefore gives identical results throughout each cell, including whole abstraction rows and quantified computations over all terminal entities. At a specified entrance exit the same argument uses its prescribed partition $\pi_k$. Prefix transport preserves every exit restriction, and all remaining rows are unrestricted. This verifies term closure and transport. Current-only singletons are admitted everywhere.

### Rigidity and self-atoms at the entrance

For any field at $R$, all the terminal images of each tuple at a given $u j_k$ are constant on $\pi_k$. The same is true of the direct-image field, so its exact-image table is admitted. This gives Rigid Comprehension and Tame Rigidity. The power argument of Section 1 applies verbatim with the following admission check: at a word one has the same entrance prescription; at an exit the terminal images of any subset of the transported field are constant on the specified partition; at $H,T$ rows are unrestricted. Thus Weakly Rigid Power holds too.

For Self-Atomicity take any nonzero relational table at $R$ and an occupied row. If this is a word, an $S$ observation or an $H$ observation, retain just one tuple there and make every other row empty. This is admitted. Wherever instantiated, its transport is a current-only singleton, an atom by rowwise inclusion. For a word this uses freeness: no nonempty continuation of the word is that word itself.

If the occupied row is terminal, say over $u j_k$ at index $z$, retain a single tuple throughout the cell of $\pi_k$ containing $z$, at those terminal observations only. The original row is constant on that cell, so the new table lies below it. It is admitted and whenever instantiated is a terminal singleton atom. These arguments also cover propositions. They prove the full relational schema.

### Failure on the fan

At $S$ let $x_n$ be the proposition true just at the terminal observation indexed by $n$, and put $E=\{x_n:n\in\mathbb N\}$. Form a property $F$ of propositions with current field $E$, exact $H$ rows $h_z[E]$, and both truth values in every terminal row. It is admitted and persistent.

Any test necessarily accepting $E$ contains its current and $H$ images. At the terminal observations it must contain false everywhere and true at every finite index. Eventual constancy with the limit value forces true at $\infty$ as well. Thus $F$ is weakly rigid. At $h_\infty$ its current field is just the bottom proposition of $H$, but its terminal row contains both bits. The $H$ test with full current row and just false at $T$ witnesses failure of weak inextensibility. Hence necessary Tame Rigidity fails at $R$.

### Simultaneous interpretation of the signature

First construct the pure model just described. For every pure formula $P$ and matching tuple of distinct constants for which $\Diamond\exists\bar x\,P$ holds at $R$, choose a witnessing site and tuple there. There are at most $|A|$ such demands. Any witness at a word is a witness in the same pure site $R$. A witness at any of the other three sites can likewise be used at any occurrence of that site, since the outgoing domains and pure interpretation there are identical.

Assign distinct letters to the demands. For a demand assigned letter $a$ with witness at $R$, prescribe the entire transport of each indicated constant along $a$ to be its chosen witness value. This amounts to filling the subtree with prefix $a$ by that value's table. For a witness at $S$, choose $k$ large enough for the terminal families of all the finitely many chosen values, and place those values at $a j_k$. For a witness at $H$, first extend each value to an $S$ table using that same $H$ value at every branch and an empty current row. For a terminal witness first extend it to $H$ with empty current row, then use the same constant-family extension to $S$. These extensions are admissible even at resolution zero. Individual assignments require no choices.

The subtrees are disjoint, and no constant is prescribed twice within a single demand. Fill unspecified entries by empty rows or bottom tables. This defines one admitted interpretation of every constant simultaneously. Purity preserves all the chosen witness facts. By substitution and transport, each demanded formula at its constants is true at the designated observation in its subtree. This proves Possibly Witnessed Possibility for the entire signature, and reflexivity gives Witnessed Possibility as well.
