# A finite preorder and the limit of a line

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

## Finite inextensibility on a line

**Theorem.** At one point of a C model we have BF, necessary .3, necessary Finite Inextensibility, necessary Weakly Inextensible Comprehension, necessary Infinity at $t$, and the implication from two-hat to ND-necessity. Atomicity at $t$, Vicinity and Finite Weak Rigidity all fail there.

Put an ordinary observation at each rational time and a limit observation just before it. Near an ordinary observation time can be stretched, so each member of a short-lived copy of a field can be traced back to an original member. At a limit observation membership tests can change infinitely often on the way in. An infinite inextensible field would allow a test that misses a different member at each change.

### Tables

Write $R_a$ and $H_a$ for the ordinary and limit observations at $a\in\mathbb Q$. Use one individual throughout, interpreting constants by that individual or by top at their respective types. At each relation type an object at $R_a$ is a table with rows
\[
       E_t\quad(t\ge a),\qquad P_t\quad(t>a)
\]
of sets of local argument tuples at $R_t$ and $H_t$ respectively. A proposition has bits as rows. Write $x|_s$ for restriction to the table starting at $R_s$, which discards $P_s$. An object at $H_t$ is a germ $h_t x$ of a table starting anywhere strictly before $t$. Two representatives agree if they have identical restrictions starting at **some** $R_s$ strictly before $t$. Current extensions are $E_a$ and $P_t$ respectively.

Order automorphisms $\gamma$ of $\mathbb Q$ relabel the times and move the tuples in the rows by the actions already given at lower types. Impose just the following condition on each ordinary table $x$. At each $s\ge a$ there is a $d>s$ such that
\[
    \gamma(x|_s)=x|_{\gamma s}
    \quad\text{whenever }\gamma s\ge s
    \text{ and }\gamma\text{ fixes }[d,\infty)\text{ pointwise}.        \tag{1}
\]
The condition is preserved by restriction and relabelling, so these actions also descend to germs. This defines the domains by type. An automorphism fixing $[d,\infty)$ acts trivially on ordinary values from $d$ on and on germs strictly after $d$, by the same induction. One may always decrease a cutoff $d$ in (1).

Every restriction and germ map from an ordinary site is onto. Prepend empty rows to any required table, taking the cutoff before its start for earlier positions. At a limit one may prescribe an arbitrary single $P_t$ row with all other rows empty, by taking cutoffs strictly before $t$ at earlier positions.

### The logic and weak comprehension

At $R_a$ compute each term row by the current clause on the restrictions or germs of its parameters there. Abstraction uses all local argument tuples, and quantifiers use the whole local domain. At $H_t$ take the germ of the term on representatives. This recursion works by induction. The current clauses for immediate subterms commute with relabelling and the rows for a restriction are precisely the restricted rows. Thus (1) for the new table follows from a common cutoff for its finitely many parameters. Representatives agreeing as germs agree on a common earlier restriction, so their answers agree as germs, with the prescribed current clause at $P_t$. In particular this works on whole rows even for abstractions.

The following observation gives both current singletons and weakly inextensible copies. At $R_a$ let a tuple set $D$ be invariant under the automorphisms fixing $a$ and $[d,\infty)$ for some $d>a$. This includes every singleton by (1) on its tuple, and every current extension by (1) on its spelling. Set
\[
      E_t=\gamma[D]\quad (a\le t<d,\ \gamma a=t,\
                   \gamma\text{ fixes }[d,\infty))
\]
with every other row empty. This is well defined by invariance and satisfies (1) with cutoff $d$ before $d$, by composition. Each $z\in E_t$ comes from a member of $D$. Indeed, take a common cutoff $c\le d$ for $z$ at $t$ and choose $\eta$ sending $t$ back to $a$ and fixing $[c,\infty)$. Then $\eta z\in D$. Apply (1) to $z$ with $\eta^{-1}$ to get $(\eta z)|_t=z$. Such automorphisms exist by piecewise linear interpolation.

Thus we have current singleton tests at both kinds of site. With literal equality this validates H. Substitution and beta hold on every row, and eta follows by taking all slices. H-equivalent bodies give identical rows for their abstracts and hence identical germs, validating Logical Equivalence. Necessity, equality with top, tests all rows at an ordinary point. At $H_t$ it tests all rows from some $R_s$ with $s<t$. In particular the copy just constructed is weakly inextensible. Every tester necessarily covering its current members covers every occupied row by the lifting calculation. At $H_t$ the single $P_t$ copy works immediately. This gives necessary Weakly Inextensible Comprehension.

Surjectivity gives BF at ordinary sites. Order the rows by time, with $P_t$ just before $E_t$. A box at any row entails truth at every later row. Comparing two rows gives .3 at ordinary sites, hence at limit sites by taking representatives at an earlier ordinary site and using the same comparison on every suffix. Equivalently apply the map's promotion of .3 by BF at $t$.

### The bound

Let $h_t F$ be inextensible. For all $s<t$ sufficiently close to $t$, $F|_s$ is weakly inextensible. Consequently
\[
                         P_t^F\subseteq h_t[E_s^F].
\]
Otherwise a tester at $R_s$ full except for omitting one missed tuple at $P_t$ necessarily covers every current member but fails inclusion.

If $P_t^F$ is infinite, take distinct $z_n$ there, and $s_n$ strictly increasing to $t$ in this stretch. Take a tester $T$ full except that on $[s_n,s_{n+1})$ the ordinary row omits all $y$ with $h_t y=z_n$. This satisfies (1). Use the next boundary as cutoff, since relabelling below that boundary leaves germs at $t$ fixed. From $t$ on the tester is full. Every fixed germ passes $h_t T$ necessarily, as its representatives can fail in at most one band. Yet inclusion fails on every suffix by the displayed lifting. This contradicts weak inextensibility at $H_t$.

For $F$ inextensible at $R_a$, choose $a<t<d$ with $d$ as in (1) at $a$. Then $h_t F$ is inextensible by persistence. Weak inextensibility bounds it by the finite disjunction of the tuple haecceities of its current members. This bound holds at $R_t$, so $E_t^F$ is finite. By (1) it is a relabelling of $E_a^F$. This proves Finite Inextensibility at every site.

### Remaining signs

Given a truth $q$ at $R_a$, (1) gives $d>a$ such that $q$ is true at every ordinary time in $[a,d)$. Take $r$ true exactly at these ordinary rows. Then $\Box(\Diamond r\to\Diamond_{\ne}q)$. At ordinary rows seeing $r$ this follows from $q$ itself. At a limit seeing $r$ we have $t\le d$. For every local truth $u$, the ordinary rows immediately before $t$ satisfy $q$ and see $u$ at $H_t$, using representatives. Thus $\Diamond(q\land\Diamond u)$ at the limit, as required. Replacing the two-hat witness $q$ by $r$ gives the ND witness.

Single limit bits give infinitely many distinct propositions at every site. Ordinary finiteness agrees here with Frege finiteness. Finite adjunction gives one direction. For induction in the other direction the test of cardinalities holding only of ordinary finite fields is available, by relabelling invariance at ordinary sites and unrestricted current rows at limits. The universal scalar field is weakly rigid by BF at $t$, so Finite Weak Rigidity fails at $R_a$.

The proposition true just on ordinary rows has no atom below it. Any nonzero part repeats a true bit slightly later by (1) and can be split by an ordinary interval. Every proposed vicinity likewise repeats at some later ordinary time $t$. The present truth restricted to ordinary rows before $t$ is then impossible. Thus Vicinity fails.

## Finite bounds, three applications

### A finite preorder

Take the full action model on any finite preorder with one individual and top constants. Each type is finite. The restriction to any future cone is onto since any table of local extensions there can be extended by empty rows. Thus necessary BF holds. Singletons of a row and local tuple are strong atoms, giving necessary Strong Atomicity. Vanishing Actuality holds at every singleton cluster, witnessed by the bit true just there. Truths are ND-necessary fails in every nonsingleton cluster. A truth holding just at the current point is false at a different point of the cluster where every current truth is possible.

Use a singleton strictly before a two-element cluster, at the singleton. Thus necessary .3 holds and necessary Truths are ND-necessary fails. Equivalently in the map's folded involution construction, unfold the entrance into two arrows exchanged by the involution.

### Evaluate the same line at a limit

Use *the line* at $H_t$. Its single-row $P_t$ bit witnesses Actuality. Every truth is two-hat necessary using that very bit $u$. Indeed $\Diamond_{\ne} u$ requires that every local truth be possible where $u$ holds. At earlier ordinary points take a short interval truth ending before $t$, and at earlier limits take their single bits. Later than $H_t$ the bit $u$ is impossible.

Every weakly rigid field at $H_t$ is finite. For infinitely many distinct current members $z_n$ use weak persistence to obtain lifts on all sufficiently late ordinary rows before $t$, separately for each $n$, by choosing representatives. Start each successive omission band in the line proof late enough for its own member. The same tester contradicts weak inextensibility.

All necessary positive signs of the line still hold. Its ordinary points, including $R_t$, refute Vicinity, scalar Atomicity and Finite Weak Rigidity. They also refute 5-necessities are two-hat necessary. Together with the two-hat implication this would give 5-necessities are ND-necessary, hence Finite Weak Rigidity by the map’s finite-rigidity-and-five-implies-nd-necessity-imply-finite-weak-rigidity.
