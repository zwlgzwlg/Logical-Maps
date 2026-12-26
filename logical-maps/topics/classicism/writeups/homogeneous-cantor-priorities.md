# Atomless homogeneous priorities with complete scalar rows

This ordinary ZFC construction gives necessary Boolean Completeness at $t$, necessary Finite Weak Inextensibility, necessary atomlessness at every relational type, and both necessary Axioms of Infinity. It modifies [homogeneous priority tables](homogeneous-priority-tables.html). The two variables at a priority have different roles. A Cantor variable allows a complete atomless algebra of truth values, while a natural-number column permits a diagonal omission even on a single open patch.

## Profiles and supports

Use $I=\omega_1\times\mathbb Q$ lexicographically, a free ultrafilter $U$ on $\omega$, and Cantor space $C=2^\omega$. Write letters $(i,x,n)\in I\times C\times\omega$. A nonempty finite word reduces to the first letter attaining the least priority $i$. This is associative and the empty word is identity. Use the group of order automorphisms of $I$ together with independent homeomorphisms of $C$ at each priority, acting on letters by
$$
 (i,x,n)\longmapsto (\pi i,h_i(x),n).
$$
Let $G_c$ fix every letter of priority at most $c$. Call an element supported if fixed by some $G_c$ and take setwise fixation for subsets. Countably many supports have a common bound. Above $c$ the order automorphisms fixing the initial segment are transitive. To move $i$ to $i'$ there, take $d$ above both and match the intervals on either side within $(c,d)$ by the countable dense order theorem, fixing the exterior. The homeomorphisms at each $i>c$ include all translations by Cantor sequences.

Individuals are the natural numbers with trivial action and identity shifts. At each relational type let $A$ be the product of its earlier argument domains, a singleton for type $t$. A raw table has current entry $P(\epsilon)$ and entries $P(i,x,n)$, each an actual subset of $A$. Impose these conditions.

1. For some common $c$, every entry is fixed as a subset by $G_c$, and for $i>c$ every entry equals the current one.
2. For each fixed $i$ the function $x\mapsto (P(i,x,n))_{n\in\omega}$ into **discrete whole sequences of extensions** is locally constant on some dense open set. Entries are specified everywhere, including the exceptional points.

Require current equality and, separately at each $i$, equality of entire extensions for $U$-almost all $n$ at each $x$ on some dense open set. The large set may depend on $x$. This is an equivalence by finite intersection. Use its classes as the domain, with the current extension as indicated. Act by $(gP)(gw)=g[P(w)]$ on extensions. The conditions and equality are preserved and the classes are supported by the displayed bound, since below it letters are fixed and above it all entries equal the current one. All supported current subsets are available by constant tables.

Shift by prepending a word. A shift by $(i,x,n)$ replaces the current entry and all rows of priority at least $i$ by the chosen entry, leaving earlier rows unchanged. The shifted table satisfies both conditions. Equivalent representatives give equal shifted **classes** for $x$ in a dense open set at each priority and $U$-almost all $n$ there. Indeed one needs only equality of the chosen extensions since the earlier rows already agree in class. A shift above a table's bound leaves its raw table unchanged.

## Term calculation

Use finitely many raw parameters with a common bound $c$. At a word $w$ apply any equivariant current rule to their shifted classes to obtain an output extension. Every shifted class is fixed by $G_c$, since shifts below or at $c$ use fixed letters and shifts above do nothing. Hence all outputs are fixed by $G_c$ and all entries above $c$ equal the current one. For each $i$ intersect the finitely many dense open sets of local constancy of the input sequences. On each common constant patch all shifted parameter classes are constant as functions of $x$ simultaneously for every $n$, by the shift calculation. This proves condition 2 for the output. Changing representatives preserves the entire output extensions on the required dense opens and large column sets. The rule commutes with the group since shifting $gP$ at $gw$ gives $g$ applied to the shift of $P$ at $w$.

Logical operations use ordinary current truth, identity and full quantification over these carriers. Singletons are supported so identity agrees with Leibniz identity. For application read the slice at the operand of the current operator extension. For abstraction read the body at every possible bound value with the same shifted outer parameters. Both current rules are equivariant by induction, as the group permutes the entire bound domain. No intersection over the possible bound values is required. With coherent representatives, shifting a computed table is computing at the shifted assignment by the word law. This proves substitution including under binders, and beta and eta by the row formulas. Take individual constants zero and relational constants top. This gives H, and H equivalents have identical abstracts by equality at every shifted assignment on every tuple. Thus C holds.

A box requires current truth and, in each row on a dense open set of $x$, truth for $U$-almost every $n$ there. Inclusion of whole relations uses the same test on extensions. Closed true sentences are necessary by constancy.

## Completeness and splitting

For scalar tables, choose a dense open set witnessing condition 2 at $i$. On each patch read the unique $U$-large bit. The two open regions so obtained are disjoint with dense union. The true region determines a regular open set by taking the interior of its closure. The false region is contained in the regular open complement. Changing the chosen dense open set does not affect the result. Conversely every regular open $B$ occurs by using its indicator independent of $n$, locally constant on $B\cup(C\setminus\overline B)$.

Two such rows are equivalent exactly when their regular open sets agree, and the row inequality is precisely inclusion. Indeed an open region true on one side and false on the other meets every dense open set and blocks the required comparison. If the first regular open set is not contained in the second, it meets the exterior of the second closure in a nonempty open set, giving such a region on the common dense domain. Conversely inclusion gives the comparison throughout that common domain.

Thus the scalar order is the pointwise order of functions $I\to\operatorname{RO}(C)$ eventually constant at $0$ or at $1$. The current bit is the tail value and imposes no further restriction. For any admitted family of scalars take the join at each row by regularizing the union there. If $G_c$ fixes the family setwise, the resulting function is invariant under $G_c$ by the action on rows. Each row above $c$ is invariant under all homeomorphisms there, so is empty or full. Transitivity of the order action above $c$ makes the choice uniform. This is therefore an admitted scalar and is the least upper bound. Complement gives the meet, proving Boolean Completeness at $t$.

Any nonbottom relation has some priority and a nonempty open patch on which the entire sequence of extensions is constant with respect to $x$ and is nonempty for $U$-almost every $n$. Otherwise all rows are empty in the quotient, and eventual repetition forces current emptiness too. Split the patch by taking two disjoint nonempty clopen subsets inside it. Restrict to each of them in that row alone, raising the support bound if necessary. These are disjoint nonzero parts. No relational atom exists.

## Finite Weak Inextensibility and infinity

Frege finiteness agrees with ordinary finiteness. Successor and deletion count each finite extension, and the standard iterates form an admitted inductive property by countable common support. There are infinitely many individuals and infinitely many distinct scalars by the individual priority indicators.

For a relation $F$ with infinite current extension take distinct member tuples $b_n$ with raw representatives. Choose priorities $k<j$ above all their bounds and that of $F$. This is possible by uncountable cofinality. For any one fixed raw tuple $a$, the equality
$$
 [a_{(j,x,n)}]=b_n
$$
can hold for at most one index $n$ even allowing different Cantor points. Indeed after each putative hit, further shifting at $(k,y,m)$ gives equality of the resulting classes on a dense open set of $y$ for $U$-almost every $m$. The left becomes $[a_{(k,y,m)}]$, independent of $x,n$, and the right stays $b_n$. Two hits for distinct indices would contradict distinctness by intersection.

Take the tester full everywhere except for omitting $b_n$ at $(j,x,n)$ for every $x$. It satisfies both conditions with bound $j$. Each fixed tuple passes necessarily since at most one column is lost. But $F$ repeats its current extension throughout row $j$, so inclusion fails there. This proves Finite Weak Inextensibility at all types. All the claimed pure signs hold necessarily by the closed-sentence observation.

OpenAI Codex, prompted by Daniel Kodsi, 24 December 2026.
