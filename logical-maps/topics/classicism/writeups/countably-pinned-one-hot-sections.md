# Countably pinned one-hot sections

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026.

The sections have a common projection, so any current extension lifts to a
relation whose two polarities persist. Tracking a permutation of all the
sections would require an uncountable pin.

## Pinning by observations

A useful way of specifying the points of an ideally full action model is to say what a pin observes about an arrow. At each source $V$ take a family of tests $P$. Each partitions the outgoing arrows, always distinguishing destinations. Assume finite families have a common refinement, parallel arrows are separated by the tests, and individual images depend on a test for each individual. Write $h\sim_P k$ for agreement. Check two laws.

1. Agreement persists on postcomposition, so $gh\sim_P gk$ for any common continuation $g$.
2. After any $h:V\to W$ one can read the old test by a test $Q$ at $W$. Thus $g\sim_Q g'$ implies $gh\sim_P g'h$.

Admit exactly the rows constant on the cells of one test, with the same test for every argument tuple. These are precisely ideally full domains in Appendix D. Indeed take as points at $W$ all triples $(V,P,[h]_P)$ for $h:V\to W$. An arrow $g$ sends such a point to $(V,P,[gh]_P)$ by law 1. Pinning the point of the identity at $V$ reads exactly $P$. Conversely each point at $W$ reads a function of some test there by law 2, and finitely many points still need only one test. Individual points may be included as a separate summand without changing the domains.

This also proves closure directly. Law 2 admits every transport. By law 1 arrows agreeing on a test for a relation agree on the **whole** transported relation, by considering every further arrow. A common refinement for the parameters therefore works for an abstraction on all destination arguments. Application uses the same refinement, and composition gives the substitution and conversion laws. Every current extension is available by using rows depending only on destination. Current singletons separate entities, and agreement at every arrow on all local tuples gives literal equality, as required for Logical Equivalence.

One can use ordinary tests of individual images, as for the sections below, or tests of [delay cosets](lexicographic-integral-delays.html), [finite initial parts of two tails](hidden-limit.html), or [reset coordinates depending on the word](ordered-erasures-over-a-fan.html#l.-leading-resets). The points above simply recover the given domain law. They do not add a symmetry condition or identify different tables.

## The category

Let $I$ be uncountable, with individuals $I$ at $A$ and $I\times2$ at $B$. Besides the identities take precisely

$$f_i(x)=(x,[x=i]),\qquad \pi(x,b)=x,\qquad e_i=f_i\pi\quad(i\in I),$$

of shapes $A\to B,B\to A,B\to B$, respectively. Closure under composition follows from

$$\pi f_i=1_A,\qquad e_i f_j=f_i,\qquad e_i e_j=e_i,\qquad \pi e_i=\pi.$$

Use countable pins on individuals at both objects. Agreement persists by composition, and the image of a countable pin is countable. Evaluate at $1_A$ with empty relational constants and a fixed individual for any individual names.

## Atomicity

Every arrow is isolated among arrows of its shape by finitely many individuals. For $f_i$ use $i$; for $e_i$ use both points above $i$. Both points above any index isolate $1_B$ from all the $e_i$. The remaining shapes are singletons. Consequently arbitrary extensions concentrated at a single arrow are admitted. Every nonbottom entity contains a singleton tuple at one arrow, itself an atom. This proves Atomicity at every relational type.

## Countable joins

Here is the common argument for sections, [shifts](countable-pins-pairs.html) and [right zeros](countable-pins-right-zeros.html). Suppose that at every site every countable family of tests has a common refinement. For each benchmark type the actual successor orbit of zero is an available inductive test by full current extensions. Hence the finite cardinalities are externally at most countable. A current injection into them makes the extension of the family at most countable.

Choose tests for the members and refine them together. The pointwise union of the tables is constant on this refinement. Inclusion at every arrow proves the least upper bound property, even for the empty family. The argument works at every site, proving necessary countable completeness at every relational type.

## Gallin Extensional Comprehension and failure of Plenitude

All transports from $A$ are injective at every type by $\pi f_i=1_A$. For Gallin comprehension, given current extension $D$ at $A$, put

$$Y(1_A)=D,\qquad Y(f_i)=\{\bar b:\pi\cdot\bar b\in D\}.$$

This intension has empty support. Membership is preserved and reflected along sections by $\pi f_i=1_A$, along the projection by definition, and along endomorphisms by $\pi e_i=\pi$. Thus both polarities are persistent, including on arguments newly available at $B$.

For failure of Plenitude choose a fixed-point-free involution $s$ of $I$. At $A$ take the graph of $x\mapsto R_x$, concentrated at the identity, where $R_x$ is the property $\lambda y^e.(y=s(x))$ with individual parameter $s(x)$. This is an admitted functional relation. Representation by $F$ would give literal identities $Fx=R_x$, whence

$$(f_i(x),b)\in F(f_i)\quad\longleftrightarrow\quad b=f_i(s(x)).$$

For a countable support $S$ of $F$, choose $x,s(x)\notin S$ and $j\notin S\cup\{x,s(x)\}$. The sections $f_{s(x)}$ and $f_j$ agree on $S$ and at $x$, but disagree at $s(x)$. The displayed slices contradict support.
