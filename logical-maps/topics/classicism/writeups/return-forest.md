# Exact forests returning to a root

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.

This is a model of Barcan at every type, necessary Finite Inextensibility and the Axiom of Infinity at $t$, all at the same root. In particular even necessary Finite Rigidity together with local BF fails to give Finitude.

The two ingredients are the exact sequence cover of the reduced-power retraction and the broad forecasts of the map's *Reduced-power stack*. Each finite forecast history is exposed as a separate exact coordinate at the new root. A return from that exact coordinate need not be the identity. Instead, for each entity separately, cocountably many of the immediate returns fix it.

## Exact observations

Here and in [ordered returns](ordered-returns.html) take at the root
an exact current row $E(w)$ at every word $w$, and an exact block of
rows $U(w,i,-)$ for the step from $w$ to $wi$. Prefix words for
transport, writing $x_w$ for the result. The first forecast in that
block has parent $x_{wi}$. At every $w$ require
$$
 x_{wi}=x_w\quad\text{for all sufficiently high letters }i.
$$
The equality is of entire residual tables. This passes to terms since
their free parameters satisfy it simultaneously on a final segment,
independently of the bound arguments.

In the forest concatenate freely and take a tree of numerical
addresses for each block. On the line erase the larger final letters
before appending $i$ and index the block by the **resulting** word.
The addresses are one forecast and the suffixes of one sequence.
In either case the root keeps the actual rows even at addresses ignored
by a forecast comparison.

Two facts explain this choice. First, if every exact observation maps
onto the local domain, Barcan holds at the root. Indeed any argument at
that observation lifts, so necessary acceptance of every original
argument gives the universal there. This test also works for one exact
block without a parent. Second, if every inextensible field at a first
forecast is finite, so is every inextensible root field $F$. Pick $i$
fixing $F$. Its first forecast is inextensible, since its observations
are among the root tests and $\Box\operatorname{WI}(F)$ persists.
By weak inextensibility the forecast is contained in the finite
disjunction of its members' haecceities, also on return. Its return is
$F$, now bounded by the images of those finitely many tuples. This
second fact does not require surjectivity. Nor does it give a bound
at the exact suffixes on a line.

## Carriers

Use one individual at all sites. Sites have heights $m=0,1,\ldots$, with root $R$ of height zero. For any relation type $\tau=\sigma_1\cdots\sigma_k t$ let $A_m$ be the product of the already constructed lower argument domains at height $m$. For $t$ this is the singleton empty tuple, and an extension is just a bit. All the following constructions are simultaneous over heights at each type.

Let $\kappa=\omega_1$. Write $w$ for a finite word over $\kappa$, $i$ for one letter, $s,u$ for finite numerical words including the empty word $\epsilon$. Use juxtaposition for concatenation. At $R$ an entity $x$ is given by ordinary exact data
\[
 E^x(w)\subseteq A_0,\qquad
 U^x(w,i,s)\subseteq A_{1+|s|}.
\]
The restriction $x_w$ is the same table with $w$ prefixed to the ordinal word argument. Impose just
\[
 \text{for every }w,\qquad x_{wi}=x_w\quad\text{for all but countably many }i.
\]
This is equality of the two **whole** tables. It is a condition on a set of functions, with no recursion on the carrier being defined. The current extension is $E^x(\epsilon)$ and $g_i x=x_i$.

At height $m>0$ an entity consists of a parent at height $m-1$ and one more layer. The parent projection is $j$. The layer has a current extension in $\mathcal P(A_m)$ and a forecast $[G]$ with $G(u)\subseteq A_{m+|u|}$ for nonempty numerical words $u$. Identify two forecasts when they agree in whole extensions on the nonempty members of a broad tree. A broad tree is prefix-closed, contains the empty word and contains cofinitely many children of each member. Finite intersections are broad.

For a positive-height entity $z$ and a representative $G$, write $h_s z$ for the entity with $|s|$ layers added successively. At every nonempty prefix $v$ of $s$ the new layer is $(G(v),[u\mapsto G(vu)])$. Two representatives yield identical **whole stacks** on a broad tree, since every subtree above a member is broad. Use coherent representatives for suffix transports, so $h_u h_s z=h_{su}z$ and $j h_n z=z$. These identities with prescribed representatives are used only modulo broad agreement when the entering forecast is a quotient.

The exact observation $a_{i,s}x$ from the root has height $1+|s|$. Its bottom is $x_i$. In order, give it the layers
\[
 \left(U^x(\epsilon,i,v),\ [u\mapsto U^x(\epsilon,i,vu)]\right)
 \qquad (v\text{ a prefix of }s,\ \text{including }\epsilon).
\]
Thus $j a_{i,\epsilon}=g_i$, and further returns from an observation just delete final letters of $s$ before deleting that first layer. In particular the root observes actual layer extensions even at exceptional numerical words. Its data do not identify forecasts modulo anything there. All maps act pointwise on tuples of parameters.

## Terms and C

Use uniform signature names, the unique individual and top relations. Every extension at every site is admitted. At the root use any fixed current extension on every ordinal word with all the exact tree data empty. Positive layers have an unrestricted current coordinate.

Here are the observations used in interpreting a term.

* At the root use $x_w$ and $a_{i,s}x_w$ for **every** $w,i,s$.
* At height $m>0$ use each positive ancestor $j^r x$ including $x$ itself, and its $h_s$ observations modulo broad trees. Also take all root observations of $j^m x$.

Apply the current semantic clause at the corresponding target to the observed tuple. For example, application slices the extension of the operator at the observed argument, and abstraction uses the extension of its body over **all** target bound values at that observed assignment. Truth, the Boolean operators, equality and quantification have their ordinary current clauses. These rules specify the entire output by the extension data above, using a forecast class for each positive layer. In particular an abstract retains every bound assignment in the target, even if different images of free parameters agree there. Variables retain their given entities. They agree with this prescription by construction. Individuals require no choices.

Here are details ensuring that the prescription is well defined and commutes with transport.

1. At any root word $w$, for all but countably many $i$ the parameter restrictions at $wi$ and $w$ are identical as whole tables. Hence **all** resulting coordinates below these words agree, including the exact data of every abstract. The resulting root value belongs to the carrier. At positive layers alternative representatives for a finite tuple agree in the observed whole stacks on a common broad tree. That agreement gives identical output extensions there even for an entire abstraction.
2. Commutation with restriction to a root word and with $j$ is immediate by deleting data. Commutation with $a_{i,s}$ is exact. On returning to the root the parameters are $g_i x$. At each prefix $v$ of $s$ the output extension specified at the root is the one computed on $a_{i,v}x$. For that layer's output forecast, choose for each input the particular representative $u\mapsto U^x(\epsilon,i,vu)$. Adding layers along $u$ to the tuple at $v$ then gives exactly the tuple observed at $vu$. This proves equality of the resulting forecast **class** and the forecast in the observed output. No genericity of $v$ or of $s$ has been used.
3. Commutation with $h_s$ holds on a broad tree. Use the forecast on the output computed from the chosen input representatives. Its entries at every prefix are the prescribed current results and the suffixes compute the forecasts there, by the same concatenation calculation. Changing this output representative or any input representatives requires only finitely many broad-tree intersections. The entire old parent stack is retained.

These checks apply inductively to terms, since the current rule at a fixed height is a function of the finite tuple of assigned entities at that height. For substitution under a binder, first transport the substituted free term to the observation in question. The shifted free assignments agree there independently of any newly bound argument. For beta, the resulting extension after application to an argument is the body extension on that observed argument. Eta follows by slicing the given extensions at all arguments. Thus these equalities hold on all exact coordinates and as equalities of whole forecast classes. Current singletons give Leibniz separation. This yields H. Every H-equivalence holds at each height on every shifted assignment and every bound tuple, so its abstracts have identical data, giving Logical Equivalence and C.

In particular necessity, equality with top, tests exactly the indicated observations, with broad-tree agreement at the positive forecasts. Inclusion of relations compares the corresponding extensions in the same way. Frege finiteness is ordinary finiteness since current subsets and graphs are unrestricted, and the ordinary numerals form an admitted inductive family.

## Root Barcan

All root observations are onto the full domains at their targets. For $g_i$ specify an arbitrary desired subtree at that one exceptional $i$. Use the given subtree after an ordinal word first reaches $i$, ignoring all preceding letters, and repeat a fixed root record until then. At nonexceptional first letters the whole restriction is unchanged. This is an allowed table. Thus the maps $x\mapsto x_w$ are onto by finite composition.

To prescribe $a_{i,s}x$, prescribe its root ancestor as $x_i$ by the preceding construction. Prescribe the **one** tree $U^x(\epsilon,i,-)$ to give the exact current extensions and the specified forecast classes along the prefixes of $s$. At the empty prefix start with a representative of its required forecast. At each next letter replace the entire subtree there, using the required current extension and a representative of the next forecast. This changes each earlier forecast only in the subtree of a single immediate child, which does not change that class. Continue down the finite path. Use those same root data until the exceptional ordinal letter $i$ occurs, as above. This proves surjectivity, including on nongeneric numerical paths. Products of these maps are onto. Hence so are all $a_{i,s}x_w$.

This verifies the exact lifting condition above, with no surjectivity
assumption on entrances at positive heights.

## Necessary Finite Inextensibility

At a positive height use the [two return tests](descending-star-returns.html) for the cofinite filter on first letters. On coherent representatives $jh_nF=F$ and the same holds for all argument tuples. For a missing lift, take the child tester full except at the parent's current row, where it omits the missed tuple. All current members upstairs necessarily pass, as the projected tuple is different at that row and every other tested row is full. In the parent tester omit the chosen child tuple only in its direct first-letter row, with all deeper rows and all lower data full. Each original tuple passes on a broad tree obtained by deleting just the exceptional first letters for that tuple. All required omissions are admissible even under countable support, since one can take the union of the supports of the countable list. This proves Finite Inextensibility and Finite Weak Rigidity at positive heights. The latter bound need not pass to the root.

Apply the second observation above. Every first forecast has
positive height, so the finite bound transfers to the root. Hence
Finite Inextensibility holds necessarily.

The scalar domain is infinite, for instance by varying just the first exact tree at the root and repeating this record at every ordinal word. All positive sites project onto it as well. Thus Finitude fails. At the root the full scalar property is weakly rigid by BF, so Finite Weak Rigidity fails. At positive sites the same property is inextensible if BF is necessary there, so necessary BF at the root cannot follow from the construction.

## Further consequences and a symmetric variant

The preceding model will be called **full**. For the second version use countable supports and delayed permissions as follows. This argument needs only countable initial segments, so here the first indices are $I=\omega_1\times\mathbb Q$ in lexicographic order. Every open final segment is transitive under the automorphisms fixing all earlier points, including the lower endpoint. Indeed for two points above the endpoint choose an upper bound for both. The interval between these outer bounds is countable dense without endpoints, and back-and-forth gives the required automorphism, extended by identity. Replace the ordinal letters by $(b,d)$ with $b\in I$ and $d=0,1$. Use order automorphisms carrying the doublets along, and independent flips of the two colors at finitely many indices. Write $\pi_b$ for the flip at $b$. The group acts by reindexing root words and tree labels and relabeling arguments in their extensions. At positive sites it acts on the parent and on arguments of current and forecast extensions, leaving the numerical indices fixed. A support is a countable set of first indices fixed pointwise, including fixation of both colors there.

Use countably supported entities throughout. At positive sites require supported current extensions and representatives with supported entries. This costs at most countably many supports, as numerical words form a countable set. At $R$ require the whole exact table supported. In addition require at every node $w$, for every $b$, some $v>b$ such that
\[
 \pi_b x_{wi}=x_{wi}
 \quad\text{for every letter } i=(j,d)\text{ with } b<j\le v .
\]
This is invariance of the whole residual table. The witnesses need not be chosen equivariantly. Root suffix stabilization is unchanged.

Every supported current extension can still be used. Put it at the root with empty numerical trees, sending all letters at or below a bound strictly above its support to bottom, and repeating the root for the remaining letters. At most countably many letters are exceptional. The permission condition holds below the bound by using the bound as endpoint, and above it by invariance. Positive sites retain arbitrary supported current extensions. All countable sets are supported. All the term operations are equivariant. For a particular $w,b$ intersect the finitely many protection intervals for the free parameters. On this interval they all have $\pi_b$-fixed residuals, so the transported output has fixed residuals, including on abstracts by equivariance over the full admitted target domains. This verifies the extra condition in the preceding proof of C.

For surjectivity, still specify any desired subtree at a single exceptional letter $i$. Use empty current data and the desired attached tree at that letter, with other attached trees empty. The record consisting of these data, $i$ and the desired subtree has countable support. Take a bound strictly above that support. Below and at the bound, letters other than $i$ lead to bottom. Above the bound repeat the record. For any $b$ below the bound take the protection interval short enough to avoid $i$ if its first index strictly exceeds $b$. For $b$ at or above the bound use invariance. This works also for the prescribed finite grafts for $a_{i,s}$. Thus full local BF still holds. The Finite Inextensibility proof uses only countably many additional supports and the full lower data, so it proves the same necessary sign.

**Shared calculations.**

* Both structures have standard Frege numbers. As in [delayed labels](delayed-labels.html), current full availability on countable fields makes all admitted Peano structures standard. The stabilizer fixing the structure fixes every number, then every real by extensionality. All finite-arity relations on those numbers and reals are admitted. Copies of the real field at $t$ are available by varying bits on a single numerical tree of some fixed letter at $R$, using an initial bound as for surjectivity if needed, and using the resulting root values as parents at higher sites. This proves Necessity of Second-Order Analysis. Analytic Necessitism fails by Finite Inextensibility.
* Positive-height BF at $t$ actually fails. Use distinct scalar arguments $p_n$ there, and the tester with current extension full, lower data top, whose forecast on $nu$ deletes exactly those arguments returning in $1+|u|$ steps to $p_n$. Every fixed original argument necessarily passes, yet a failure exists at every first letter. This gives failure of necessary BF. Uniform signature B holds. Every height has access to every height via a return to $R$ and an exact observation, and closed uniform sentences depend only on the height.
* Every nonzero root relation splits. Choose any occupied coordinate with ordinal word $w$. With $i$ fresh so that $x_{wi}=x_w$, the corresponding coordinate at $wi$ is also occupied. Intersect with the scalar testing occurrence of $i$ in the ordinal word of a coordinate, and with its complement. This scalar is admitted. Its two states are unaffected by every color flip except possibly at the index of $i$, and at that index the test would still mention $i$ after a low letter. For the symmetric model use the **color-blind** test of occurrence of either letter with that first index, choosing the index fresh from both the word and the exceptional set. Both resulting pieces are nonzero. Thus Atomlessness holds at the root. Yet a scalar self-atom exists. Take one fixed letter $i$ in the full model, or its whole doublet in the symmetric one. Put the only ones at $U(w,i,\epsilon)$ for those selected letters whenever $w$ has avoided the selected letters. After occupation the height-one image is true only in its current bit, with bottom parent and empty forecast, so an atom. This refutes Self-atoms are atoms at $t$.
* Boolean Completeness fails at $t$. Color the uncountable index order in two cofinal colors (use $\omega_1$ in the full case). For each index of the first color take the scalar testing that the minimum index occurring in the nonempty ordinal word of a coordinate is that index, ignoring all doublet labels. These are allowed since only countably many letters can change the current state at each word. The family is admitted since its current predicate may be arbitrary in the full case. In the symmetric case use instead a countable family as shown below. For the full case every upper bound is true at the empty word, since it must repeat at cocountably many one-letter words and thus at one of the first color. It is then true also at a one-letter word of the opposite color. Subtract that minimum-index event, preserving every comparison.
* For failure of Weakly Inextensible Comprehension, let $x_i$ be the scalar initially top that becomes bottom forever as soon as the ordinal word contains the index $i$, ignoring doublet labels. Thus at every exact coordinate it tests avoidance in the ordinal word, independently of the numerical tree. The whole family $D$ is admitted, invariant in the symmetric version. If $F$ names $D$, take a letter with fresh first index $i$ such that $g_{(i,d)}F=F$ (write $g_i$ in the full model). The tester with current extension omitting just $x_i$ after the first occurrence of index $i$ in the ordinal word, otherwise full, and with all exact positive extensions full, is admitted. For each fixed member of $D$ its image after that occurrence is bottom or another $x_j$, never $x_i$. Thus all members necessarily pass. But the image of $F$ at the selected single-letter word still contains $x_i$. This rules out weak inextensibility.
* Functional Choice fails. Use two scalars $x_i,\bot$ with identical images after the corresponding single letter. A current serial graph may prescribe top on $x_i$ and bottom elsewhere. Transport of application prevents any operation realizing these outputs.

**Modal signs at the root.** The arguments use only countably supported color-blind tests.

* Every truth $p$ is two-hat necessary. Take as $q$ the scalar true at root words avoiding all the countably many indices that can change the whole table of $p$ at the first step. Put it false throughout the positive coordinates. In the symmetric variant this scalar is color-blind, and unrestricted except for those countably many exceptional labels. If $Dq=\Diamond_{\ne}q$ holds, then $q$ is possible. At any root word at which $q$ is possible, no excluded index has occurred, so $p$ holds. At a positive site $Dq$ fails. Take the fresh truth with just its current bit set, top extension there and all lower and forecast data bottom. Whenever the transported $q$ holds, the move must have returned all the way to the root, permanently losing this fresh truth. This proves $\Box(Dq\to p)$.
* The scalar true precisely at root words is not ND-necessary. For any guard true at the root choose $i$ fixing it under $g_i$. Then $a_{i,\epsilon}$ loses the scalar, but the return restores the guard. Hence two hats do not imply ND-necessity.
* A scalar testing even parity of the occurrences of one specified first index at root words, false at positive coordinates, refutes McKinsey. From any observation one may return and attain either parity. It also refutes Irrecoverability. At each true occurrence take the fresh truth testing avoidance of that index in the future ordinal word, and take two successive steps at that index. The first loses parity and the second regains it, with the fresh truth permanently lost. For failure of .2 take the two permanent outcomes according as the first hit on two specified indices is one or the other. Each has a permanently true occurrence and they are disjoint. All these tests are finite-state changes with a finite exceptional alphabet.

**Full version.** Take one well-order at each height, read at every coordinate of that height. This gives Modal Well-Ordering and all ordinary current choices throughout. The pointwise union of countably many root tables is admissible by taking the union of countably many exceptional sets at each word. This proves Countable Boolean Completeness for all root relations.

**Symmetric version.** For $d=0,1$ at $b$ and $c>b$, take the scalar $q_{c,b,d}$ with only bits $U(w,(b,d),\epsilon)$ set when all first indices in $w$ exceed $c$. It is supported by $b,c$, stabilizes except for a countable initial segment and satisfies the permission condition by using $c$ at $b$. The admitted current set of all $q_{c,b,d}$ for $c>b$ with $b,d$ fixed has no equivariant choice of name at a fresh $b$. Indeed a transversal would name that set by $Z$ fixed by all order automorphisms fixing the initial segment through $b$, because both the set and the transversal's extension are fixed. For a high index $j$ we have $g_{(j,0)}Z=Z$. Move $j$ into the open protection interval above $b$ by such an automorphism. The moved letter still fixes $Z$, so $Z$ itself is $\pi_b$-invariant, contradicting its current extension.

For Intensional Choice take a necessarily inhabited predicate with constant root-word extension $\{q_{c,b,0},q_{c,b,1}\}$ for fixed $c>b$ and with the singleton top at every positive observation. It is admitted and color-blind. A selecting predicate has a residual fixed by $\pi_b$ just above $b$, hence cannot give a singleton subextension there. For Relational Choice use all root-word-constant predicates of this form with positive rows empty. Their membership relation is supported. A simultaneous selector on these inputs is defeated by a flip at a fresh $b$.

Finally, take $c_n\downarrow b$ with $c_n>b$ and the countable family $q_{c_n,b,0}$. Any upper bound $Z$ is fixed after a letter $(j,0)$ in the following sense: the residual after this letter is invariant under $\pi_b$ for some $j>b$. Choose $n$ with $c_n<j$. Then $g_{(j,0)}Z$ dominates $q_{c_n,b,0}$ and by this invariance also $q_{c_n,b,1}$. Hence the original bound has bit one at $U((j,0),(b,1),\epsilon)$. Delete the subevent of $q_{c_n,b,1}$ requiring at least one occurrence of first index $j$ in the ordinal word. It is admissible, removes this bit and never affects any comparison. Thus even Countable Boolean Completeness at $t$ fails.
