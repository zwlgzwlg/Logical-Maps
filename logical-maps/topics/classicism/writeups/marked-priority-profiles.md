# Marked priority profiles

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.

**Claim.** One model of C satisfies every instance of necessary Finite Weak Inextensibility. Yet Relational Choice, Transversal Choice and Transversal all fail, and there are infinitely many propositions. Work in ZFC. The proof is in ordinary mathematics. It combines the priority profiles of the Classicism map with a finite set of markers for each profile.

The main difficulty is necessity. A tester witnessing failure of weak inextensibility must pass every fixed tuple even after arbitrary changes of marker row. Finitely many markers per tuple make this possible. On the other hand, each marker can record a countable support, which is enough for the infinitely many omissions made by the tester.

## Domains

Let $B$ be uncountable. On $B\times\mathbb Z$ take the group $G$ of all maps $(b,k)\mapsto(\pi b,k+z_b)$ for permutations $\pi$ of $B$ and arbitrary integers $z_b$. A support is a countable set of points in this product, fixed pointwise. A marker is a sequence of such points. Put
$$
 A=(B\times\mathbb Z)^{\mathbb N},\qquad
 \mathcal L=\operatorname{Fin}(A)\cup\{A\}.
$$
Take intersections as the marker operation. For finite $L$, write $G_L$ for the subgroup fixing each marker in $L$ entry by entry.

Use words in $H_{i,n},R_i$ with $i,n\in\mathbb N$, each letter of index $i$. Use one individual fixed by all operations. For the relational type $\sigma_1\cdots\sigma_k t$, form $D=\prod_m D_{\sigma_m}$ with the diagonal group action, using the types already constructed. For $k=0$, $D$ is a singleton. A raw profile $P$ takes $(w,F)$ to a subset of $D$, for words $w$ and $F\in\mathcal L$. Write
$$
 P_{u,L}(w,F)=P(uw,L\cap F),\quad P_u=P_{u,A},\quad S_LP=P_{\epsilon,L}.
$$
Admit all profiles with these properties.

1. Some **one finite core** $E\subseteq A$ works for every word, so $P=S_EP$. For finite $F$, the row $P(w,F)$ is $G_F$-invariant.
2. At every residual $Q=P_w$ there is a natural cutoff $c$ such that $Q_l=Q$ for letters of index above $c$.
3. At every such $Q$, $Q_{H_{i,n}R_i}=Q$ and $Q_{H_{i,n}l}=Q_{H_{i,n}}$ for every letter $l$ of index greater than $i$.

All equations are exact on raw profiles, including all future words and marker rows. The group acts by $(gP)(w,F)=g[P(w,g^{-1}F)]$. This preserves the conditions and sends cores to their images. All residuals and marker shifts remain admissible. In particular $S_LP$ has core $L\cap E$ and its finite rows are invariant since the row at $F$ is already invariant over $L\cap F$. The action satisfies $gS_L=S_{gL}g$ and commutes with priority residuals. The entries of $E$ support the whole profile by evaluating at $F\cap E$.

A broad tree contains $\epsilon$, is prefix closed and at each retained word retains every return and, for each $i$, all but finitely many $H_{i,n}$. Identify profiles agreeing on **all** marker rows at all words of some broad tree. These classes form the domain at this type, with current extension $\operatorname{ext}([P])=P(\epsilon,A)$. Finite intersections and continuation trees at retained words are broad. Thus at each retained $w$, equivalent representatives agreeing on the tree yield identical classes after shifting by $(w,L)$ for every $L$. The group, all $S_L$ and each $R_i$ descend to classes. For fixed $i$ the sequence of entrance classes is independent of representatives up to finitely many exceptions. No individual entrance is assumed to descend.

Every supported current extension has a name. Choose one marker listing the support, with repetitions if needed, and put the prescribed extension on all rows containing this marker, empty elsewhere. For empty support a constant profile suffices. In particular singleton predicates distinguish unequal classes.

## Interpretation of C

For a finite raw environment $a$, let $[a_{w,F}]$ be the tuple of shifted classes. For any equivariant rule $f$ taking the parameter classes to subsets of an argument domain, the table
$$
 (w,F)\longmapsto f([a_{w,F}])
$$
is admissible. The union of the parameter cores suffices. The finite-row stabilizer fixes all shifted parameters, so fixes the output row by equivariance. Cutoffs at each word combine by finite maximum, and the two entrance equations hold on all parameters and every suffix. Replacing representatives preserves the class by finite intersection and continuation.

Variables use their raw representatives. Logical constants have invariant constant profiles for the ordinary current truth tables, diagonals and quantifiers on the entire domains. For example the universal quantifier at $\sigma$ has current extension $\{Y:\operatorname{ext}(Y)=D_\sigma\}$. Leibniz identity coincides with equality of classes by the singleton predicates. Interpret all nonlogical names uniformly by the sole individual and top at relational types. For application and abstraction let $v=[a_{w,F}]$ and take the following rows.
$$
\begin{aligned}
P_{MN}(a)(w,F)&=\{\bar z:(\llbracket N\rrbracket_v,\bar z)\in
 \operatorname{ext}(\llbracket M\rrbracket_v)\},\\
P_{\lambda x.M}(a)(w,F)&=\{(b,\bar z):\bar z\in
 \operatorname{ext}(\llbracket M\rrbracket_{v[x:=b]})\}.
\end{aligned}
$$
These current rules are equivariant by induction. Equal outer parameter classes at a retained word and row work for all bound arguments at once. No infinite intersection of broad trees occurs.

Concatenation and intersection give $P_M(a)_{u,L}=P_M(a_{u,L})$ on raw terms. Substitution follows by induction using this identity under binders. The two displayed rules give β and η at each word and row, including for a variable by $\operatorname{ext}([P_{w,F}])=P(w,F)$. This validates H with ordinary classical truth and unrestricted quantification over the completed domains. An H-theorem of equivalence holds at every shifted assignment and all bound arguments, so the corresponding abstracts have identical raw tables. This gives Logical Equivalence and C.

Since box is identity to top, for raw representatives we have
$$
\begin{aligned}
\Box X[a]&\iff [a_{w,F}]\in X(w,F)
   \text{ for all }F\text{ at every node of some broad tree},\\
 P\le X&\iff P(w,F)\subseteq X(w,F)
   \text{ for all }F\text{ at every node of some broad tree}.
\end{aligned}
$$
Every closed sentence has a constant profile. Every true closed instance therefore holds necessarily.

Frege finiteness agrees with external finiteness of current extensions. Zero tests emptiness and successor deletes one tuple, so the standard numerals count exactly by induction. Their denotations all belong to every inductive property, and their set is itself an available inductive property since it is invariant under $G$. This also treats the empty tuple.

## Finite Weak Inextensibility

Let $P$ have infinite current extension $U$. Fix $j$ above its cutoff, so $P_{H_{j,n}}=P$ for all $n$. Choose $b_n\in U$ so for every fixed raw tuple $a$,
$$
 [a_{H_{j,n},A}]\ne b_n\quad\text{for all but finitely many }n.
$$
Indeed let $r$ be the return $R_j$ on tuple classes. If $r[U]$ is infinite choose the $b_n$ with pairwise distinct returns. A hit would require $[a]=r(b_n)$. Otherwise take an infinite fibre of $r$ in $U$, let $u$ represent its common return and choose $b_n$ in the fibre different from $[u_{H_{j,n},A}]$. A hit then requires $[a]=[u]$, so the respective entrance sequences agree eventually.

The crucial stronger conclusion is
$$
 \forall a\quad\text{for all but finitely many }n\quad
 \forall L\in\mathcal L\quad [a_{H_{j,n},L}]\ne b_n.                 \tag{1}
$$
Indeed $S_La$ has only finitely many possible **raw** values as $L$ varies, since it depends just on $L$ intersected with the finite union of the tuple's cores. Apply the first conclusion to those values and use commutation of the two shifts.

Choose a single marker $d$ listing the union of countable supports for all the tuples $b_n$, padding if necessary. Define a tester $X$ by a stack with base cutoff $j$. At a live state, higher indices stutter. An effective $H_{i,n}$ pushes a frame of cutoff $i$ remembering its predecessor. An effective $R_i$ pops a matching top frame, and goes to an absorbing full state if none matches, including at the base. Output the full tuple domain except when the exposed frame is a push $H_{j,n}$ directly over the base and $d\in F$. In that case omit $b_n$.

This profile has core $\{d\}$ and invariant finite rows. Push and matching return undo each other, even when both stutter. Immediately after an entrance of index $i$ all larger indices stutter. Thus the stack satisfies all raw laws.

Fix a raw tuple $a$. At every retained base node $w$ delete only entrances $H_{j,n}$ where $[a_{wH_{j,n},L}]=b_n$ for **some** $L$. This deletes finitely many by (1) applied to $a_w$. Elsewhere retain every child. Store the entire raw tuple immediately after each push. While the frame is exposed, higher letters preserve that tuple exactly by the entrance law. Nested matched pushes restore it exactly by the return law. An effective mismatch goes permanently to full output. At the base, higher letters can change the tuple, which is why the test is repeated with $a_w$ at each visit there. Thus every re-exposure of an omission frame uses exactly the raw tuple that passed at the original push, with every marker restriction still passing. This proves $\Box X[a]$ for every fixed tuple.

At every one-letter node $H_{j,n}$ with marker row $A$, the tuple $b_n$ belongs to $P$ and is omitted by $X$. Hence no broad tree witnesses $P\le X$. The infinite relation is not weakly inextensible. This proves every closed instance of Finite Weak Inextensibility, hence also its necessitation.

## Failures of choice

For each $(b,k)$ let $q_{b,k}$ be the proposition testing whether the constant marker with value $(b,k)$ belongs to the marker row, independently of the priority word. These propositions are distinct already at the empty word and different marker rows. They transform exactly like the points. In particular $t$ is infinite, necessarily.

**Transversal at argument type $t$.** Put $U_b=\{q_{b,k}:k\in\mathbb Z\}$. It has a predicate name by the supported-extension observation. No predicate name $Y$ for it can be fixed by the unit translation $g$ in block $b$. Take a finite core $E$ for one representative. On classes $S_EY=Y$. If $gY=Y$ then $S_{g^nE}Y=Y$ for all $n$, hence $S_{E\cap g^nE}Y=Y$. For large $n$ the intersection has no marker mentioning $b$, because each such marker has infinite orbit and $E$ is finite. Thus $Y$ is supported by the entries of markers missing $b$. Swapping $b$ with a fresh block would fix $Y$ but change its extension, a contradiction.

A putative property of predicates selecting one name per current extension has countable support. Choose $b$ outside all its supported blocks. The translation fixes the selecting property and preserves $U_b$ as a set, forcing the uniquely selected name to be fixed. This is impossible. Coextension is an admitted equivalence on predicates, so Transversal Choice fails at $tt$ as well.

**Relational Choice from $tt$ to $t$.** Given a predicate, request any current member if it has one, and allow every proposition otherwise. This invariant serial relation has a constant profile. A functional subrelation has countable support. Choose two blocks $b,c$ outside it. The predicate $\lambda x.(x=q_{b,0}\lor x=q_{c,0})$ is fixed by swapping these blocks with zero translations, by equivariance and the symmetric formula at every row. The two possible answers are exchanged. This rules out the functional subrelation, and also rules out Modalized Relational Choice since the request is necessarily serial.

The failures hold together in the same model. Its failure of Relational Choice makes it distinct from the two-stack-bottoms separation.

The singleton individual domain refutes Infinity and Potential Infinity there, as in [[priority-profiles]]. The interpretation of all relational names by top also refutes Independence, since a relational name agrees necessarily with a pure top term of the same type.

## Marker splitting and choice

The propositional splitting and self-atom arguments are due to GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. The extension to all arities and the further arguments below are due to GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.

For a nonbottom proposition $[P]$, fix a finite core $E$ and a marker $d\notin E$. The bit $M_d(w,F)$ testing $d\in F$ is independent of the word and has core $\{d\}$. Splitting $P$ by this bit and its complement preserves the priority laws and finite-row invariance, with core $E\cup\{d\}$. Every broad tree contains a word $w$ with $P(w,F)$ true for some $F$. At this same word $P$ is true on both finite rows $F\cap E$ and $(F\cap E)\cup\{d\}$. Thus both parts are nonbottom. This proves [[atomlessness]], and hence its necessity by constancy of closed sentences.

The same split works at every relational type, since both rows retain the entire nonempty extension at $w$. A self-atom would require a broad tree on which every instantiated residual is an atom. Each residual belongs to the very domain just shown to have no atoms. Thus the table would be empty on all rows of that tree, contradicting nonbottomness. In particular [[self-atoms-are-strong-atoms-t]] holds vacuously.

For [[intensional-choice-r]], take the constant predicate table with extension $\{q_{b,k}:b\in B,\ k\in\mathbb Z\}$ from the choice argument above. This set is invariant under $G$ and inhabited on every row. A necessarily uniquely instantiated subpredicate would have to give a singleton subset at $(\epsilon,\varnothing)$, since both the inclusion and uniqueness trees retain this observation. The row must be invariant under $G_\varnothing=G$, yet translation moves every candidate. This refutes the instance at argument type $t$.

## Modal behavior

For a true proposition $[P]$ with core $E$, start the tester's stack at a root cutoff of $P$. Call its absorbing state dead. Let $q$ test that the stack is at its live base and $E\subseteq F$. This gives an admitted profile with core $E$. Whenever the stack returns to its live base the whole priority residual of $P$ is restored. Higher letters stutter at the base, higher letters after a push stutter by the entrance law, and each matching return restores the saved residual, inductively through nested frames. If $E\subseteq F$, the marker restriction also preserves $P$.

At any word and row where $P$ is false, a dead stack or a missing core marker makes $q$ permanently false, since marker rows combine by intersection. Then $\top$ witnesses $\Box_{\ne}\neg q$. Otherwise a frame is exposed. At its cutoff start a fresh stack with no marker requirements and let $v$ test that this stack lives. While live it tracks the new frames above the old one. An effective mismatch or the return removing the old frame kills the fresh stack permanently. Hence $v\land\Box(\Diamond v\to\neg q)$ holds there. This gives $\Box(\Diamond_{\ne}q\to P)$ on the full tree, so the initially true $q$ witnesses two-hat necessity. The universal closure is necessary.

Let $a$ test even parity of the number of index-zero letters, ignoring markers. Each matching pair toggles twice or never, and higher letters stutter. Thus $a$ is admitted and initially true, hence two-hat necessary. At every first $H_{0,n}$ with the full marker row it is false, but any initial truth $u$ is possible there by the compulsory $R_0$ with the full row. No broad tree witnesses $\Box(\Diamond u\to a)$, so $a$ fails ND-necessity. A further $R_0$ toggles parity at every node, giving $\Box\Diamond a\land\neg\Diamond\Box a$ and refuting [[mckinsey]]. Wherever $a$ is true, take the fresh truth that a cutoff-zero stack lives. Two successive $R_0$'s lose and regain $a$ while making that fresh truth permanently false, refuting [[irrecoverability]].
