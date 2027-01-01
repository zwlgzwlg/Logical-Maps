# Elementary embeddings and the consistency strength of failures of comprehension

OpenAI Codex, prompted by Daniel Kodsi (forcing construction, finite bounds and set extraction, 26 December 2026). GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi (elementary returns and separated labels, 31 December 2026). Consolidated by GPT-6 (OpenAI), prompted by Daniel Kodsi.

**Upper bound.** Assume in addition to ZFC that there are elementary maps of rank segments with arbitrarily many initial inaccessible critical iterates in the domain (§2). We give conditional counterexamples to **85 implications**. Two set models of Classicism refute the implications in §1. Both have necessary Boolean Completeness at all relational types. One changes the answer to the continuum hypothesis. In the other, every closed pure sentence has a settled answer, yet Inextensible Comprehension fails. Section 14 adds 25 implications to the 60 in §1, including two concerning the relational Barcan formula. The lower bound applies to all 85.

**Lower bound.** In ZFC, the existence of a set countermodel to **any one** of these implications yields a set model of ZFC with an ineffable cardinal. The lower bound concerns arbitrary countermodels, including ones built quite differently from either construction. In particular, if ZFC is consistent, ZFC cannot prove the existence of even one such countermodel. The optimal strength between these bounds remains open. The lower bound by itself proves no implication in C.

## 1. The conditional refutations

Use the relational types of Bacon and Dorr, *Classicism*, §§1.1, 1.3 and 3.5. All schemata range over their full stated type ranges unless a subscript restricts them. A box applies to each closed instance. We use the following abbreviations.

* BC, WRC, IC and RC stand for Boolean Completeness, Weak Rigid Comprehension, Inextensible Comprehension and Rigid Comprehension. TR is Tame Rigidity. RP and WRP are Rigid Power and Weakly Rigid Power.
* FC, Rel, TC and MRel stand for Functional Choice, Relational Choice, Transversal Choice and Modalized Relational Choice. MWO is Modal Well-Ordering. CWP is Converse Witnessed Possibility.
* At is Atomicity, SA is Strong Actuality, NCH is Non-contingency of the Continuum Hypothesis and NSA is Necessity of Second-Order Analysis.

The table specifies 60 individual implications. Take one alternative in each parenthesis, independently, and one conclusion at a time. Model F is constructed in §3 and model E in §4. The last column counts the choices in each row. Each construction covers 40 of the implications, including 20 common to both.

| Premises | Failed conclusions | Model | Count |
|---|---|---|---:|
| FC and ($\Box$BC or $\Box$WRC) | IC, RC, TR, WRP, RP, At, $\mathrm{At}_t$, NCH, NSA | F | 18 |
| Plenitude, $\Box$Rel and $\Box$BC | At, NCH | F | 2 |
| (MWO or MRel or $\Box$Rel or $\Box$TC) and ($\Box$BC or $\Box$WRC) | IC, $\Box$IC | F, E | 16 |
| (Rel or TC) and ($\Box$BC or $\Box$WRC) | IC | F, E | 4 |
| CWP, $\Box$Rel and (BC or $\Box$BC or $\Box$WRC) | $\Box$IC | E | 3 |
| CWP, Rel and (BC or WRC) | IC | E | 2 |
| $\Box$SA, $\Box$Rel and ($\Box$BC or $\Box$WRC) | $\Box$IC | E | 2 |
| $\Box\mathrm{At}_t$, $\Box$Rel and $\Box$WRC | $\Box$IC | E | 1 |
| CWP, Rel and (BC or WRC or $\Box$WRC) | RC, $\Box$RC, TR | E | 9 |
| CWP, TC and (BC or WRC or $\Box$WRC) | RC | E | 3 |

For the positive premises common to several rows, MWO gives each type a single order that well-orders the entire local domain at every visit. Selecting the least witness there gives MRel, $\Box$Rel and $\Box$TC. For TC take the least element in each equivalence class. FC includes Plenitude. Failure of IC implies failure of $\Box$IC, RC and $\Box$RC. In the presence of WRC it also implies failure of TR, since TR makes each weakly rigid copy rigid. Failure of $\mathrm{At}_t$ entails failure of At.

We use $X\le Y$ for necessary inclusion, and **field** for a current extension on tuples, including the empty tuple for propositions. A weakly rigid copy of a field $E$ has extension $E$, necessarily accepts each member of $E$, and lies below every test necessarily accepting each member of $E$. The last clause is weak inextensibility. A rigid copy satisfies both the persistence and weak inextensibility tests at every visit. IC asks only for a copy that is weakly inextensible at every visit. Two weakly rigid copies of the same field bound one another, so are identical.

## 2. The upper hypothesis and the finite cost of a model

For every ordinary finite $n$ assume an elementary embedding
$$
 j:V_\alpha\longrightarrow V_\beta
$$
with critical point $\kappa$ such that $\kappa_i=j^i(\kappa)$ exists, is inaccessible and is below $\alpha$ for $0\le i\le n$. Different $n$ may have different witnesses. For $i<n$, relativizing formulas to the indicated sets gives an elementary map $V_{\kappa_i}\to V_{\kappa_{i+1}}$ by restriction.

For example, it suffices to have $m$-huge embeddings for arbitrarily large finite $m$. In this convention an $m$-huge embedding $j:V\to M$ has transitive target closed under $\kappa_m$-sequences and set restrictions on the bounded domains in use. The nonprincipal $\kappa$-complete ultrafilter $\{A\subseteq\kappa:\kappa\in j(A)\}$ makes the critical point measurable and hence inaccessible. If $\kappa_i$ is inaccessible then $M$ regards $\kappa_{i+1}$ as inaccessible. Closure supplies all potential smaller cofinal sequences and subsets of smaller ordinals, so $\kappa_{i+1}$ really is inaccessible. By rank induction and closure, $M$ contains every set of rank below $\kappa_m$, each smaller rank having size below $\kappa_m$. Take $\alpha=\kappa_{m-1}$ and $\beta=\kappa_m$ for $m>n+1$.

**Bounded maps.** In both constructions $j$ operates only on bounded data. For any set $B$ of data in a rank $V_{\kappa_i}$ we can also use the graph of $j$ on $B$, a subset of $B\times jB$. Reserve another rank when taking a restriction on a whole rank segment. For a shifted calculation use $j^l(j\upharpoonright B)$ on $j^lB$. These maps agree on overlaps by transfer of the restriction identities. They act on *all* arguments of the shifted domains. Agreement on image arguments alone would not justify the quantifier and abstraction clauses.

**Compactness.** Use a many-sorted first-order presentation of the type domains, application, current truth and the operations interpreting terms on assignments to their free variables. Include the term clauses, the C axioms and the desired signed sentences. For failure of a schema fix the particular failing instance exhibited below. Necessity of a proposition tests identity with top. Close any finite selection under the needed argument types, subterms and finite H derivations used for Logical Equivalence. Both descriptions below realize each such selection. Ordinary first-order compactness then supplies a set model for the whole list in each construction.

For F we also use separate sorts for the levels of an action interpretation. At each level there are points with their carriers, and between successive levels there are edges with their maps. Include commutation with each edge and detection of distinct relations on some tuple at distance at most two. Level indices are external and there is no last-level axiom. A finite selection requires finitely many levels plus room for detection. In the resulting model take finite paths, including identity paths, as arrows. Each relation gives its extension on every such path, on all arguments at the endpoint. Detection makes this representation injective. Commutation gives the application and abstraction clauses for profiles, and truth on every path is equivalent to identity with top. E can be verified directly in the term presentation.

In either construction interpret any individual constants by $0$ and all relational constants by top. Distinct symbols can denote the same object. We specify application on a tuple by successive sections in argument order.

## 3. Model F. A collapse with an intermediate Cohen extension

The model satisfies FC, MWO, $\Box$BC and $\Box$WRC. It fails IC, TR, RP, WRP, $\mathrm{At}_t$, NCH and NSA. The obstruction is that direct images need only contain the images of the old members, whereas elementary images can contain new members.

### The forcing and its lift

Write $e$ for the rank embedding of §2 in this construction, reserving $j$ for the return between two local domains.

Let $P=\operatorname{Coll}(\omega,{<}\kappa)$, using finite partial assignments at $(\xi,n)$ of a value less than $\xi$, for infinite $\xi<\kappa$. Each condition is fixed by $e$, since it belongs to $V_\kappa$. In $e(P)$ split off $P$ and then a Cohen factor $Q$ adding $\mu=\kappa^{++}$ reals. For $\kappa\le\xi<\mu$ split possible values at each $(\xi,n)$ by a fixed bijection with $2\times\xi$, and use the binary coordinates. This is a product on a dense set. Write $D$ for the remaining factor and
$$
 R=V[G],\qquad S=V[G][H],\qquad R'=V[G][H][L]
$$
for the three readings, with successive generics for $P,Q,D$. The next root data are the $e$-images of the ground names for the first root data. For any old object $x=\dot x[G]$ of the bounded ranks in use put $k(x)=e(\dot x)[G,H,L]$. Each assertion on such names forced by a condition in $G$ holds on their images by elementarity and fixation of that condition. Thus $k$ is well defined and injective. On each old set its graph has a name, using a set of names for the members and the bounded restriction of $e$ to those names. In the middle reading use a $D$-name, with $G,H$ already supplied.

All name calculations use bounded ranks as in §2. The domain of a set name supplies covering names for potential members. For names forced to be members use mixtures over antichains. Subset names can record Boolean values on a set of covering names. This bounds each passage to sections, functions, quotients or subsets by elementary set operations and power sets. A separate bound suffices at each finite type and term.

### Domains and maps

Use $\kappa$ as individuals at $R,S$ and $\kappa_1$ at $R'$. The first map $h$ is the identity on individuals and the second $j$ is inclusion. Thus $jh=k$ on individuals. For a relation type let $A,B$ be its argument tuple domains at the first two readings. Include the empty tuple for propositions. Use
$$
 R_\tau=\mathcal P(A)\times\{Q\text{-names of subsets of }B\},\qquad
 S_\tau=\mathcal P(B)\times\{D\text{-names of members of }R'_\tau\}.
$$
Use names forced to have the specified sort and quotient by forced equality. This gives sets by the covering-name bounds above. Current evaluation uses the first row. Call the second coordinate of an $S$-object its tag. Form $R_\tau$ first from lower types, then use the image of its name for $R'_\tau$ when forming $S_\tau$. For $x=(E,U)$ set
$$
 h(x)=(U[H],\ \text{the name of }k(x)),\qquad j(V,z)=z[L].
$$
Thus $jh=k$. Every first map is injective since $k$ is injective. At the next root and beyond use successive elementary images of these prescriptions, including the bounded pieces of the embedding used to define the maps.

In detail, for each sufficiently large reserved rank $\theta=\kappa_i$ store $e\upharpoonright V_\theta$ and use $e^n(e\upharpoonright V_\theta)$ at stage $n$. The maps at a stage agree as the bound increases by transfer of restriction. For $x\in V_\theta$ their value at $e^n(x)$ is $e^{n+1}(x)$. Every required assertion about the next data, maps and forcing relations is the $e^n$-image of the corresponding bounded assertion at the first step. This includes assertions universally quantified over whole named domains, so they apply to new arguments as well. In particular the new map fixes conditions of the new initial collapse. It would be incorrect simply to reuse the original $e$ on new parameters.

### Terms and modality

Take a countable elementary hull in a sufficiently large regular $H_\Theta$ containing the individual bounded diagrams, their images and the forcing calculations, then take its transitive collapse. The universe notation above now refers to the corresponding bounded calculations in the collapse and its extensions. Start with a generic for the initial collapse. Take as arrows the successive generic extensions described above, including all choices of the next generic over the countable structure reached, identities and finite composites. All of the assertions below can be checked before taking the hull by forcing. Since the structure is countable, at every step any nonzero condition can be realized by a generic. Thus an inequality of names modulo forced equality gives an actual distinguishing observation. Only the data for fixed finite types and formulas need be transferred.

Applications at the first reading take sections in the two rows at the given argument and its $h$-image. At the second take a current section and the name of the next root application on the tags. For an abstract compute the current extensions of its body on **all** local inputs at the two readings. Give it at the first reading its current row and the name of the second extension on entered free parameters. At the second use its current row and the name of the next root abstract on the tags of its free parameters. This is recursion on terms. Both current extensions use just proper subterms, and the operation for the next root is the image of the operation just defined at the first. Logical constants use their ordinary current clauses, including whole equality and full local quantification.

For example, let $f_R(p,x)$ and $f_S(q,y)$ be the current truth functions of the body of an abstract, with free parameters first. The abstract at $R$ has first row $\{x:f_R(p,x)\}$ and second row a name for $\{y:f_S(hp,y)\}$. The one at $S$ has first row $\{y:f_S(q,y)\}$ and tag a name for the **entire** abstract at $R'$ on $jq$. In particular, entering the first abstract at $S$ gives the required first row, and its tag describes the abstract at $R'$ on $kp$. The lift of the first abstract is exactly that object. This argument also handles the empty tuple and hence formulas with quantifiers.

Projection to the next root commutes with term evaluation by the tag rules. For the first arrow the current extension is prescribed, and the tag agrees because $jh=k$ and the next root operations on $k$-images give the $k$-images of the first operations. This proves commutation on arbitrary parameters. It gives substitution by induction, testing the second row of an abstract on all local arguments and using the lifted first-root equation for its tag. The same section equations give beta and eta. Leibniz equality detects literal identity since current singletons are available. First-root differences are detected now or after some first arrow. Middle differences are detected now or after some second arrow, possibly followed by a first arrow. Thus equality of all observed extensions is exactly identity. These equations and the ordinary current clauses validate H. For Logical Equivalence, an H derivation of equivalence applies at every point and on every local assignment. Hence the two abstracts have equal extensions on all tuples at each observation. Detection identifies them.

The relation order at a root is inclusion now and forced inclusion on the next row, by comparing conjunction with its first operand. At a middle reading it is inclusion now and forced root comparison on the tags. A proposition at the root is necessary exactly when its current and forecast bits are both full. For a closed sentence its truth at the root and forced truth at the middle reading therefore give necessity. The same computation with assignments checks modal formulas, since necessity of a proposition is its equality to top.

### Choice, completeness and weak rigidity

All current sets and graphs in the respective universes are available. A root well-order now and a name for a well-order of the entire next domain give a necessary well-order. The well-order test concerns each current extension, so the two choices can be independent. For Functional Choice select actual whole outputs and prescribe the first and second rows of each chosen output at the input and its $h$-image respectively. The latter table exists uniformly under $Q$ because $h$ is a named injection. In detail, if the selected output at $a$ is $(E_a,U_a)$, the selector has current section $E_a$ at $a$ and a name for the section $U_a[H]$ at $h(a)$. Together these sections recover the selected object itself. Use empty sections elsewhere.

For a family at the root take unions on the current row and forced unions on the second row, indexed by the original family. At the middle reading take unions now and name the join of the evaluated family of tags in the next root. That root has the root completeness calculation by transfer. These are least upper bounds by the two order calculations. Complements give the meets, proving necessary Boolean Completeness at every relation type.

Write $K_E$ for the root relation with rows $E$ and the name of $h[E]$. It is weakly rigid. Each present instance is accepted necessarily by the root calculation. Any tester necessarily accepting each present instance contains both rows. At a middle reading use a current field $T$ and the tag naming $K_{j[T]}$ in the next root. This is a single name since evaluation of the tags on the set $T$ has a name. Each present member persists by the next root calculation. A tester necessarily accepting them must on every return necessarily accept every member of $j[T]$, so its tag contains $K_{j[T]}$. This proves the other weak inextensibility test, hence necessary Weak Rigid Comprehension. In either case the weakly rigid copy is unique by testing any two copies against one another.

### Failure of inextensible copies and scalar atomicity

Suppose $Y$ were an inextensible predicate with current field all the individuals. At the root it is weakly inextensible, hence $Y\le K_\kappa$. Its middle field $T$ is therefore contained in the direct image of $\kappa$. At that point use the weakly rigid copy of $T$ as a tester. It necessarily accepts every current member. But at the next root its current field is $j[T]\subseteq\kappa$, whereas the returned $Y$ has field $k(\kappa)=\kappa_1$. The individual $\kappa$ itself refutes the required inclusion. Thus Inextensible Comprehension fails. In particular $K_\kappa$ witnesses failure of TR.

The scalar algebra at the root is the product of two-element truth with the completion of $Q$. Below the scalar with empty current bit and full forecast there is no atom. Every nonzero part admits a further Cohen bit split. Thus Atomicity fails at $t$ and consequently the unrestricted schema fails as well.

### A rigid countable field with new subsets

Use the subset $\omega$ of the individuals. For every $a\subseteq\omega$ in the root, $K_a$ has exact images at every step. At the first step this follows from the direct image definition. On return $k(a)=a$ since the lifted map fixes the natural numbers and $\omega$, and the two rows of $K_a$ are both the same set of integers. Hence the entered copy at $S$ has the same integer extension $a$ and a tag for the corresponding $K_a$ at $R'$. At the middle reading even for a new real $a$ use the predicate with current field $a$ and tag naming the next $K_a$. Its images are again exact. To see rigidity with finite lookahead, test weak rigidity of the two displayed copies now and in the next row. At $R$ the two tests give rigidity by the root box calculation. At $S$ use weak rigidity there and the forced rigidity of the copy at the next root. Thus the argument also works for intermediate reals first appearing at $S$.

Take $F=K_\omega$. Consider the two predicates of $X$ given by $X\le F$ together with rigidity or weak rigidity respectively. Each present member of either power is weakly rigid, hence $K_a$ for its own current subset $a$ of $\omega$. At the middle reading a new Cohen real supplies a rigid subpredicate of the entered $F$ as above. It has no preimage among these members since the entrance leaves the old subsets unchanged. The weakly rigid copy of the root power's present field therefore necessarily accepts all its current members yet misses the new one on the next row. Both powers fail weak inextensibility already at the root.

### Second-order analysis

At $R$, $\omega_1=\kappa$ and CH holds. The collapse is $\kappa$-cc by thinning a family of finite domains to a sunflower with common root values. Every real name is equivalent to a nice name with bounded support, and inaccessibility bounds their number by $\kappa$. Each smaller infinite ordinal has become countable. In the intermediate extension the further ccc forcing adds $\mu$ distinct reals and preserves the cardinals, giving failure of CH. At type $et$ every subset of the individuals is a current extension, so both readings have enough labels to install a real structure. All sets of tuples are available as current extensions in the respective universes. For instance, encode a real by its subset of $\omega$ with empty second row, reserving disjoint labels for the natural numbers by a fixed tag. At $S$ one can equally use the empty return tag. The two presentations disagree on the second-order sentence expressing CH at the same type $et$. This refutes NCH and NSA. The argument makes no claim about first-order analytical sentences.

### Bounds for the construction

Inside one of the reserved inaccessible ranks, the bounded forcing, covering names, powersets, function sets, quotients and mixtures over antichains needed from data in that rank stay in it. For each fixed formula the forcing calculation uses quantification over the bounded carriers and their sets of covering names. Start above the initial collapse, Cohen factor and remainder. At a type, form the first domain from lower domains before taking its image for the return. For a term, compute the current bodies at both points before forming the first operation and its image on return tags. Each passage to an image or a restriction graph costs only finitely many further reserved ranks. This finite dependency order also covers the auxiliary relations and names in the verdict proofs. Shift the whole bounded calculation as many times as the finite list of edge, term and detection conditions requires. The countable hull can be taken after this assembly. Thus §2 applies.

## 4. Model E. Elementary returns

This model satisfies MWO, CWP and the necessitations of TC, Rel, WRC, BC, Strong Actuality and Atomicity. It fails IC and its necessitation, RC, TR and necessary Self-Atomicity at $t$. On an entrance the old individuals fill only a proper part of the new population. A local test can then omit a new individual on return, even though a predicate universal at the root has to return with that individual in its extension.

### The maps

Write $L$ for the image under $j$ of the embedding itself on bounded stocks. Precisely, on $jB$ use $L=j(j\upharpoonright B)$ for any sufficiently large set $B$. Use nested rank stocks $B=V_{\kappa_i}$ with spare levels. The restriction $j\upharpoonright B$ is elementary into $jB$ by relativization, so $L_B=j(j\upharpoonright B)$ is elementary from $jB$ into $j^2B$ by transferring that assertion for each formula. Larger stocks give the same maps on overlaps. In applying another $L$ to a function graph choose a stock large enough to include the original graph. The identities needed are
$$
 L(jx)=j(jx),\qquad j(L)(Lz)=L(Lz).
$$
The first evaluates the image of a function on the image of an argument. For the second take $z\in jB$ and $L_0=j(j\upharpoonright B)$. Then $L(L_0)=j(L_0)$ by the first identity. Apply both to $Lz$. Only set functions are being transferred.

Take $D_e=\kappa$. At a relation type with product $A$ of the earlier argument domains, take **all** tables $X$ indexed by pairs of ordinary natural numbers, with
$$
 X_{m,0}\subseteq A,\qquad X_{m,n}\subseteq jA\quad(n>0).
$$
The row at $(0,0)$ is current. Think of $(m,n)$ as $m$ returns followed by $n$ entrances. One return $b$ drops the first line, so $(b X)_{m,n}=X_{m+1,n}$. It fixes individuals.

For $l>0$ define the entrance $h_l:D\to jD$ at each type. It acts by $j$ on individuals. On a table $X$ the first $l$ lines of $Y=h_l X$ are
$$
 Y_{r,0}=X_{0,l-r},\qquad
 Y_{r,d}=L(X_{0,l-r+d})\quad(0\le r<l,\ d>0).
$$
The remaining lines are a copy of $jX$, starting at line $l$. Thus $Y_{l+r,d}=j(X_{r,d})$. All the displayed entries have the required sorts. For example $L$ takes subsets of $jA$ to subsets of $j^2 A$. Use the same letters for product maps.

The cancellation and concatenation laws are
$$
 j(b)h_l=h_{l-1}\ (l>1),\qquad j(b)h_1 x=jx,\qquad
 j(h_n)h_l x=L(h_{l+n}x)\quad(n,l>0). \tag{E}
$$
The first two follow by dropping a line. For the third, after dropping the first $n$ lines both sides are $L(h_l x)$. Before that, on line $r<n$ the zeroth entries agree at $L(X_{0,l+n-r})$. At column $d>0$ the two entries are $j(L)(Lz)$ and $L(Lz)$ for $z=X_{0,l+n-r+d}$. These are equal as above. The individual case uses $L(jx)=j(jx)$.

### Term interpretation

For a current body test $F(p,x)$ with bound tuple $x$ and parameters $p$, give the abstract the following rows
$$
 X_{m,0}=\{x:F(b^m p,x)\},\qquad
 X_{m,n}=\{z\in jA:j(F)(h_n b^m p,z)\}\quad(n>0).
$$
In a section of a given table use the corresponding argument $b^m x$ or $h_n b^m x$ at each row. The local calculations on proper subterms use literal equality, current truth, ordinary Boolean operations and quantification over the whole current domains. Propositions are the empty-tuple case.

More precisely the operation $T$ of any term satisfies
$$
 b(T(p))=T(bp),\qquad h_l(T(p))=j(T)(h_l p).
$$
For $b$ this follows by shifting the lines. Compare $h_l X$ with the image abstract evaluated on $h_l p$. After $l$ returns the parameters are $jp$, so the remaining table is $jX$. After $r<l$ returns they are $h_{l-r}p$, giving the asserted zeroth entry. With $d$ more entrances they are $L(h_{d+l-r}p)$ by (E). As $j^2(F)=L(jF)$, elementarity gives the row $L(X_{0,d+l-r})$ on the **whole** target domain. The same comparisons for sections use (E) on the supplied tuple as well. This proves the term induction, including evaluation with fresh arguments. The family $(h_n)_{n>0}$ can be used as one set parameter, since the embeddings fix the natural numbers.

Thus a section of an abstract computes substitution at each row. Conversely abstraction of sections recovers every extension since the current row after each indicated move is exactly the indexed row. Current singleton tests distinguish all objects. The current clauses give H, and H-equivalent bodies agree for all arguments in both the current calculation and its elementary image. Their tables agree, verifying Logical Equivalence. The scalar box tests all rows and relational order is coordinatewise inclusion. This checks C directly in the algebraic presentation. The argument uses the maps to calculate the rows of terms without presupposing an action frame.

### Verdicts

Take zero and top constants. Every true pure closed sentence holds on all rows by the term calculation and elementarity. If an instance on the given constants is possible, so is the pure existential closure of the matrix. If that closure were false, its pure negation would be necessary. This proves CWP with the signature side conditions of the map. All current relations are available, giving Rel and TC at all types. The Boolean algebra at each relational type is a product of full powersets. Coordinatewise unions give joins, and every nonempty table has a subtable with just one tuple at one coordinate. This gives BC and Atomicity. For Modal Well-Ordering choose an arbitrary well-order $O$ of the type in column zero on every line and $j(O)$ at every positive column, since the well-order test is local to each extension.

The true singleton at $(0,0)$ is strong because each of its images is either empty or a singleton, hence decides every local proposition by entailment. After a positive number of returns it vanishes, and after $l$ entrances alone it has just the single bit at $(l,0)$. Conversely the singleton at $(0,1)$ fails to be a self-atom, since on one entrance it has a current bit and a bit at $(1,1)$. Since it has no proper nonzero part, this refutes scalar Self-Atomicity. Factivity also refutes its necessitation.

For any current field $E$ take its direct images under the displayed maps at each row. The table necessarily accepts each of its present members. Every test necessarily accepting each of them contains it row by row. This gives WRC. The positive pure instances just proved, including Strong Actuality, hold necessarily by closed truth agreement.

Suppose an inextensible $Y$ contains all individuals now. Weak inextensibility bounds it by the preceding direct-image table, so $h_1Y$ has current extension contained in $j[\kappa]=\kappa$. It must be weakly inextensible in the image structure. There use the full tester omitting just the individual $\kappa$ at $(1,0)$. Every current member necessarily passes, since $j(b)$ on individuals is the identity. But after one return $j(b)h_1Y=jY$ is currently universal on $j\kappa$. This contradicts the test. Thus IC fails. The weak copy of the universal field witnesses failure of TR.

For the finite-fragment argument, forming a type uses a single additional image of its tuple domain, powersets and a countable product. All line lengths and column numbers in (E) use the same bounded graphs. The index sets cost no further iterates of the embedding. Each term operation and each instance of the comparison with its image uses only finitely many further images and graphs. A sufficiently long run therefore suffices for any finite selection in §2.

## 5. Reducing the lower bound to two hypotheses

We now work in ZFC alone. Any set countermodel in the first eight rows of §1 supplies a point satisfying (I). Any countermodel in the last two rows supplies one satisfying (II).

* **(I)** Well-Ordering at every type, $\Box$BC, and failure of IC.
* **(II)** No Pure Contingency, Well-Ordering at every type, BC, and failure of RC.

The following reductions use the implications of the map. Under either hypothesis the initial point has Actuality. Well-Ordering gives Rel by taking least witnesses, and [Rel with BC implies Actuality](relational-choice-and-boolean-completeness-imply-actuality.html). In (II) the positive background requirements, including Actuality, persist since each instance is pure and closed. CWP implies No Pure Contingency by applying it to the negation of a pure closed sentence, using the empty variable tuple.

The reduction uses only the premises in each row and failure of the particular conclusion.

1. WRC gives BC, also in the boxed forms. FC and TC each imply Rel. [Rel and scalar countable completeness give TC](relational-choice-and-countable-boolean-completeness-t-imply-transversal-choice.html), hence Well-Ordering via Zorn. Thus all the choice premises used with BC here give local Well-Ordering. In particular MRel gives necessary Rel by choosing a necessarily functional selector on the universal relation taking each inhabited predicate to its instances, with unrestricted choices on empty predicates. MWO directly gives necessary Well-Ordering.
2. For the first two rows, Plenitude follows from FC or is a premise. This gives necessary distinctness, in particular at $t$, hence Modal 5 and Modal B. If IC held as well it would give RC and [Weakly Rigid Power](distinctness-necessary-t-and-inextensible-comprehension-imply-weakly-rigid-power.html) by the distinctness results. RC implies TR, and WRP implies RP. [Modal B, RC and necessary BC give Atomicity](modal-b-and-necessary-rigid-comprehension-imply-atomicity.html), including at $t$. [Necessary BC with RP gives NSA](necessary-boolean-completeness-and-rigid-power-imply-necessity-of-second-order-analysis.html), hence NCH. Thus falsifying any of the indicated conclusions already forces failure of IC here.
3. All remaining IC conclusions supply the failure directly. For a failed $\Box$IC pass to a point of failure. Well-Ordering is then available by MWO or by the necessarily available choice and completeness premises. Necessary BC is retained by 4. In the rows with CWP the local BC premise alone already gives necessary BC by No Pure Contingency. This accounts for 34 local and 14 possible failures of IC in total.
4. For the final twelve implications, CWP supplies No Pure Contingency. Any local RC would therefore be necessary and would give TR. Each failed conclusion implies failure of RC at the initial point. This is enough for (II), with no inference from failure of RC to failure of IC.

## 6. Obtaining an elementary inclusion

Write $R$ for the point obtained in §5, independently of the notation for the forcing construction. A strongest truth $w$ at $R$ entails every truth there, including truths about given parameters. In (I) put $g=\Diamond w$. Wherever $g$ holds, distinct original objects are still distinct, since an identity persists by Necessity of Identity (NI) and the original inequality holds at every occurrence of $w$. In (II) put $g=\top$ and restrict the carriers used in the elementary inclusion to **separated** fields, those in which distinct current members are necessarily distinct. Thus in either case distinct original members stay distinct throughout $g$, and every predecessor of a $g$-point on our paths is a $g$-point.

### Joining singleton predicates

For a current field $E$ of tuples at any point let $J(E)$ be the join of the haecceities of its current members. We use
$$
  E(a)\ \Longrightarrow\ \Box J(E)(a),\qquad
  [\forall a\,(E(a)\to\Box T(a))]\ \Longrightarrow\
  \Box\forall a\,(J(E)(a)\to T(a)).                         \tag{1}
$$
Indeed the comparison of a haecceity with $T$ is precisely $\Box T(a)$. With $T(a)=\Box J(E)(a)$, (1) and 4 give persistence of the join at every point. At $R$, take $T(a)=(w\to E(a))$. Thus $J(E)$ is coextensive with $E$ there. At a later point we use (1) directly, without inferring coextension. All chosen joins are fixed parameters when carried forward.

The second clause works on products. For example if all original pairs satisfy $\Box T(a,b)$, apply (1) first in $b$ for each original $a$. Apply it in $a$ with test $\forall b(J(F)(b)\to T(a,b))$ for the second field $F$. This gives the necessary universal test on the product of the joins.

Use point language for the modal inferences. In action models the moves are arrows. Equivalently one can pass to a Henkin successor at a diamond, keeping every boxed assertion about old parameters and requiring the diamond's matrix. Each finite demand is consistent by necessitation and K, and the boxed assertions persist by 4. The old names are parameters, with their equations carried by NI. This is the usual possibility construction using typed diagrams and compactness. There is no assumption of surjectivity or even general injectivity of transport.

### Finding a strict inclusion

In (I) choose a field $D$ with no inextensible copy. In (II) choose a field $D$ with no rigid copy. In both cases it is internally infinite. Indeed a finite field has a rigid copy by induction, starting from the empty relation and adjoining one singleton at a time. The argument uses internal induction and covers even nonstandard finite sizes. The existence of such an infinite well-orderable field also supplies the internal numbers, by taking the initial segment generated from zero by successor.

For each field $E$ chosen at $R$ let $A_E=J_R(E)$. In (I), $g\land A_D$ is coextensive with $D$, so is not inextensible. In (II), $A_D$ is already persistent, hence cannot be inextensible either. In each case we obtain $R\to S\to U$ with a test at $S$ necessarily accepting each current member there but missing a member at $U$. Both $S$ and $U$ satisfy $g$. For each $E$ form $B_E=J_S(A_E)$, reading the parameters at the indicated points. Persistence and (1) give $B_E\subseteq A_E$ at $U$. Applying (1) to the missed member and the test gives
$$
 B_D\subsetneq A_D\qquad\text{at }U. \tag{2}
$$

### Transporting structures

Fix a finite many-sorted first-order relational structure at $R$, with sorts given by fields, separated in case (II). Join its sorts and basic relations to get $A$, and apply the same construction at $S$ to get $B$. A relation stays inside the product of its indicated sorts by (1). Unary singletons can name constants.

**First-order stability.** For any ordinary formula relativized to these sorts, each original tuple keeps its truth value throughout $g$ in $A$. For positive atomic facts use (1). For a noninstance $a$ of a basic relation $E$ use (1) on $E$ with test $g\to x\ne a$. Each original instance passes this test necessarily. Equality is handled by NI and the observation about $g$. Boolean connectives follow directly. A true existential carries an old witness. For a false existential apply (1) in the quantified variable to the test $g\to\neg\varphi$ using the induction hypothesis.

Moreover at any $g$-point the same stability holds for all its local $A$-tuples from then on, as long as $g$ holds. Indeed at $R$ each original tuple necessarily passes the test
$$
 g\ \to\
 ((\varphi\to\Box(g\to\varphi))\land
  (\neg\varphi\to\Box(g\to\neg\varphi))).
$$
Here $\varphi$ is read in $A$. This follows from the preceding argument and 4. Use the product version of (1) at $R$.

**Well-orders.** Any named well-order remains an internal well-order on its joined sort throughout $g$. Linearity follows by first-order stability. For the least-member condition argue by induction at $R$ on the original endpoints $b$. Assume that for every earlier endpoint $a$ the joined strict prefix at $a$ is well-ordered throughout $g$. By stability, every original endpoint necessarily satisfies the test “if $g$ and earlier than $b$, its strict prefix is well-ordered”. Lift by (1). Thus at every $g$-point all strict prefixes within the prefix at $b$ are well-ordered. That prefix itself is well-ordered. Given a nonempty subfield, take a member and, if anything in the subfield precedes it, find the least such member in its strict prefix. This proves the induction step. Lifting the endpoint assertion once more proves the same for the entire joined order, including subfields available only later.

**Elementarity.** At $U$ the $B$-sorts form an elementary substructure of $A$. For each basic relation $B_E\subseteq A_E$ by persistence. For the reverse on $B$-tuples, the test
$$
                 g\to(A_E(x)\to B_E(x))
$$
holds necessarily of all $S$-tuples in the $A$-sorts, by stability for negative instances and (1) for positive instances. Use (1) on the product at $S$. For the Tarski–Vaught test, each $S$-tuple $x$ in the $A$-sorts necessarily satisfies
$$
 g\to\bigl((\exists z\in A_F\,\varphi^A(x,z))
         \to\exists z\in B_F\,\varphi^A(x,z)\bigr).
$$
A true antecedent at $S$ has a witness there whose membership in $B_F$ and whose required property persist along $g$. A false one stays false along $g$. Again use (1) on the product at $S$. This proves the test at $U$ for every first-order formula, including with new parameters from $B$.

## 7. Separated labels for case (II)

Case (I) can use $D$ itself as a sort in §6. In case (II) its members might merge. We now put (2) on a separated sort without assuming that the original $D$ was separated.

First, if a field is separated then its join remains separated. The test “equal or necessarily unequal” holds necessarily on each original pair by NI and 4. Apply (1) twice.

**Label lemma.** Every tuple domain $X$ admits an injection into a separated field of predicates of binary relations on $X$. Denote the type of these predicates by $L$.

Suppose otherwise. Comparison by well-orders at $R$ then implies that every separated field in $L$ injects into $X$. This last sentence is pure and closed, so the same bound holds at every visit by No Pure Contingency. Fix a well-order of $X$ at $R$, using the lexicographic order for tuples. We realize each strict prefix in turn and finally the whole order on a separated field in $L$.

At a step consider every position $i$ in the segment being realized. By induction its strict prefix already has a realization on a separated field in $L$. Join the field and order of that realization. The following test on a binary relation $H$ on $X$ is an element of $L$.

> $H$ is a reflexive well-order on its diagonal, isomorphic to this joined realization.

For each $i$ take the least eligible test under a fixed current well-order of $L$. Eligibility quantifies over a realization and its joins at fixed types, requiring the indicated literal abstraction as the test. Hence comprehension and induction at the source suffice for the construction.

Tests for different positions are necessarily distinct. The two chosen realizations are related by an isomorphism onto a proper prefix. Joining its graph and naming the endpoint preserves this fact by §6. At any visit the smaller realization is still a well-order on a separated field, so the transported bound supplies an injection of its field into $X$. Its image order distinguishes the two tests, since a well-order cannot be isomorphic to a proper prefix. Thus our chosen tests realize the segment on a separated field. Applying the argument to the entire order contradicts the initial supposition. This proof uses no preservation of the size of $X$.

**A gap on the labels.** Apply the lemma to label $D$ bijectively by a separated field $Z$ and join the graph of the bijection $Z\to D$, obtaining $F$. At each visit $F$ maps $A_Z$ onto $A_D$. Domain and range membership follow by persistence and (1). For totality and surjectivity retain the original witnesses and apply (1) to the resulting existential tests. For functionality apply (1) twice on the graph to “equal inputs imply equal outputs”. Each old pair of entries passes necessarily by separation of $Z$ and NI on the outputs.

At $S$ every current member of $A_Z$ has an $F$-value in $A_D$. The graph entry persists and its value belongs persistently to $B_D$. Apply (1) at $S$ to the test that every $F$-value belongs to $B_D$. Thus $F[B_Z]\subseteq B_D$ at $U$. By functionality, surjectivity and (2), $B_Z\subsetneq A_Z$ at $U$.

## 8. The two size comparisons

From now on write $D$ for the distinguished field in case (I) and for **its separated replacement $Z$** in case (II). Let $X$ be the tuple type of this field, so that $A_D$ at $U$ injects into $X_U$. We will also need a field whose smaller copy at $U$ cannot inject into $X_U$.

For a tuple type $X$ let $C(X)$ be the single type of predicates taking a binary relation on $X$ and an $X$-tuple. Suppose a specified ordered field at one point has its members transported distinctly into a later reading of that field, where the specified order is a well-order. If the later field admits an injection into $X$, the earlier field injects into $C(X)$.

For each earlier $a$ take the literal predicate
$$
  \lambda L,x.\ \exists f\,(\operatorname{Iso}(f,O,L)\land f(a)=x),
$$
where $O$ is the specified order and $f$ a graph of an isomorphism. Use reflexive orders so the field is read off the diagonal. At the later point push the given order down the injection to its image. Test the two predicates for $a\ne b$ on this image order and the image of $a$. They differ by uniqueness of an isomorphism of well-orders, proved by the first discrepancy. These two test arguments can be entirely new. NI excludes earlier equality, and the displaying term gives the graph of the injection by abstraction.

At $R$ take $Y$ to be the full type of predicates on $C(C(X))$ in (I), or a separated field in bijection with that type in (II) by §7. Endow $Y$ with a current well-order. In either case there is no injection $Y\to C(C(X))$, by diagonalizing against its partial inverse using comprehension. Include the field and order in the structure of §6. Then at $U$
$$
 B_Y\not\hookrightarrow X_U. \tag{3}
$$
Otherwise apply the comparison first from $S$ to $U$ with the chosen $B$-field and $B$-order as parameters. They contain the original $S$ members and comparisons, distinctness of those members persists along $g$, and the order at $U$ is the restriction of the $A$ well-order. Thus $A_Y$ at $S$ injects into $C(X)$ there. Apply the comparison again from $R$ to $S$ with the $A$-parameters. This contradicts the choice of $Y$. No well-order of the full later type $X_U$ has been used.

## 9. Coding a constructible level at the first point

The coding uses only the relations admitted by the typed model. In particular, all sizes, well-foundedness assertions and recursions in this section are internal to $R$.

At $R$ take an infinite well-ordered stock of size $\lambda$ containing copies of $D$, $Y$ and the numbers. Products and disjoint sums can be coded by arguments of higher types, using tuple haecceities and tags. Use current extensions throughout. Let $\theta=\lambda^+$ in the current well-order arithmetic. Form a coded $L_\theta$ with membership, a well-order refining membership, and ordinals $\alpha,\beta$ in it. At $R$, outside the level being coded, choose them equinumerous with $D,Y$ respectively. Include the two bijections as relations of the many-sorted structure, with ranges the predecessors of $\alpha,\beta$ under membership.

Here are coding details for this step within the finite types.

* Order types of well-orders on subfields of the stock are represented by least codes under a well-order of the relation type. Comparison by initial segments gives the Hartogs order $\theta$. Every proper segment has size at most $\lambda$, and the order itself cannot inject into the stock, by the initial segment contradiction. The product of two copies of an infinite well-ordered cardinal has that cardinality, by the least counterexample argument ordering pairs by maximum first. In that ordering every proper initial segment at a putative least counterexample has smaller size, giving an injection by position. Thus a union of at most $\lambda$ fields each of size at most $\lambda$ has size at most $\lambda$, using least injections on their codes. This proves regularity of $\theta$ and also bounds finite strings on the stock.
* Sets with transitive closure of size at most $\lambda$ can be handled by pointed well-founded extensional graphs on subfields of that stock. Restrict to the part generated downwards by the point and take least representatives under pointed isomorphism. Members are the pointed subgraphs immediately below the root. Equality of represented sets is extensional by well-founded induction, gluing the unique isomorphisms below matching members. A field of at most $\lambda$ such sets has a set code. Take the union of their downward closures as fields of representatives, identify common nodes by their least codes and add the specified set as root, reusing an equal node if present. The union bound keeps this on the stock. Foundation follows by looking below any one member and using well-foundedness of its code.
* This gives a single field of codes for all the small sets used during construction. In particular one has Separation for formulas on this field and Collection for any total request on a represented set, by least witnesses and the same union bound. The ordinals are exactly those below $\theta$. The ordinary recursion $L_0=\varnothing$, $L_{\xi+1}=\operatorname{Def}(L_\xi)$, union at limits, uses only such sets at every $\xi<\theta$. At successors use formula numbers and finite parameter lists. Truth for a set structure is defined on formulas and finite assignments by recursion on complexity. Recursions here can be implemented by taking the union of compatible initial attempts at fixed relation types. The hierarchy has a single graph on the Hartogs order with values in the field of codes. Its union is a field of codes, without requiring that union to have a small set code.

The resulting membership structure satisfies ZFC without Power Set, with Collection, and $V=L$, for every ordinary first-order axiom instance. For the schema steps, given finitely many formulas close under subformulas and raise any proposed level to include witnesses in $L_\theta$ of true existential instances on that level. There are at most $\lambda$ tuples. Least witnesses and regularity give one higher level. Repeat over the numbers and take the supremum below $\theta$. The union level is correct for the given formulas by induction. Separation follows by definability over such a level, and Collection by taking the level containing the witnesses as a bound. Pairing and union are definable over a level containing the parameters, Infinity holds since $\theta$ is uncountable, and extensionality and foundation follow from the coding. With these operations the hierarchy is computed correctly inside the union, by induction using absoluteness of satisfaction on set structures, as detailed below. This gives $V=L$. The definable constructible order, obtained by first stage and then least definition and parameter tuple using earlier orders, gives Choice. For the additional external relation refining membership we can simply order by stage of first appearance and break ties by a current well-order.

## 10. The gap gives a critical point

In (II), before applying §6, use §7 once more on the node type. Replace the carrier of the coded membership structure by a separated field in bijection with it. Transport membership, the refining well-order, the named ordinals and the two bijections across this current recoding. All sorts in the enlarged structure are now separated. In (I) the original coding suffices.

Apply §6 to the enlarged structure. At $U$ the membership structures are internally well-founded, since their carried well-orders refine membership, and extensional. Denote their transitive collapses by $M$ for $B$ and $N$ for $A$. Inclusion induces an elementary map
$$
                            j:M\longrightarrow N .
$$
Both satisfy the first-order assertions of §9. From here until extraction all comparisons, inductions and size statements are internal to $U$.

There is no need at $U$ to choose representatives of arbitrary sets. Transitive collapse means reading a node as the pointed membership graph on its downward closure. One compares nodes in different graphs by existence of a pointed isomorphism. Such an isomorphism is unique by well-founded induction. For ordinals this is just comparison of initial segments. Membership, matching nodes, hulls and the graph of $j$ are relations on fixed carriers. Thus these descriptions use typed comprehension, including where no choice or Actuality is known at $U$.

Write $\alpha_M,\beta_M,\alpha_N,\beta_N$ for the named ordinals, so $j(\alpha_M)=\alpha_N$ and $j(\beta_M)=\beta_N$. By the named bijections and (2), $j$ misses some ordinal below $\alpha_N$. Indeed if the ordinal for an omitted tuple were in the image then its unique preimage under the named bijection would be in the smaller structure. By (3)
$$
                    \alpha_N\hookrightarrow X_U,\qquad
                    \beta_M\not\hookrightarrow X_U .
$$
Hence $\alpha_N<\beta_M$, and even the cardinality of $\alpha_N$ is strictly smaller than that of $\beta_M$. Only well-orderable sets are compared here.

Let $\kappa$ be the first ordinal missed by $j$. It belongs to $M$ since $\kappa<\alpha_N<\beta_M$. The map on ordinals is strictly increasing. Induction below the first omission gives $j(\xi)=\xi$ for $\xi<\kappa$, and $j(\kappa)>\kappa$. The two copies of $\omega$ agree with the internal numbers of $U$. In each collapse the least infinite ordinal is closed under successor and each nonzero element is a successor. A missing number in the comparison with the internally generated initial segment would have a least such element. Equivalently use recursion on the well-order and the induction principle for the numbers. The map fixes these ordinals, including $\omega$.

## 11. Why the small power sets agree

An elementary map need not be onto the subsets of a fixed ordinal. The use of constructibility is to prove agreement here.

Two internally well-founded transitive structures of the kind just obtained compute identical constructible levels up to their common ordinal height. To see this, both have the same numbers. All internally finite lists of elements of either structure are available in it, by induction using adjunction. For a set structure belonging to a collapse, its computed satisfaction agrees with the ambient one by induction on formula complexity, since assignments agree and quantifiers range over the same set. This argument uses induction at $U$, including on formula numbers which might be externally nonstandard. For each shared ordinal, well-founded induction now gives agreement at successor levels by definability with the same formulas and parameters, and at limits by union. In §9 the same induction takes place wholly at $R$, comparing its coded hierarchy with the levels computed in the union.

Fix $\delta<\kappa$. For any $a\subseteq\delta$ in either $M$ or $N$, take at $U$ the elementary hull in that **entire** structure of the elements of $\delta$, together with $\delta,a$. Use the carried well-order for least witnesses, closing under all internally coded first-order Skolem operations. Concretely take the values of finite terms built from these generators and the formula numbers. Satisfaction and term evaluation use compatible partial truth and evaluation tables by depth, on the fixed structure, allowing relations on assignments considered up to agreement by value. Lists of members of a well-ordered domain also have well-ordered codes by length and lexicographic order. No simultaneous choice of arbitrary names for assignments is needed. Closure gives the witness test for each ordinary formula.

The hull has size at most $\max(\aleph_0,|\delta|)$ by counting the terms and using first codes. This is at most $|\alpha_N|$. The transitive collapse of the hull satisfies the same ordinary set-theory axioms, fixes $\delta$ and $a$, and has every ordinal strictly below $\beta_M$ by the size bound. Since it satisfies $V=L$, the set $a$ is in some level strictly below $\beta_M$. By the preceding agreement of levels and $j(\beta_M)\ge\beta_M$, it lies in the common $L_{\beta_M}$ of $M$ and $N$.

Separation on that level supplies the power set of $\delta$ in both structures, with precisely the same members. This says nothing about other subsets available at $U$. For each such member $a$, $j(a)\subseteq\delta$ and its membership at every ordinal below $\delta$ is unchanged, so $j(a)=a$. By elementarity $j$ takes this common power set to itself.

## 12. An ineffable cardinal

In $M$ there is no cofinal map into $\kappa$ from a smaller ordinal. Its image under $j$ would have all values below $\kappa$ yet would have to be cofinal in $j(\kappa)$. Likewise in $M$ there is no surjection from the power set of any $\delta<\kappa$ onto $\kappa$, by §11. Thus in $M$ the ordinal $\kappa$ is an uncountable regular cardinal with power sets of all smaller ordinals existing and of cardinality less than $\kappa$.

These facts suffice in $M$ to build $V_\kappa$. A set of size below $\kappa$ can be enumerated by a smaller ordinal and powered using the power set of that ordinal. The resulting set again has size below $\kappa$. Limits below $\kappa$ preserve the bound by regularity and Choice. Collection and recursion therefore give every stage and the union. That union satisfies the ZFC axioms. In particular for each Replacement instance relativize its formula to the union. The domain has size below $\kappa$ and the ranks of the values are bounded below $\kappa$, by Collection and regularity. Power Set holds by the construction.

For a stronger conclusion, work in $N$ and use $j(\kappa)$ as the upper cutoff. By elementarity $N$ has the same rank construction up to $j(\kappa)$. Crucially the proof of §11 applies equally to **subsets of $\kappa$ itself and binary relations on $\kappa$**, because $\kappa<\alpha_N$. For a binary relation take the hull including the relation, $\kappa$ and every ordinal below it. Ordered pairs of these ordinals belong to the hull, so the collapse fixes the relation. Hence $M$ and $N$ agree on all these sets. In $N$, $\kappa$ is still uncountable and regular since any short cofinal graph would be in $M$. It is still strong limit. For each $\delta<\kappa$, an enumeration of the common power set in $M$ is coded by a binary relation on $\kappa$, recording membership in each entry. The same code in $N$ gives the required enumeration.

Take in $N$ any list $A_i\subseteq i$ for $i<\kappa$, read as a binary relation $A$. Then $A\in M$. Let
$$
                       b=j(A)_\kappa .
$$
This is a subset of $\kappa$ in $N$, hence in $M$. For any closed unbounded $C\subseteq\kappa$ in $N$, $C$ too is in $M$ and is club there by agreement on ordinals. If $C$ missed every $i$ with $A_i=b\cap i$, this would hold in $M$. In $N$, however, $j(C)$ contains $\kappa$ by closure, since it contains $C$ below $\kappa$. And $j(b)\cap\kappa=b=j(A)_\kappa$, contradicting the image statement. So the matching set is stationary. This is ineffability.

Every subset, list and club just tested in $N$ belongs to $V_{j(\kappa)}^N$, so that set structure also satisfies ineffability of $\kappa$.

## 13. External consistency strength

Use as an ordinary set structure the nodes for members of this $V_{j(\kappa)}$ in the coded $N$ with the indicated membership relation. For each first-order axiom, ordinary satisfaction is exactly truth of its relativization, by induction on formulas. Thus we obtain a model of the external theory $T=\mathrm{ZFC}+$ “there exists an ineffable cardinal”, even if its naturals are externally nonstandard. Merely finding a point which believes a consistency sentence would not have sufficed.

The argument is uniform over syntax. Equivalently, to refute a proposed $T$ derivation of absurdity one can carry the finitely many axiom instances in it, together with the formulas and instances needed in the preceding relativizations. The transfer inductions are on formula construction, and the Separation and Collection arguments work with an arbitrary formula code. These are metatheoretic arguments in ZFC about sets and satisfaction.

If ZFC is consistent it cannot prove the existence of the given countermodel, since that would prove $\operatorname{Con}(\mathrm{ZFC})$. If $T$ is consistent even $T$ cannot prove that existence, by the second incompleteness theorem applied to $T$. In particular the latter also excludes a proof in ZFC of existence from $\operatorname{Con}(\mathrm{ZFC})$ alone, since $T$ proves $\operatorname{Con}(\mathrm{ZFC})$ by cutting at its inaccessible cardinal. None of this identifies an optimal upper bound.

## 14. Further implications at the same bounds

GPT-6.3 Astra and GPT-6 (OpenAI), prompted by Daniel Kodsi, 1 January 2027.

Use the conventions of §1. ND means Necessary Distinctness at relational types. The last row uses Strong Atomicity at all relational types and the relational Barcan formula (BF).

| Premises | Failed conclusions | Model | Count |
|---|---|---|---:|
| Rel, $\Box$BC and (At or $\mathrm{At}_t$ or $\Box$Actuality or RP) | IC | E | 4 |
| $\Box\mathrm{At}_t$, $\Box$Rel and $\Box$BC | $\Box$IC | E | 1 |
| CWP, Rel and $\Box$BC | IC, RC, $\Box$RC, TR | E | 4 |
| ND, Rel and $\Box$BC | At, $\mathrm{At}_t$, IC, NSA, RC, RP, TR | F | 7 |
| MRel, $\Box$BC and Plenitude | At, $\mathrm{At}_t$, NCH | F | 3 |
| Rel, $\Box$BC and Plenitude | At, $\mathrm{At}_t$, NCH, TR | F | 4 |
| CWP, Rel, Strong Atomicity and (BC or WRC) | BF | S | 2 |

Model F has FC and MWO, hence Plenitude, ND and MRel as in §§1 and 5. For E, Strong Actuality implies Actuality, and the positive closed instances persist. The remaining new premise for E is RP. In fact RP holds necessarily.

### Rigid Power in E

Work on the bounded data for a finite fragment as in §2. Use the notation of §4, with critical point κ. For a tuple field X at the current reading put

    f(m,0) = b^m,        f(m,n) = h_n b^m     (n>0),
    K_X(m,n) = f(m,n)[X].

Brackets denote direct image. At each relation type all such tables are available, on the current tuple domain A in column zero and on jA elsewhere. Current application uses the (0,0) row. The b and h maps transport terms as in §4, including formulas testing rigidity on arbitrary entries. The order is coordinatewise. Thus K_X is the unique weakly rigid relation with current extension X. Persistence requires all direct images and the tester K_X forces the opposite inclusion. The same calculation applies in the shifted interpretation by elementarity.

**Claim.** The rigid relations are exactly the K_X with |X| < κ, at every tuple type.

For necessity, after h₁ a rigid K_X must be weakly rigid. Its current field there is h₁[X]. Its (1,0) row must therefore be j(b)[h₁[X]] = j[X], whereas by construction this row is j(X). Equality fails if X admits an injection u from κ. Indeed j(u)(κ) belongs to j(X) and cannot equal j(x) for any x in X. Otherwise x lies in the range of u by elementarity, and j(u) would take the same value at κ and at a smaller index.

Conversely suppose |X| < κ. We verify the **whole table** identity

    f(m,n)(K_X) = K_{f(m,n)[X]}

where K on the right is computed in the corresponding interpretation. This suffices for rigidity since each displayed image is weakly rigid and necessity tests precisely those rows. Returns alone give the identity by deleting lines. For an entrance h_l, l > 0, write Y for the field after any preceding returns. The following are the rows of h_l K_Y.

* At (r,0) for r < l the row is h_{l-r}[Y], as required by cancellation.
* At (r,d) for r < l and d > 0 it is L(h_{l-r+d}[Y]). Here L is the bounded image of j used in §4. Its critical point on the relevant ranks is jκ. This set is an image of fewer than κ tuples and hence L acts on it pointwise. The result is exactly the pointwise image of h_l[Y] under j(h_d) j(b)^r, by the concatenation law (E).
* At (l+r,d) the row is j(f(r,d)[Y]). Again this is pointwise, since |Y| < κ. The required row is j(f(r,d))[j(b)^l[h_l[Y]]], which equals this set since j(b)^l h_l y = j(y).

This proves the identity. Pointwise action here uses an enumeration of the particular small set by an ordinal below the relevant critical point. It does not assume the embeddings act pointwise on arbitrary sets of subsets.

#### The power

Let F = K_X be rigid. By the claim and coordinate order its current rigid parts are exactly

    D = {K_Z : Z ⊆ X}.

The field D has size less than κ by inaccessibility. At any row f the image of F is the weak copy of f[X] by the identity. Every rigid part there has current field W contained in f[X]. Take Z = X ∩ f⁻¹[W]. Then f[Z] = W and f(K_Z) is the weak copy of W, so equals the proposed part by uniqueness. Conversely each f(K_Z) is a rigid part there by persistence of rigidity and necessary inclusion. This works also on the rows where f collapses points.

Consequently the predicate of rigid parts has exactly the table K_D, which is rigid by the claim. The closed pure instance holds necessarily by §4. The proof costs only the bounded images already used there, the power of one field and bounded graphs of the direct-image prescription. For each finite list of types and instances reserve sufficiently many critical steps before taking first-order compactness as in §2. The external smallness classification is used in those bounded calculations only.

### Model S. A single advancing column

Use the bounds in §2 and the notation of §4. Write j for the embedding, κ for the critical point, and L for j applied to sufficiently large bounded restrictions of j. Thus L(jx)=j(jx) and j(L)(Lz)=L(Lz), taking compatible bounded maps. The critical point of L is jκ. At e take κ, and on argument domain A take all tables X with row 0 an arbitrary subset of A and rows n>0 arbitrary subsets of jA. Current membership uses row zero. For n>0 enter the image domains by h_n, which sends individuals by j and tables by

```
(h_n X)_0 = X_n,          (h_n X)_k = L(X_{n+k})     (k>0).
```

Then j(h_k) h_n = L h_{n+k} for k,n>0, by the two identities. Give an abstract with current body test F(p,x) the current extension and on row n>0 the extension of j(F)(h_n p,z) over all z in jA. For a section use h_n on the supplied arguments there. Necessity reads all rows. This is the recursion on proper subterms of §4. For commutation with h_n the current calculation follows by definition, and an additional row k>0 follows from the displayed composition since j²(F)=L(jF). In particular the image of the entire extension at n+k is the entire extension at k on the shifted parameters. This gives the term equations. All rows detect equality, current singletons separate and an H-equivalence also holds in the elementary image, giving Logical Equivalence.

Everything involves only bounded set functions as in §4. At each fixed finite fragment choose enough critical steps to form the domains by finite products, powersets and ω-lists, the required term operations and the displayed comparisons and their images. The countably many indices need only the one L and the one sequence of maps since ω is fixed. Include H derivations for the required logical equivalences. One may then use ordinary compactness as in §2.

Pure sentences are constant by elementarity. With the signature interpretation of §4 this gives Converse Witnessed Possibility by the same existential closure argument. The order is rowwise and every occupied row admits a one-tuple restriction. Its images still occupy at most one row with one tuple, since L sends singletons to singletons. Hence Strong Atomicity, including at all relations. Scalar shifts are just deletion of a finite prefix and so are onto, giving scalar BF. Rowwise unions, singleton choices and well-orders give Boolean Completeness, Intensional Choice and Modal Well-Ordering. Current fullness gives Choice and Transversal Choice. Pure truths also hold necessarily.

Yet BF fails on individual predicates. At the first entrance take an object in jD_et with first future row the singleton of jκ, which belongs to j²κ. No L(X₂) is that singleton since jκ is missed by L on jκ. A test excluding just this object at row one, otherwise full, necessarily holds on every original predicate but is not necessarily universal.

For completeness, a weakly rigid field with current extension E has exactly h_n[E] on each row by testing against this table. Thus every field has such a copy. It is rigid iff all h_n[E] for n≥2 have size less than jκ. In fact a further k-step has direct image L applied pointwise to h_{n+k}[E], whereas the transported row is L of that whole set. Equality is equivalent to the size bound by enumerating the set, using the missed point of jκ for the converse. Only the bound from row **2** on is needed, since n,k are both positive. At each entrance exactness on all further rows is precisely weak inextensibility there plus persistence, so this is the rigidity test.

For the last two implications only WRC is needed here. The direct-image calculation supplies it without the size test.

### The converse bound

The IC failures in the first three rows give (I) in §5, passing to a visit for the boxed conclusion. In the third row a local RC would persist by CWP and imply TR, so each of the other three failures gives (II). For the next three rows, ND or Plenitude gives precisely the distinctness used in §5, step 2. Any indicated failure again gives (I).

For the final row assume RC. CWP gives No Pure Contingency, hence necessary RC. Strong Atomicity gives Atomicity, so [Atomicity with RC gives RP](atomicity-and-rigid-comprehension-imply-rigid-power.html). Now [Strong Atomicity, necessary RC and RP imply relational BF](strong-atomicity-necessary-rigid-comprehension-and-rigid-power-imply-bf-relational.html). Failure of BF therefore gives failure of RC. Rel together with BC (available also from WRC) gives Well-Ordering as in §5. This is (II). The extraction in §§6–13 applies in every case.

### Scope of the checks

For §§1–13, focused independent checks covered the bounded embedding and forcing calculations, term recursion and finite-fragment passage for F, the term and return equations, omission, positive verdicts and finite bounds for E, and the lower-bound arguments on transfer, separated labels, size comparisons, internal coding, hulls and stationarity. The checks on F did not independently cover every verdict. No formal verification is claimed. The additional calculations in §14 are ordinary mathematical arguments.
