# Strong atomhood without Tame Rigidity

The first construction uses the extension property of the countable random graph. The second uses a return through an ultrapower. In each, distinctness is necessary at the initial point and atoms are necessarily strong.

## Graph pins

Use the auxiliary case of the [random graph construction](counted-random-graph-returns.html), with E designated. The graph at O has the marker $\ast$. Arrows into old(O) omit it, while every O symmetry fixes it. The [amalgamation calculation](counted-random-graph-returns.html#the-amalgamation-calculation) gives Weak Rigid Comprehension and Boolean Completeness at both sites. In this case the graph vertices are only pins.

Distinctness is necessary at E. Given f:E→B and distinct tables, choose a distinguishing row w:E→C and a common pin P. Extend the partial isomorphism f(v)↦w(v), v∈P, to an isomorphism from B onto old(C). This is an allowed arrow k, and kf still distinguishes the tables.

Atoms. The row families targeting E, targeting O by old arrows, and targeting O by symmetries (when available) can be restricted independently. No nonzero table supported on old arrows into O is an atom. Take an occupied row and a vertex v outside its pin. Split by whether f(v) is adjacent to $\ast$. Both extensions of the pinned embedding exist by the random graph extension property, and extend to embeddings of the whole source into old(O). Both parts are admitted and nonzero.

For the family targeting E, fix an isomorphism b of the source graph onto E. Every arrow in this family agrees on any finite pin with gb for a target symmetry g. Thus a table on this family is determined by its b row. Moreover any singleton in that row can be spelled separately: use the translates of the singleton, interpolating on the inverse image under b of a pin of its tuple. This is well-defined by equivariance and finite support. The same argument with the identity works for the O symmetry family. Consequently atoms are exactly the single-family singleton tables on these two unsplit families.

A targeting-E atom transports to a targeting-E atom: every row of that family remains singleton, and the other rows remain empty. An O symmetry atom transports to another such atom or to zero. Thus every transported atom decides every test (zero also decides). This proves necessary strong atomhood at all relational types.

Failure of Inextensible Comprehension. At either site encode each vertex v by the proposition $b_v$ whose f row is true exactly when the target is O and f(v) is adjacent to $\ast$. These are admitted, transport by f $b_v$=$b_{f(v)}$, and are pairwise distinct by the extension property using old arrows into O.

Apply the [missing-marker lemma](one-new-individual-upper-point.html#missing-marker-lemma) at type $tt$ with $A=\{b_v:v\in E\}$. A tester giving A at E and exactly the old vertex codes at O is invariant and empty-pinned. It realizes A and accepts it. At O exclude just $b_{f(\ast)}$ on each row f, an equivariant test pinned by $\ast$ that accepts every old code by injectivity. For an old entrance c and return k, the composite kc agrees with an automorphism of E on every finite pin. This forces A on return, including the excluded $b_{k(\ast)}$. By Weak Rigid Comprehension a weakly rigid spelling of A exists, and cannot be rigid. Both tame conclusions fail.

## Ultrapower return

Fix a nonprincipal ultrafilter D on ℕ and an uncountable I. Write $*$ for ultrapower by D, δ for the diagonal, and ≈ for agreement outside a countable subset of I. Use sites R,S with individuals ℕ at both, designating R. Recursively, with $E_L$ the powerset of the local argument product (bits for scalars), set

$R=E_R\times(E_S^I/{\approx}),\quad S=E_S\times{}^*R$.

Current extension is first projection. Using representatives, entrance $H_i$ sends X=(A,[B]) to ($B_i$,δX), and is identity on individuals. Return j is second projection, diagonal on individuals.

As in [the folded exit](folded-return-atom.html), assemble R evaluations from the current row and S rows on entrance assignments. Assemble S evaluations from the current row and coordinatewise R evaluations on representatives of returned parameters, modulo D. Binders use complete local domains. These clauses work simultaneously by term induction: application slices corresponding rows, including coordinatewise parent slices. Return respects evaluation coordinatewise, and entrance respects it since j$H_i$=δ. Changing representatives alters only countably many entrance indices for the finite parameter assignment, uniformly over fresh bound arguments, or a D-small set on return. Thus substitution, both conversions and identity of abstracts of equivalent matrices hold. Current singletons separate values. Necessity is equality to top, testing current and cocountably many entrance bits at R, current and ultrapower necessary parent bits at S. Consequently entailment is the corresponding product order, with whole-row comparisons in the quotients. This gives C without treating individual $H_i$ as maps on quotient classes.

Necessary distinctness follows from diagonal recovery. For [Functional Choice](reduced-power-retraction.html#functional-choice) use the decoder $b\mapsto a$ when $jb=\delta a$, undefined otherwise. Injectivity of the diagonal gives uniqueness. Recovery holds at every index on representatives, and all entrance rows are unrestricted.

Every nonzero entrance factor splits by partitioning its uncountably many occupied indices into two uncountable sets. R atoms are thus current singletons with zero entrance factor. S atoms have one nonzero factor, a current singleton or an ultrapower atom. By Łoś the latter is represented almost everywhere by R atoms. R atoms enter cocountably as empty-current diagonal atoms; S atoms return to zero or almost everywhere R atoms. These facts give necessary strong atomhood.

Finally the full individual predicate F at R is weakly rigid: a tester necessarily accepting each natural number has full current row and cocountably many full entrance rows by countability of ℕ. At S its entrance has full current row and parent δF. Use the tester with full current row and parent represented at n by the R predicate with current extension ℕ minus {n} and full entrance rows. Every fixed individual passes necessarily, but δF does not entail this parent. Thus weak inextensibility fails at every entrance and F is not rigid.
