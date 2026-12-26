# Relational Choice without Modal Well-Ordering on a tree of words

Work in ZFC. Let D_e be an infinite set large enough to name all individual constants distinctly, with distinguished elements 0,1,2. Let h_e interchange 1 and 2 and fix everything else.

Use the full tree $I^{<\omega}$. Its alphabet consists of bad letters b_n (n natural) and good letters (f,j), where f ranges over all maps D_e→D_e and j ranges over an infinite set at least as large as the language. Individual transport d_i along a bad letter is constant 0; along (f,j) it is f. Let ρ fix the bad letters and send (f,j) to (f∘h_e,j). Thus d_i h_e=d_{ρi}.

## Domains

Recursively on type, construct D_τ and an involution h_τ. For τ=σ₁…σ_k t put A_τ=∏ D_{σ_l}, including the singleton empty product. A raw object X is a family of tables X_w⊆A_τ indexed by finite words. Write X|w for the subtree with tables X_{wv}. Define h_τ by applying the coordinatewise lower involution to the root table and setting

(h_τ X)|i=X|ρi.

This is defined on raw objects, without recursion at the same type. Admit X precisely when, for every word w,

h_τ(X|wb_n)=X|wb_n for all but finitely many n.

The exceptional finite set can depend on w and X. Subtrees are admitted. The involution preserves admission: at the root it leaves the bad subtrees unchanged, and below the root it merely relocates whole subtrees. Relational transport is restriction. Write d_w for iterated transport at any type.

Every root table with all other entries empty is admitted. More generally every family with finitely many nonempty tables is admitted. The latter observation concerns support in the tree, not finiteness of the tables.

## Interpretation and C

Truth is root membership at t. Use ordinary current Boolean operations, diagonal identity of whole objects and quantification over the indicated domains. At every word use those same clauses on transported parameters. Application slices the table at w at the transported argument d_w x. Abstraction at w evaluates its body on the transported free parameters and arbitrary fresh bound arguments from the full indicated domains at that node. Constants are assigned objects, transported just like parameters.

Here are the closure checks, important because the domains are restricted. For terms with all nonlogical parameters treated as variables, evaluation commutes with restriction and is equivariant under h. Prove these facts and admission together by term induction. Restriction follows from concatenation of words, including at a binder where the fresh arguments range over the same domains. At the root equivariance follows from the lower bijections, ordinary equality, and change of bound variables by these bijections. For application the root table transforms by the lower bijections as well. On the i-subtree equivariance follows from $d_i(hx)=d_{\rho i}x$ at every type. For admission at w, the transported finite parameter list at wb_n is fixed by h for cofinitely many n. By equivariance the output subtree there is fixed too. This argument applies also to abstractions: it is the entire abstracted table that is equivariant, not each of its fresh arguments that must be fixed. Equivalently one first forms the raw output tables from the induction hypotheses and then applies this check.

Substitution follows by the same restriction identity; β and η hold table by table. Root singleton predicates separate literally distinct objects. Logical Equivalence holds since an H-equivalence gives agreement at every word on every fresh argument tuple, hence equality of the whole abstracted objects. These are the current-table checks of the [free predecessor construction](return-series-witnesses.html#a-free-predecessor-of-the-two-stack-model), now with arbitrary finite-word coordinates. In particular identity with top gives exactly

□A(a) iff A(d_w a) holds for every finite word w.

Relational entailment is inclusion at every word on all fresh tuples. No surjectivity of transport is used.

## Choice and atoms

Every current serial relation has a selecting graph by external choice, and that graph is admitted as a root table with blank continuation. This works at every node, establishing necessary Relational Choice. Likewise every type currently has a well-order.

A nonbottom X has some occurrence (w,a) with a∈X_w. The relation supported just at this occurrence is admitted and entails X. After any transport its support is empty or still a single occurrence. Consequently it entails every given relation or its complement at every node, as required for a strong atom. These singleton occurrences are exactly the atoms, by the same subrelation argument. Whenever instantiated they remain atoms. All these conclusions hold necessarily.

## Obstruction

Every h_σ moves some element: this is stipulated at e, and at a relational type take a full table at just one good letter moved by ρ. If R were a modal well-order of σ, then for cofinitely many bad letters its projected object would be fixed by h_{σσt}. Its current table would therefore be invariant under h_σ. A total antisymmetric order cannot be invariant under a nontrivial involution: compare an element with its distinct mate. Thus no type has a modal well-order. This identifies the missing inference: even singleton strong atoms and unrestricted current tables do not permit assembling infinitely many independently symmetry-breaking tables.

To test the choice principles, take a property of individuals whose table at each one-letter bad word is {1,2}, and whose other tables are full. Each bad subtree is invariant, so this property is admitted and necessarily inhabited. A necessary singleton refinement would have an invariant singleton in {1,2} at cofinitely many bad children, impossible. This refutes Intensional Choice and, using a dummy input fixed by h_e, Modalized Relational Choice. A current functional graph sending 1 to top and 2 to bottom at t, with arbitrary other values, is admitted. No operation represents it: transport through a bad letter identifies the two inputs but not those outputs. This refutes Plenitude and Functional Choice.

## Logical Necessity

Finally assign individual constants distinct root values. For each instance P of the specified pure schema whose universal closure is false, choose a falsifying tuple in these domains. The pure interpretation is already fixed independently of signature valuations. Allocate a separate good letter (f,j) to each such instance, using distinct indices j. Choose f to send the named individual values to the chosen individual entries; distinctness of the matching constants makes this possible. Set the subtree of each matching relational constant at that letter equal to its chosen entry. Give all unspecified subtrees blank values and arbitrary root tables. These assignments are admitted: the prescribed subtrees are individually admitted and none is at a bad letter.

Each false universal closure now has an immediate counterexample to necessity at its matching constants. Conversely, if the universal closure is true, the identical pure interpretation at every node makes P true on every transported tuple of constants. This includes the empty tuple. Thus the entire Logical Necessity schema holds at the designated root, without claiming its necessitation.
