# Strong atoms beyond atomless entrances

## Common construction

Use the extension-profile semantics of the [Stone construction with left inverses](stone-terminal-left-inverses.html), with trivial designated symmetry groups. There are two objects R and W, with no arrows back from W. Write composition in function order. The loops at R form the additive group G of finite-support binary sequences, with subgroups U_j consisting of sequences zero in the first j positions. The loops at W form a monoid M. The exits E from R to W carry commuting left M and right G actions, specified below.

Use the same individual set of size continuum everywhere, with identity transport. Recursively, at a flattened relational type, a profile assigns to every outgoing arrow f an extension on the product of the argument domains at its target. At W admit all profiles. At R require that for some j, uniformly over all outgoing f and k in U_j, the extensions at fk and f coincide. The two extensions here are literal subsets of the same target product. Transport along f takes row h to the old row hf. Evaluation uses the identity row; partial application uses the supplied arguments transported to each row. For propositions the rows are bits.

These domains are ideally full by the [observation lemma](countably-pinned-one-hot-sections.html). The tests at R are right cosets $fU_j$ at each target. Postcomposition preserves agreement by associativity. After a root loop the same test still works by commutativity of $G$, and after an entrance the discrete test at W suffices. Individuals need no test.

Explicitly, the points at R are the disjoint union of the $G/U_j$. At W use the corresponding disjoint union of $E/U_j$ and a separate copy of $M$. An entrance $x$ sends $gU_j$ to $(xg)U_j$, and loops act by left multiplication on their respective summands. These maps compose by the commuting actions. At R a finite pin is refined by the identity coset at its largest index, whereas at W pinning the identity of $M$ distinguishes all loops. Thus finite pins give exactly the required whole-row tests at all types. Take fixed individual names and bottom relational names.

In both instances the right G action is free on every outgoing root arrow. Every nonzero root relation has a nonempty row f, repeated at all fk for k in some U_j. Choose nonzero k there and a smaller U_i not containing k. The proposition supported on fU_i is admitted. Conjoining it pointwise with the relation gives a nonzero proper part, as witnessed at f and fk. Thus there are no root atoms at any relational type.

## I. A positive length grading

Take E=G with right translation and trivial left M action. Let M consist of 1 and pairs (n,b), n positive and b a bit, with multiplication

(n,b)(r,c)=(n+r,c).

This is associative, and length is additive, with only the identity of length zero.

At W the propositional atoms are exactly singleton supports {m}. Such an atom transported along f is true precisely if f=m. Its transport there has support {h:hm=m}={1}, by length. Hence every propositional atom at W is a self-atom. Together with absence of root atoms this proves the necessary implication from atoms to self-atoms at t.

In fact no root relation is a self-atom. An instantiation along a root loop encounters a nonzero relation at R, which is not an atom. An instantiation along an exit x encounters at W a relation whose extensions at every loop h are identical, since hx=x. Its nonempty identity extension can be separated from another row by the identity-only proposition at W. It too is not an atom. These exhaust the possible instantiations of a nonzero profile. This proves the local implication from self-atoms to strong atoms at every relational type.

Nevertheless, at W put a=(1,0), b=(1,1). The atom supported on {(2,0)} transported along a is true at both a and b, since aa=ba=(2,0). The singleton proposition supported on {a} splits it. Thus this atom is not strong. Even at t it can fail to be necessary that all atoms are strong. The distinction is that the splitting transport is not one at which the atom is true.

## II. Comparable continuation cones

Let M be the quotient of the additive monoid N × G × C₂ identifying the two last-coordinate values at every strictly positive first coordinate. This is a congruence. Take E=N × G, with left action by addition after forgetting the last coordinate and right action by addition in G.

All outgoing arrows at either object are comparable by postcomposition. For two W loops, order them by their natural-number coordinates and supply the difference in the first two coordinates, adjusting the bit when both levels are zero. For two exits use the same difference construction. Root loops are units and precede every exit. Consequently .3 holds at both objects: witnesses to failure of its two disjuncts would give arrows f,g with settled p and false q at f, settled q and false p at g, impossible in either ordering.

Let m have level one and zero G coordinate. Both identity and the nonidentity bit unit u satisfy hm=m. Thus the singleton atom {m} transported along m is split by {1}. Necessary strong atomicity fails again.

Finally we verify the analytic schema, rather than merely the existence of a large current domain. Choose continuum many binary sequences s indexed by the reals, pairwise inequivalent modulo eventual equality. At each relational type take a root element d_s with empty loop extensions and extension at exit (n,g) full or empty according to s(n). At individual type use distinct constant individuals. These elements are fixed by root loops. Their images remain pairwise distinct along every arrow: at an exit their future rows read the corresponding tails, and every further level is available. All these profiles are admitted.

On these indices install the ordinary real structure, including its natural numbers, using the indicated copies at the required types. For every component relation with index extension A, assign at each arrow exactly the image of A under the transported indexing. This is an admitted root profile since the indexing is fixed by root loops and ignores the exit G coordinate. At every continuation its extension is exactly the direct image of its previous extension. This gives persistence and weak inextensibility directly: any test necessarily satisfied by all previous members holds of every member encountered later. Hence the relations are rigid. The transported structures are isomorphic to the standard structure. All ordinary subsets of each current argument product are available as current extensions by the test construction above (and unrestricted profiles at W), so the full higher-order structure axioms hold there as well.

For each required arity do this for every subset A of the corresponding index product, obtaining rigid relations Y_A. Define the power property at each arrow to have extension exactly the transported Y_A for all A. This too is admitted: the entire transported profiles of the Y_A, not just their current extensions, are unchanged by right root translation. Its extensions obey the same exact direct-image rule, proving rigidity. At any continuation any local relation restricts on the indexed elements to some subset A, and the transported Y_A represents it there. This establishes represented powers simultaneously for all finite arities. The construction works at every type and supplies the consequent of Second-Order Analytic Necessitism outright.
