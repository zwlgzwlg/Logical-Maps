# Witnesses, vicinity and split returns

Use the action semantics of the two return constructions linked below, composing right to left. A relation at b has rows indexed by arrows m out of b, each an extension on the lower-type domains at the target. Transport by m sends the row at k to the original row at km. Current extension means the identity row. Use a constant individual domain with identity transports. It is countably infinite for the terminal atomic returns construction D and a singleton in A, B, C and E. Entailment is rowwise inclusion; identity is equality of whole tables.

In all constructions the domains are defined by induction on types. Full tables need no closure argument. For restricted tables below, the stated conditions are preserved by transport, and we check closure under arbitrary typed abstraction. Indeed at an arrow the abstract's row is computed with the transported parameters and **all** target arguments. Thus identical transported parameters give identical rows. This also gives application, substitution, conversion and the H-equivalence rule, as in [Two returns with a common image on all parameters from the entrance](atomic-two-returns.html). Constants assigned at a designated point can be interpreted on the unfolding into histories by transport; this does not change pure evaluation or any typed domain at an endpoint.

## A. Free witnesses and splitting

Take one object and the monoid presented by f, j₀, j₁, and free letters aᵢ, with only j₀f=j₁f=1. Take full tables. The shortening rules have no overlaps, so the left ideals Maᵢ are disjoint, with unique representations maᵢ.

Take a separate letter for every requirement consisting of a pure formula, matching distinct constants, and the demand to realize a witness to its existential closure if one exists. For each satisfiable requirement choose one witness tuple in the pure one-object model. Assign the constants tables on Maᵢ by copying the corresponding witness tables at m; individuals in A have a single possible value. Other rows are arbitrary. The choices do not interact. Universal pure truth therefore implies necessity at the constants, and failure of universal truth has a counterexample at its assigned letter (use the requirement for the negated formula). This is Logical Necessity with the stated side conditions.

Full tables give rigid comprehension at every endpoint: for current extension S take the table with extension m[S] at m, using componentwise transport. Along every continuation k the extension becomes exactly k[m[S]]. This verifies persistence and inextensibility: every old instance persists, and every later instance is the transport of an old instance, so any test holding necessarily of the old instances holds of every later instance, also with arbitrary further continuations. The construction includes nullary relations.

The sole true propositional atom is {1}. Its f-transport contains both j₀ and j₁, separated by a singleton table. A true strong atom would have to be this true atom, so Strong Actuality fails. Reflexivity also refutes its necessary form.

## B. Smooth free witnesses

Use the one-object monoid G free-product the free monoid on the witness letters, where G is the product of countably many two-element groups. Write Uₙ for the subgroup vanishing on the first n coordinates. Admit tables T satisfying, for every m, some n such that

T(kum)=T(km) for all k and u in Uₙ.

Equivalently every transport is fixed as a whole table by some Uₙ. This is transport closed; for abstraction take the maximum of the finitely many parameter bounds at m. Use singleton individuals. The witness construction of A still works: on every reduced word kaᵢg, g in G, prescribe the witness row at k, independently of g. These prescriptions are smooth: at a group element the whole table is invariant under G, and after a letter smoothness follows from that of the prescribed witness table. Unused regions can be empty. Thus Logical Necessity holds.

The scalar G (the words without letters) is admitted and witnesses Vicinity: every group position returns to the identity. Every true scalar contains some Uₙ. The scalar Uₙ₊₁ itself is admitted and true, and excludes a point of Uₙ. Thus no strongest truth exists.

## C. Smooth group with a terminal point

Use just G at the original object, with the same smoothness condition, and add a terminal object d with a unique arrow to it, absorbing all group actions. Its tables are full. Smoothness and abstraction are unchanged. The preceding vicinity and nonactuality arguments apply, and d has Actuality. Every point reaches d, where possibility and necessity are truth; consequently necessarily possible implies possibly necessary everywhere.

## D. Terminal atomic returns

Take exactly r,s and the arrows and reductions of [Two returns with a common image on all parameters from the entrance](atomic-two-returns.html). Add d as in C, with unique absorbing arrows from each object. Take full tables there. Prepend Z with the single entrance to s, arbitrary current extensions, and the two restrictions on the projected table a: j₀a=j₁a=x and eventually the Lⁿ rows equal the current row of hx. The terminal row is unrestricted. Indeed Lⁿa=hx eventually as whole tables: the return rows agree, the shifted rows eventually agree, and the terminal row agrees by absorption. This proves abstraction closure exactly by simultaneous eventual equality of all parameters, including at higher types.

At Z the current singleton, single shifted-row singleton and common two-return singleton from the two-return construction are all ordinary atoms: their only possible nonempty subtable is themselves, using return equality in the third case. Add the terminal singleton, likewise admitted and atomic. Each is a self-atom by the same current-only transport test, with the terminal case immediate. These exhaust nonzero tables from below: occupancy at hjᵢ forces eventual shifted occupancy. At the other objects full tables give ordinary atomicity at every relational type. The two returns still split the true r-atom after h. The terminal point gives necessary McKinsey.

## E. Atomless entrances and free witnesses

First build an old component with w,v,d. Replace the arrow f of [Self-atoms and two distinct returns](descriptor-entrance-to-two-returns.html) by fᵢ for i in Cantor space, with l_b fᵢ=1_w for b=0,1. The other nonidentity arrows apart from terminal arrows are fᵢl_b. These are precisely the normal forms by nonoverlapping reduction. At every relational type require the extension rows indexed by fᵢ, or by fᵢl_b for each fixed b, to be locally constant in i; all other rows are free.

These restrictions are transport closed by the composition equations. Moreover fᵢa varies locally constantly as a whole table: only its identity row varies, since l_b fᵢ=1 and f_k l_b fᵢ=f_k. The same follows for fᵢl_b a. This proves abstraction closure. Actuality holds everywhere by identity singletons. No scalar atom can occupy a continuously indexed row: a nonempty clopen support there splits into two nonempty clopens. The remaining scalar atoms are isolated-row singletons. Whenever true, their transports are identity singletons: for l_b the only endomorphism of w is its identity; for identity rows use the normal forms, noting that at w the singleton is true only at its identity; terminal rows are immediate. Thus all scalar atoms are self-atoms everywhere. Nevertheless fᵢ transports the true w-atom to a proposition split by the l₀ singleton.

Now prepend Z with free endomorphisms on witness letters. After **each word**, including the empty word, allow the descriptor entrances of [Self-atoms and two distinct returns](descriptor-entrance-to-two-returns.html) to every old object under every assignment of an auxiliary language with infinitely many constants per type. Use independent arbitrary Z-extension rows at each word and, independently for each word, one closed descriptor for all its old continuations. Individual markers name the constant individuals. Transport shifts these data. Abstraction closure follows by substituting the finitely many parameter descriptors separately at each word, exactly as in the descriptor entrance argument.

Every nonzero Z-table contains a self-atom. At a word use a singleton there alone; cancellation makes its transport there current-only. Otherwise use the fresh-symbol descriptor T∧C∧Atom(C), supported on the relevant word's old entrances alone. It is nonzero by assigning C an identity-row singleton at a fresh direct entrance to the witnessing endpoint. Whenever instantiated it equals the transported atom C. Conversely no ordinary Z-atom occupies the descriptor region: a fresh scalar symbol splits any nonzero descriptor there by varying its assignment at direct entrances. Thus all Z-scalar atoms are word singletons and are self-atoms. Actuality holds at Z.

For possibly witnessed possibility, assign a fresh letter to each satisfiable requirement at Z, copying its chosen tuple on the entire corresponding word subtree, as in A. For requirements satisfiable at old endpoints, use a fresh letter and assign the named constants there descriptors consisting of distinct auxiliary symbols; some direct entrance realizes the chosen assignment. The singleton individual domain throughout E permits simultaneous prescriptions for all individual constants. Every point still reaches d.

## Infinity in the terminal atomic returns construction

In D the individual domain is countably infinite. At each endpoint all current extensions at every type are available, independently of future restrictions. Hence the ordinary inductive test of finite cardinalities is available: the property of having externally finite current extension contains the empty extension and is closed under adjoining one individual, excluding the universal extension. Equivalently the ordinary finite cardinalities form an admitted inductive collection. Thus D satisfies necessary Infinity.
