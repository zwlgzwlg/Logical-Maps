# Finite erasures with return

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 1 January 2027.

Add a return using eventual agreement to the erasure construction described in the second part.


## Erasures with an eventual return

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 1 January 2027.

**Counterexample.** There is a point with both Analytic Necessitisms, Countable Boolean Completeness at t and Finite Inextensibility, but with infinitely many individuals and infinitely many propositions. In particular it satisfies Finite Rigidity and fails Finitude.

The analytic principles hold vacuously. The problem is to prevent an infinite homogeneous set from being rigid while keeping all countable sets of propositions finite. The erasure model reduces this to a sequence on one finite support. We arrange a visit at which a single test built from this sequence sees an extra member on return. Only a quotient of sequences with a common finite support is needed.

### 1. Two sites

Use the forcing, directed graph and finite moves D of the erasure model. Work in the full forcing extension using sets of names from the ground. Supports are for names modulo forced equality. We never assume that the generic assignment is fixed by the group.

Both sites A and B have individuals ω with identity shifts. Use zero and top constants. At either site a row table with presentation S is as in the erasure model. For each status on S a row is given by a name for a subset of the entire local argument domain, supported on the surviving part of S. A shift h_D reads subsequent rows at D ∪ E in place of E. For a table on S its residual has a presentation on the survivors in S and depends as a whole just on the status on S.

For a type τ already formed at A, a **tag** is the class of an ω-sequence of A objects of type τ given by a ground sequence of names with presentations on one common finite S. Two sequences are equivalent when they agree at all but finitely many indices. For relational objects this means equality of the **entire** pair of tables at each of those indices. Write [xᵢ] for a tag and δx for the constant tag. Ground symmetries fix the indices and preserve eventual equality. Shifts act termwise and respect the quotient. A tag presentation also shifts to a presentation on the survivors. On products use one index for the tuple and take the union of finitely many finite exception sets.

Starting with individuals, at each relation type first form the A domain and then the B domain. The argument types at both sites have already been formed.

* An A object consists of two row tables, one on the A tuples and one on the B tuples. Use one common presentation S. Equality is actual equality of both entire tables.
* A B object consists of a row table on B tuples and a tag of the A type just constructed, again with one common presentation S. Equality is equality of the whole table and the tag. Write z for the tag projection. On individuals let zn = δn.
* The entrance H on individuals is identity. It sends an A object x to the pair consisting of its second table and δx. Thus zH = δ. The shifts commute with H, and z commutes with their componentwise action.

Finite supports may always be enlarged by ignoring the added statuses. For instance one may attach a tag to a B table on an unrelated support by taking the union. The projections are well defined on actual objects. The sets of presentations can be formed in the ground using Boolean truth tables for membership on the lower stocks, respecting equality. Each tag presentation uses a sequence from this same set of presentations at A. This gives a set at each stage. Output names obtained by equivariant prescriptions can be normalized by these membership values. We need no choice of presentation as a function of a quotient object in a term.

### 2. Term rules

Each site uses ordinary current membership at the empty move, quantification over its whole domain and actual identity. As in the [mixed return](proof-mixed-ch-return.html), two current computations specify the operation.

Let the current row prescriptions of a term on its parameters at A and B be u and v respectively. These are given by the ordinary clauses using proper subterms. For an abstract they evaluate the body with any local tuple of arguments, leaving the newly bound arguments free in that row. Define its A value f(x) by the two rows at D

    u(h_D x),       v(H h_D x).

Define its B value f'(y) with row v(h_D y) at D and tag

    [ f(xᵢ) ]     where z(y) = [xᵢ].

This is independent of representatives by eventual agreement of the entire finite tuple. The A value has already been computed before attaching the B tag.

For admission, take names on a finite S for the parameters. In either row computation the entire shifted parameters are fixed modulo forced equality by automorphisms fixing the surviving labels. The prescriptions are equivariant by induction on terms with quantifiers ranging over equivariant whole domain names. The resulting names for the rows have the required support bound. The A term value therefore has a presentation on S. In the B tag calculation take names for the components xᵢ with presentations on S. The preceding A computation applied for every i gives a ground sequence of presentations on S. The calculations use the actual interpreted operations, so equality of parameters suffices even for representatives of different supports. The shift identities follow from union of moves and termwise action on tags. The entrance identity Hf(x) = f'(Hx) follows from zH = δ and the B row prescription.

For application the rows are sections at the correspondingly moved argument, and at B the tag is the sequence of A sections. This gives the current clauses including those at higher arities. The shift, entrance and tag identities characterize the output from its two current prescriptions, so substitution and both conversions follow from the current identities and the same equations for compositions. Current singleton tests exist, by putting a singleton at the untouched status on a common finite support and empty rows at other statuses, with the unused table or tag empty. Thus literal equality is detected. The current interpretations validate H. H-equivalent bodies agree on all local arguments at both sites, including all fresh inputs, whence their abstracts have equal tables and tags. This verifies C with the theoremhood condition.

* At A a proposition is necessary iff it holds at all A shifts and on all shifted entrances to B.
* At B it must hold at all B shifts and its tag must equal δ⊤, i.e. its representative must be necessary at A for all sufficiently large i.

For instance necessary inclusion at B requires inclusion at A eventually for the componentwise representatives. This follows by computing the universal implication as a term. At index i the A operation applies the quantifier over the full A domain before passing to the quotient. We never have to extract a sequence of witnesses, assume surjectivity of z or transfer a first-order formula across the quotient.

### 3. Arithmetic, small scalar fields and no real structures

The two-copy argument applies at both sites. If a condition forces a unique answer from parameters supported by S and an integer, strengthen it to name an answer x with presentation T. Copy this condition and the supports off themselves by a graph automorphism g over S. Identify copied forcing classes with their originals, so the common extension forces equality of the answers x and gx. A single further graph label b can kill all of T outside S without touching S or gT. Then h_b x = h_b gx = gx = x there and the residual gives an S-presentation. This works below any condition forcing existence. The argument uses equality of entire objects, including tags at B.

At A the scalar tables on S are just two Boolean tables on finitely many statuses. Thus there are only finitely many actual scalar values on S. The corresponding assertion at B is false, since even sequences of two different fixed A values modulo eventual equality give infinitely many tags. The countable completeness premise is local at A. At either site all numeral iterates at each counting type have invariant names, and their set is an available current inductive predicate. Each iterate counts precisely the corresponding ordinary finite size by induction with singleton adjunction and deletion. In particular every internal countability injection into any such numeral field gives a partial numerical list by inversion. The two-copy argument applied to the fixed graph puts every value of this list on the support of the graph. Thus countable scalar fields at A are finite and have their Boolean joins. There are infinitely many propositions already from the distinct survival tests on labels, and the individual field is infinite.

The ordinary arithmetic on the individuals is admitted at both sites. For a purported real structure compare its Peano system with that arithmetic. The unique code of a fresh class real must have a presentation on the structure's finite support, by the same two-copy argument identifying the copies of that fresh class. The real is a current predicate of individuals by giving its bits at untouched status and nothing elsewhere. Its trace read from the reduced presentation has a name on the fixed support. Copying the whole stronger condition again, now separating the fresh class from its copy and prescribing opposite fresh bits, gives the contradiction in the core proof. For B codes, the residual has a ground sequence of presentations all on S because each entry in the original sequence uses the same T. The residual therefore has a name on S even when there are infinitely many possibilities for its tag. This is the only support conclusion the trace test needs. There is no real structure at either site. The A box test therefore excludes its possibility, giving both analytic schemas.

### 4. Finiteness

Suppose F inextensible at A, presented on S, with infinite current field X. The erasure tester of the core proof, with second table full, applies unchanged. Namely for b outside S not killing S, test fixation by h_b only when b is hit and alive. This test accepts every old tuple necessarily. Since h_b F = F, weak inextensibility gives h_b x = x for every x in X. For each x choose b killing the extra labels of a presentation of x. Thus all members have presentations on S.

In the ground fix a well-order of the set of presentations on S. At each index i take the first presentation whose actual tuple belongs to X and differs from those already taken. Use defaults if necessary. Each individual selected value xᵢ has a name supported by S because each entry of this enumeration is fixed modulo forced equality by the stabilizer of S. Only the current names of the selected tuples need this invariance. We do not assume that the selection itself commutes with shifts. In our extension the xᵢ are distinct and all belong to X.

Write Y for the current field of HF at B. Every y in Y has **diagonal** tag. Indeed take at A a tester full in its first table and in the second table accepting exactly tuples whose tags are diagonal, at every status. This predicate has invariant name by the definition of the domains. Every original tuple necessarily passes since zH = δ and shifts preserve diagonality. Apply weak inextensibility of F. No definition of H[X] at B is required.

For each i take an A tester Uᵢ with full second table. Its first table omits just xᵢ when all labels in S are untouched, and otherwise is full. The selected name for xᵢ is supported by S, so these prescriptions give a ground sequence of A presentations on S. Resetting the table to full when a support label is hit or killed avoids carrying information from a selection after its support is lost.

Take at B the tester with full B table and tag [Uᵢ]. It necessarily accepts each y in Y. Indeed write z(y) = δx. For this fixed x the set of shifted tuples h_D x is finite, as its presentation is on a finite set. Hence for all but finitely many i no shifted tuple equals xᵢ. For each such i, Uᵢ necessarily accepts x at A. This is exactly the B box test.

But HF does not entail this tester at B. Its tag is δF, and at **every** i current inclusion of F in Uᵢ already fails at xᵢ. This contradicts weak inextensibility at B, which inextensibility at A requires. Thus every inextensible field is finite, as claimed.

The construction is in a set forcing extension of ZFC. As in the mixed return, a finite contradiction in the recursive many-sorted Henkin presentation would persist through that forcing. Equivalently use ordinary first-order completeness back in the ground. No additional consistency assumption is required.

## The underlying erasure model

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 1 January 2027.

**Result.** At one point Countable Boolean Completeness at t and both Analytic Necessitisms hold while Finitude fails. Every weakly inextensible field has all its current members supported on a **single finite label set**. If infinite, it has a sequence of distinct members admitting a name on this same support. This removes the infinite anonymous orbit objection to adding an elementary numerical excursion to kill rigidity.

Use ZFC and a set forcing extension. One can descend consistency by forcing any hypothesized finite contradiction. Use individuals ω and ordinary zero and top for nonlogical constants in any set signature.

### Forcing and names

On a countable label set I fix in the ground model the random directed graph G without loops. We use just the following familiar properties. A new vertex can have any prescribed incoming and outgoing adjacencies to a given finite set, and finite induced isomorphisms extend to automorphisms. Build the graph by ensuring the finite demands successively and use back and forth. In particular any finite configuration can be copied disjointly over a specified finite common part.

As in [the symmetric Cohen classes](symmetric-cohen-classes-with-new-numbers.html), force by partitions of finite label sets with finitely many bit decisions on ω per class. Preserve all old equivalences, inequivalences and decisions on extension. Labels in a common generic class have the same binary real. Different classes have different reals by density. Denote the real of a by d_a. The ground automorphism group of G acts by permuting labels, including on forcing names. A finite set S supports a name if each ground automorphism fixing S pointwise fixes the name modulo forced equality. This acts on names, without assuming the generic itself is fixed.

At each type use sets of names, of sufficiently high bounded rank. All rows below are names for subsets of a previously named set of tuples. Such names can be normalized to Boolean membership values on a fixed set of candidate names for those tuples and taken with a finite table of status indices. Thus there is a ground stock containing representatives for every permitted prescription, including definitions from the whole preceding stock. Support modulo forced equality is unchanged by this normalization.

### States and domains

A move is a finite set D of labels. Compose by union. The status of a is dead if G(a,b) for some b in D, hit if a lies in D and is not dead, and untouched otherwise. Union takes the maximum in this order, dead above hit above untouched. Write h_D for shift, h_b for a singleton shift. Individuals do not move.

In a generic extension a relational object x consists of an **exact** tuple extension x(D) for every D. The tuple arguments come from the lower type domains. Its shift has rows (h_D x)(E) = x(D∪E). To specify the admitted objects, for each finite S in the ground take the following ground names.

* Give a row for every realizable vector of statuses on S, used for all moves with that vector.
* The row name must be supported by the members of S still alive in the vector. In particular all rows are supported by S.

Take all evaluations of these names as the domain, identifying tables by actual equality at all moves. A table from S has at h_D a presentation on S minus the dead labels. Indeed all dead statuses remain dead, and the initial hit statuses of the survivors are fixed constants in the residual prescription. At every later vector the stipulated support of its row is contained in the surviving support required for the residual. Induction on types gives equivariance of the stock, with moves relabelled along with the graph. Current quantifiers range over this entire domain. Current subsets with any supported name are available by giving this extension on the untouched vector and empty elsewhere. This includes all current singleton tests.

Compute an abstract at move D by the current computation on the shifted free parameters, with **every** fresh local tuple supplied at the binder. Here is the important support check. Choose a finite S covering the presentations of all parameters. At any status vector on S, each shifted parameter as a whole table is determined by that vector and has a name supported by the surviving part of S. The current computation on such objects is an equivariant set operation on names. In particular a quantifier uses the entire stock, invariant as a set of interpretations, and a newly bound argument ranges over it, not over names on S. Hence the full resulting row has a name on just those survivors. This works also for sections, identity and the property of a specified singleton. Apply this induction to the usual logical operations and terms. Composition of shifts proves commutation with transport, substitution and both conversions. Current singleton tests separate literal equality. Equivalence of H-theorems on all shifted assignments and all bound tuples gives identical abstract tables. This verifies C, with necessity testing all finite D. Equivalently this is a one-object action model. Closed pure truths do not depend on D.

### Scalar finiteness of lists

Use one forcing observation repeatedly. Suppose a unique value is specified using a tuple of names on S and an ordinary integer. Choose a condition p forcing uniqueness and a particular name x with presentation T as the answer. Enlarge the finite carrier of p to include S and T. Copy the whole carrier by a ground graph automorphism g fixing S and moving its complement in the carrier disjointly. The union of p and gp, **identifying each copied label with its original in the partition**, is consistent, since all its bit decisions agree. It forces x = gx by uniqueness. Choose b outside both carriers that kills T minus S, avoiding S and gT. This uses the directed extension property. Then h_b fixes gx and h_b x has a presentation on S. Thus the common refinement forces that the answer has a presentation on S. The argument works below any starting condition forcing existence, by first deciding a name. This is a density assertion about each answer. It does not stipulate a uniform name for a whole list.

For t the set of actual tables presented on S is finite, at most two to the power of the number of status vectors. In fact they are simply ordinary Boolean tables on the finitely many vectors. Thus no admitted numerical function into t can have infinite range. This applies also to partial functions with a unique value wherever defined. All Frege number fields are exhausted by the standard iterates, since their current set has an invariant name and is inductive. Each iterate counts ordinary finite size by deletion and finite unions of haecceities. Consequently, applying the unique-value argument to the inverse of a countability injection, for **any** counting type, shows that a countable scalar field is finite. Its finite Boolean join exists. Yet the scalar testing survival of label a exists for each a, and different labels are separated by an erasure killing just one of the pair. Thus the scalar domain is infinite, and the individuals are already infinite.

### No real structure

The ordinary numerical and arithmetic fields on the individuals are admitted and satisfy induction. As in [the two arithmetic readings](proof-independent-labelled-arithmetic.html), compare a purported real structure with this Peano structure using the least relation closed under simultaneous successor and containing the two zeros. Induction on both sides proves a bijection. The resulting trace table on codes and ordinary numbers is a C abstraction, supported along with the structure. Its real codes represent every present predicate of individuals, uniquely by trace. The actual predicate d_a is available for any a, using its bits when a is untouched and the empty row otherwise.

Take a condition forcing such a structure, fix a finite S covering its parameter supports and the initial condition, and take a fresh a. Refine to p deciding a name x on T for the unique real code of d_a. Include a in p. Copy p as above over S, and identify the copied classes with their originals. This makes d_a and d_ga equal, so the common condition forces x = gx. The same erasure b therefore yields, on this condition, a code h_b x having a presentation supported by S.

This is impossible even on a further condition. The name for its trace is supported by S, since the trace computation uses only that code and the original structure. Copy the **entire new condition** over S again, now keeping the class of a and its copy separate. We can and do require from the start that a be in a class disjoint from S. The two copies can be joined over the shared S-classes, since all their previous decisions agree there. Give the two classes opposite bits at one unused index. The same S-supported trace would equal both reals. This contradiction excludes real structures at every type, hence excludes possible real structures. Both analytic schemas hold vacuously.

### One common support for a weakly inextensible field

Let F have presentation S. Fix b outside S not killing any member of S. Then h_b F=F. On any tuple type use the tester with full row except when b is hit and alive. There its extension consists of the tuples z satisfying h_b z=z. This is admitted on the single label b. Indeed this set has a name fixed by every graph automorphism fixing b, and in the dead case the row is full.

Every original tuple x necessarily passes. On any move D activating the test we have b in D, so h_b h_D x=h_D x. This applies after every further move as well. Weak inextensibility of F therefore gives inclusion. At the singleton move b the test is active by irreflexivity and h_b F=F. Hence each current member x satisfies h_b x=x. Given a presentation T for x, choose b disjoint from S and T killing all of T minus S and none of S. The residual presents x on S alone.

If the field is infinite, take in the ground a well-order of the stock of tuple names with presentations on S. Select the first name giving a current member, then the first giving one different from all those already used, and continue, with fixed defaults if it stops. The resulting sequence has a name supported by S. Indeed every individual name in this ordered stock is fixed modulo forced equality by the stabilizer of S, as is the field. Thus the computation with the fixed enumeration is invariant, whether or not the group preserves the syntactic ordering of names. The current graph is available, with empty data off the untouched vector.

The argument survives extra commuting moves if the tester is admitted with this same prescription on every ordinary observation, and full on independent extra entries. On a composed ordinary move m the only required equation is h_b m h_D x=m h_D x when b lies in D. At b alone the whole tuple comparison must include all extra data.

**Scope.** The unmodified model has the rigid infinite individual field, since all its moves fix the individuals. Finite Rigidity still requires a move forcing the common-support sequence to have an extra index, or another obstruction to rigidity for such sequences. The return will supply the additional finiteness argument.
