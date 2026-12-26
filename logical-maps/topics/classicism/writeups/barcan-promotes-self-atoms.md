# Promoting the self-atom implication with propositional Barcan

## 1. A propositional promotion lemma

Use the Boolean order and the usual C facts that entailment persists, identity is necessary, and necessary coextension gives identity. Write A and S for propositional atomhood and self-atomhood.

Assume Barcan-t and just the propositional instance of S(x) → A(x). First every actual propositional atom a is strong. For each actual y, either a ≤ y or a ≤ ¬y, and the disjunction persists. Apply Barcan-t to the property λy.(a ≤ y ∨ a ≤ ¬y). Consequently a is necessarily an atom whenever possible there: the deciding property rules out every nonzero proper part.

Now fix any actual proposition x, and form the proposition

$d=x\land A(x)$.

Necessarily, wherever d is true it is a nonzero part of an atom x, hence itself an atom. Thus d is either bottom or an actual self-atom. In the latter case it is an atom by hypothesis and therefore strong by the preceding paragraph. In either case we have □(◇d → A(d)).

But □(S(x) → d = x): at any self-atomhood of x, its defining boxed conditional gives necessary equivalence of x and d. It follows that □(S(x) → A(x)). This holds for every actual x. A second application of Barcan-t, this time to λx.(S(x) → A(x)), gives □∀x.(S(x) → A(x)). The trimming operation d is what permits this application without assuming that arbitrary actual propositions are self-atoms.

For completeness the type reduction is internal to C. Put s(X) = ∃ū.Xū. An atom X has atomic support s(X): a possible propositional part b of the support cuts out the nonzero relation λū.(Xū ∧ b), which must equal X. Hence a self-atom X has self-atomic support. If that support is atomic, any two nonzero complementary pieces of X would both have support equal to s(X). Necessarily at an occupancy both pieces would then be instantiated, contradicting the atomhood of X there. Thus X is atomic. All cuts and supports here are abstracts, not externally chosen subrelations. Necessitating this reduction proves the required schema.

## 2. A finite category with parallel non-retractions

Use objects B,W,V. Include a zero arrow between every ordered pair, with composition absorbing zeros, and take 1_B to be its zero endomorphism. Include the other identities and two additional distinct arrows a,b:W→V. There are no other arrows. This is associative: the only composites of nonzero nonidentity arrows with one another are absent. Evaluate at B.

Use the full-table semantics of the [finite fork construction](finite-fork-over-unique-return.html), with singleton individuals. Explicitly, at each relational type an entity at X assigns to every f:X→Y an arbitrary set of argument tuples at Y, recursively on type. Transport along h reads the old row at fh for the new row f. Abstracts assign the extension of the body on all local tuples at each arrow, with transported parameters. Composition proves the substitution/transport law. All current extensions, in particular literal-identity singleton tests, are available; necessary coextension is agreement of all rows. This is the full-table verification of C, unchanged by the new composition law. Use top relational constants throughout.

Every h out of B has a left inverse, so transport is injective at every type. This gives the necessity of distinctness. There is a unique return r_X:X→B from every object. For any current extension E at B use at h:B→X the inverse image of E under r_X on tuples. Since r_Y f = r_X for every f:X→Y, membership and nonmembership persist, proving Gallin comprehension.

At each type choose the rows of a binary relation at B independently to well-order the respective finite target domains. At any continuation the current row is the chosen well-order, proving Modal Well-Ordering. No persistence of the order is required.

At each X the scalar {1_X} is a true strong atom. Indeed its transport along h consists of the left inverses of h. There is at most one: for source B use uniqueness of returns; for the other sources only identities are split monomorphisms. Thus each transport is empty or a singleton.

For two-hat necessity at X take the guard q={1_X}. If at h:X→Y we have ¬□_ne¬q, test that negated existential with the true singleton {1_Y}. There must be g:Y→Z with gh=1_X and some k with kg=1_Y. Hence g and h are inverse isomorphisms. This category has only identity isomorphisms. The guard therefore works for every truth, at every object.

At B a self-atom cannot occupy an exit to W or V: the identity and zero endomorphisms at its target both reproduce that exit, so the transported relation has two occupied rows and is not atomic. Consequently a self-atom is supported on the identity row alone, where self-atomhood forces atomicity.

At W the scalar {a,b} splits. At either occupied arrow its transport is exactly {1_V}, because postcomposition by the zero endomorphism gives a zero arrow. Thus it is a self-atom. Unlike the finite fork's pair of returns, this pair does not split the transport of any true identity atom. W is accessible from B.

## 3. A common continuation below an atomic stage

Let K be the Cantor group of binary sequences under coordinatewise addition. Use objects A,W,Z, with loop groups K at A and Z and just the identity at W. There are arrows i:A→W, j:W→Z and r:A→Z, each family indexed by K. Precomposition of i by an A-loop translates i; postcomposition of j or r by a Z-loop translates its index. Precomposition of r by an A-loop fixes r. Finally ji is the direct arrow indexed by j, independently of i. These rules are associative, in particular on the two sides of ji. Evaluate at A.

Again use singleton individuals and top relational constants. For each relational type let T_X denote its local argument-tuple domain. At Z use all locally constant maps K→P(T_Z), with discrete codomain. At W use an arbitrary current extension and a whole Z entity. At A use independent locally constant maps K→P(T_A) and K→P(T_W), and a whole Z entity. These are precisely the indicated arrow tables. Transport is by precomposition: an A-loop translates the first two maps and fixes the last coordinate; i gives the current W row at i and the unchanged Z entity; j and r give the appropriate translates of that entity.

Here is the closure check for the restriction on tables. The translates of a locally constant map on compact K are locally constant as whole maps in the translation parameter, since a finite initial segment suffices uniformly. Hence along each indexed arrow family every finite tuple of transported parameters is locally constant as a tuple of whole entities. Evaluating an abstract on all target tuples therefore gives a locally constant extension-valued map, irrespective of quantifiers in its body. The W and Z coordinates agree under composition by the stated transport rules. This proves term closure and transport by induction, including for higher-type arguments not in the image of an entrance. Every current extension is available by a constant map on the loop coordinate or an unrestricted W row. Thus the same singleton-test and necessary-coextension verification of C applies.

At A the scalar algebra is three independent copies of the clopen algebra of K. Every nonzero element splits on a clopen patch. Nevertheless the scalar with empty loop and Z coordinates and full W coordinate is a self-atom: at every occupancy its transport is the W identity singleton, with empty Z coordinate. Its W coordinate splits into two nonempty clopens.

From each object any two arrows have a common continuation to the very same direct or loop arrow at Z, by the composition rules and translations. Thus possibly necessary implies necessarily possible for every scalar at every object. For vicinity at A use the guard consisting of all A-loops only: each such loop can return by its inverse to any current truth. At W use the identity singleton, and at Z use all loops. These guards are admitted and establish necessary-vicinity.
