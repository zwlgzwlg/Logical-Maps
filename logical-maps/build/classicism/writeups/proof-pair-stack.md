# A stack of pairs

OpenAI Codex (GPT-6), prompted by Daniel Kodsi. 31 December 2026. A related finite-support construction was found independently by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi.

A single site admits every current extension and all propositional tables. The support restriction on later rows defeats Inextensible Comprehension at type $et$.

## Individuals and words

Use letters H,R chronologically, erasing HR. Words reduce uniquely to R^m H^n. Individuals are (i,x), with i in an uncountable set I and x an infinite binary stream. H prepends 0, R drops the first bit. Use an all-zero stream for individual names and top for other names.

Let G be the additive group of all arrays of bits indexed by I × ℕ. It translates each stream by its row at i. Write L and D for prepending zero and dropping a bit on each row. At the word w = R^m H^n use g_w = L^n D^m g. Thus (g_u)_v=g_{uv} and shifting g·a along w gives g_w·a_w. Write K_n=ker D^n.

## All types

Induct on types. For a relation type (possibly t) with lower argument domains having product A, take actual tables P with P(w) a subset of A. At each w = R^m H^n require that P(w) is invariant under translations k in K_n vanishing on some countable set of rows i, chosen for this table and word. The action on tuples is coordinatewise. At n=0 no restriction is imposed. Use literal identity of tables.

Set P_u(v)=P(uv) and (g·P)(w)=g_w·P(w) by direct image. Translations preserve the restriction by commutativity. Shifting preserves it since the final H-exponent of uv is at least that of v. These operations satisfy the same action and compatibility laws as on individuals. Moreover each shifted value P_w, w = R^m H^n, is fixed as a whole by K_n off countably many rows of I. Indeed take the union of the supports for P(wv) over the countably many v. For v = R^r H^s, k in K_n induces L^s D^r k in K_{max(n-r,0)+s}, the group for wv, and it vanishes on those same rows. The shifted-individual assertion holds using just its own index i.

## Interpretation

At w application takes the section on the shifted argument. At w an abstraction takes the current value of its body with the parameters shifted along w and the bound argument ranging freely in the same kind. Identity, Boolean operations and quantification use the usual current tests at each word. These tables are admitted, commute with shifts, and are equivariant under G. For application, pin the argument shift and the operator shift by the preceding paragraph. For abstraction, pin the finitely many shifted parameters. Body equivariance gives invariance of the entire resulting extension as the other arguments range freely. Equivariance at an arbitrary word uses g_w in the body or section, a bijection at every type. Shift compatibility follows by concatenation. The logical tests are invariant, including the test of fullness for quantification. Thus structural induction gives all three claims together. Treat names as parameters in equivariance.

This gives substitution and beta by the section rule, eta by equality on all rows, and Logical Equivalence since H-equivalent bodies agree for every shifted assignment and every fresh bound tuple. Predicative identity agrees with literal identity by free current subsets. Necessity tests all words since truth at every word is precisely identity with top. The relation order is rowwise inclusion on the whole argument domain at each word.

## Verdicts

Every current extension is available (put empty rows elsewhere), hence Relational Choice by ordinary choice. Arbitrary propositional tables are available since translations act trivially on the empty tuple. Thus Boolean Completeness at t holds by union or intersection. These verdicts hold at every visit. Converse Witnessed Possibility holds since at any word the shifted witnesses are still values in the single kind, and the formula is pure. At each counting type, the external successor orbit of zero is an available inductive field, so an internally countable family is externally countable. Its rowwise union is admitted since at each word the union of the countably many supporting sets of indices is countable. This gives necessary Countable Boolean Completeness at all relational types.

Suppose Y is inextensible and currently contains all individuals. At H its extension must lie in the image of H. Indeed, for any individual outside this image use a test full except for that individual at the single reduced word H. This test is admitted by pinning its index, and necessarily accepts every original individual. Weak inextensibility at the source gives the claim.

At H, the projection by R of this extension must cover all individuals. Otherwise, at this visit use a test full except for a missed individual at the single reduced word R. It necessarily accepts each current Y-member, yet fails to contain Y on returning since HR is the identity. This contradicts weak inextensibility at H.

Consequently Y(H) must consist of precisely the streams beginning with zero, at all indices. A flip of bit zero at any unpinned index contradicts its required invariance. Both Inextensible Comprehension and its necessitation therefore fail.
