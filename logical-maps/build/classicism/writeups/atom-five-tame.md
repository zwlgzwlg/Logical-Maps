# Pulling back a rigid part with just one atom

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

**Theorem.** Over C, local 5 and local relational Atomicity make the property of rigid parts of any rigid relation weakly rigid. Consequently **5, Atomicity and Tame Rigidity imply Rigid Power**, all hypotheses local. ND, Gallin Extensional Comprehension or Plenitude suffices for 5.

This combines the restriction in the restriction to an atom with the local argument from [Bacon's Lemma C.6](atomicity-and-rigid-comprehension-imply-rigid-power.html). We need neither necessary Atomicity nor Rigid Comprehension.

Let F of type τ be rigid, with x ranging over its argument tuples. Write P(Y) for Rigid(Y) ∧ Y≤F. Both conditions persist, so P is persistent. Suppose T necessarily accepts each actual P-member but P≰T. Take an atom W at τt below P∧¬T. Put

    D(x) = □∀Y (W(Y) → Y(x)),       X = F ∧ D.

For each present x, D(x) is settled by 4 and 5, so necessarily settled by 4. Weak inextensibility of F gives necessary settledness for all members of F, including fresh ones. Thus X is persistent. At any visit, if a test U necessarily accepts each current X-member, ¬D∨U necessarily accepts each current F-member by settledness. Therefore F≤¬D∨U and X≤U. This proves X rigid, so P(X) and □T(X).

For each current member x of F we have □∀Y(W(Y) → (Y(x) ↔ X(x))). In the positive case use D(x) and persistence. In the negative case W does not entail the evaluation predicate at x, so as an atom it entails its complement, and ¬D(x) persists. Weak inextensibility of F extends this comparison to all F-members necessarily. Both Y and X are then rigid parts of F wherever W(Y), so they are coextensive there and identical by their weak rigidity. This is impossible since W is nonzero and excludes T while X necessarily passes T. Thus P is weakly inextensible. Tameness at τt upgrades it to rigid.

**In fact the same hypotheses yield Weakly Rigid Power.** Given an old rigid F, let Q(Y) say that Y is weakly rigid and Y≤F. We claim Q=P literally, even without Tame Rigidity. Otherwise Q∧¬P contains an atom W. Form precisely the same D and X. X is a rigid part as before, and wherever W(Y), Y and X are coextensive and **weakly** rigid, which already gives equality there. This contradicts ¬P(Y). No persistence of Q was used. Consequently Q is weakly rigid. Tameness at τ alone lets us start this argument with any weakly rigid F.
