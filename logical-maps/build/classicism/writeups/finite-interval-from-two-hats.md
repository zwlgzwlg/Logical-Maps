# Recovering a whole interval from one weak copy

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

**Theorem.** Assume locally that two-hat necessities are ND-necessary. If the universal property of propositions has a weakly inextensible coextension, there is a true proposition a for which **the entire interval of propositions entailing a is weakly rigid**. In particular, with Finite Weak Rigidity we get Actuality. The ordinary map implications then give all eight conclusions, including Finitude.

**Proof.** Let X be such a coextension and put q = ∀p Xp. This is true. By the definition of the second hat, the proposition ◇_ND q is two-hat necessary, witnessed by q itself. Hence it is ND-necessary. Expanding this gives a true a with
$$
   □(◇a \to ◇_{\rm ND} q).
$$

Set F(y) iff y ≤ a. This is persistent, since the condition is boxed. Suppose T necessarily accepts each present member of F. For each present p we have □T(a ∧ p), hence □□T(a ∧ p). Apply weak inextensibility of X to the test λp.□T(a ∧ p). We obtain
$$
   □∀p\,(Xp\to □T(a\land p)).
$$

Consider any visit and any local y ≤ a. If a is impossible there then y is bottom, which T necessarily accepts. Otherwise ◇_ND q holds there. If T(y) is false, the definition of ◇_ND applied to the local truth ¬T(y) gives a further visit with q and ◇¬T(y). But q gives Xy there, so the displayed formula gives □T(a ∧ y). Since y ≤ a persists, a ∧ y is y. This is impossible. Hence F ≤ T, as required.

If F is finite, take the conjunction of its true members by internal finite induction. It is true and entails every truth p, since a ∧ p is one of the conjuncts. This is Actuality. No assertion that X itself persists, and no Barcan step, is required.

The same proof works for relations of any fixed type using pointwise masking. The scalar instance alone suffices here.
