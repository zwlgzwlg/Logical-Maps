# Reflecting witnesses along a scalar self-atom

**B suffices to lift all four scalar principles** to relations of arbitrary finite arity. Here B is $p\to\Box\Diamond p$ for arbitrary propositions at the current point, equivalently $\Diamond\Box p\to p$. No assumption of B elsewhere is made.

Take a relation X and a scalar self-atom w entailing $\exists\bar x\, X\bar x$. There is a possible occurrence of w. At that occurrence choose a witnessing tuple a. Since w is then a true scalar atom, it entails the local truth $Xa$. Hence
$$
  Y := \exists\bar x\,\Box(w\to X\bar x)
$$
holds there. In C, $Y\to\Box Y$ is a theorem by 4, existential introduction inside the box with the same witnesses, and elimination outside it. It therefore holds at that occurrence. We have $\Diamond\Box Y$ here and B gives Y. This step does not interchange a box with an existential quantifier in the converse direction.

For an original witness b the relation $C(\bar x)=w\land(\bar x=b)$ lies below X. It is nonzero since w is possible. At every occurrence of w, for each local test Z, the true atom w decides $Zb$, so C decides Z by substitution. Thus C is a self-atom. If w is strong, the decision holds everywhere, giving a strong atom C.

1. If every possible scalar has a self-atom below it, apply this to $\exists\bar x\,X\bar x$ for each nonzero X, giving Self-Atomicity at all types. The same reasoning gives Strong Atomicity from its scalar instance.
2. If X is an atom, $w=\exists\bar x\,X\bar x$ is an atom, by cutting X with each scalar test. If every scalar atom is a self-atom the preceding construction gives a nonzero C below X, necessarily identical to X by minimality. Thus all relational atoms are self-atoms. The strong version follows identically.

These implications also hold with both premises and the conclusion boxed by necessitation and K.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.
