# Priority profiles with disagreeing mathematics

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.

**Claim.** In ZFC there is one model of C satisfying necessary Finite Weak Inextensibility at all types but failing Necessity of Arithmetic, Necessity of Analysis, Necessity of Second-Order Analysis and Non-contingency of CH. The arithmetic disagreement is at $e$. The analytical and CH disagreements are at $et$. This construction uses the map's priority profiles and the three set-theoretic grounds of *Stone terminals with infinite individuals*, section “Components that disagree”.

The crucial choice is to put a priority model **inside** each ground. Using the ground's ordinary extensional type hierarchy instead would lose necessary Finite Weak Inextensibility.

## The grounds

Write ZC for Zermelo set theory, with Choice in well-ordering form, without Replacement. Use three countable set-sized first-order structures
$$
 M_0\models\mathrm{ZC}+\neg\operatorname{Con}(\mathrm{ZC}),\quad
 M_+\models\mathrm{ZC}+\mathrm{CH}^*,\quad
 M_-\models\mathrm{ZC}+\neg\mathrm{CH}^* .
$$
Here $\mathrm{CH}^*$ says that every subset of $\mathcal P(\omega)$ injects into $\omega$ or is in bijection with $\mathcal P(\omega)$.

For clarity, the metatheory ZFC supplies all three. The rank segment $V_{\omega+\omega}$ satisfies ZC, since the power sets, subsets, finite products and well-orders needed for each of its sets still have rank below $\omega+\omega$. Gödel's second incompleteness theorem applied to this consistent recursive theory gives consistency of the first extension. For the second use the same segment computed in $L$. For the third, forcing with finite partial functions adding $\aleph_2$ Cohen reals is ccc and forces the indicated segment to satisfy ZC and the failure of $\mathrm{CH}^*$. An intermediate family of reals and all relevant function graphs have rank below $\omega+\omega$. A finite proof of contradiction in the ground universe would persist in the forcing extension, so the third theory too is consistent in the ground universe. Completeness and downward Löwenheim–Skolem now give the three structures. No transitivity or external standardness of their natural numbers is required.

## The components

Here are details of the priority construction to specify what is internalized. Its individuals are $\omega$ and all moves fix them. Words are in entrance letters $H_{i,n}$ and returns $R_i$, of priority $i$, with $i,n$ natural numbers. At a relational type with argument product $D$ (a singleton at $t$), a raw profile $P$ takes words to subsets of $D$. Write $P_w(v)=P(wv)$. At every residual $Q=P_w$ require the following equalities of raw functions.

* Some finite cutoff $c$ makes $Q_l=Q$ for every letter $l$ above $c$.
* $Q_{H_{i,n}R_i}=Q$.
* $Q_{H_{i,n}l}=Q_{H_{i,n}}$ whenever $l$ has priority above $i$.

Identify profiles agreeing on a broad tree, meaning a prefix-closed tree containing the empty word and retaining at every retained node all returns and, for each $i$, all but finitely many entrances $H_{i,n}$. Use all such classes. Read current extensions at the empty word. Every current extension occurs by a constant profile.

For each of $M_0,M_+,M_-$ use this construction internally over its own $\omega$, and take the external members of each resulting internal sort, at each standard type. These are the components $K^j$. At each fixed type the construction requires only Separation, power sets and finite products. Words have a numerical coding, trees are sets of words, and classes and quotient domains are obtained by Separation in power sets. Sets of outputs and computation tables for any fixed term are likewise bounded by fixed finite iterates of products and power sets. There is no requirement of a set of all types or of collecting a sequence of unbounded ranks. The argument below for arbitrary fixed tuples and terms thus applies in ZC, including the diagonal choice by a well-order on the indicated domain. Externally, induction on each standard term gives its internal interpretation under every assignment. In particular, equivalence in a component always uses its **internal** broad trees, and equality of two externalized elements is the structure's equality of the corresponding internal objects. The proof does not identify an external collection of word profiles with an internal one.

## The root with whole component coordinates

Use the [extension by whole components](priority-profiles.html#compulsory-letters-and-whole-components)
with ordinary natural numbers as root individuals and no extra letters.
Project all root individuals to zero in each ground. Interpret individual
names by zero, relational names by top. At each relational type take a
broad-tree class on the enlarged root arguments with independent whole
values in $K^0,K^+,K^-$. In particular the boxes use the internal
broad-tree comparisons of each component as well as the external comparison.

Each component has all the ordinary priority profiles of its own ground,
so the omission argument and the other common conclusions apply. Inside
ZC the graph of the numeral iterations on its $\omega$ exists by
Separation in a fixed product using finite computation sequences. Thus
Frege finiteness agrees with finiteness in the relevant ground. Its
naturals and the live stack propositions are infinite there. The closed
instances giving the Axioms of Infinity at $e,t$ therefore hold necessarily
at the root, as does Finite Weak Inextensibility.

## Disagreement

At individual type in the root and in each component the domain is the ground's natural numbers. Frege numerals are distinct, by counting properties of each finite size, and form exactly the number field by the preceding argument. The Peano guard $I^*_e$ holds, hence so does $I_e=\Diamond I^*_e$. The map's inductive definitions of sum and product give ordinary addition and multiplication of the respective ground. The true iteration graphs are available by current fullness, and induction forces their pairs into every relation used in the respective definitions. The fixed arithmetical sentence $\operatorname{Con}(\mathrm{ZC})$ is true in the root and false in $K^0$. Thus neither of the two boxes in the arithmetic instance holds.

At $et$ take as labels of reals the constant priority profiles for each subset of the individuals, with all extra coordinates fixed to bottom at the root. Take as number labels those for the singletons, allowing overlap as in the map. Use the induced zero, successor and membership graphs. Full current extensions over these labels give induction, extensionality and exactly one real label for each subset of the number labels. All of this is internal to the relevant ground. Reading the same arithmetic sentence on these numbers gives the two opposed first-order analytical instances, and therefore the second-order disagreement too.

Finally the map's structural CH says that every subproperty of the real field injects into the number field or is in bijection with the real field. Subproperties and function graphs range over exactly the ground's subsets and relations by current fullness. Consequently $\mathrm{CH}^*$ in $M_+$ and its negation in $M_-$ give real structures at the very same type $et$ with opposite verdicts. Each defeats one of the proposed necessity disjuncts. This proves the fourth failure.
