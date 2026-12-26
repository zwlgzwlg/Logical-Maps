# Branching forecasts with Barcan and rigidity

A positive object specifies one negative reading and codes its return by sampling its subtrees. The sample belongs to the object, so every available negative tester can be lifted with any prescribed current extension. This gives necessary Weakly Rigid Weak Rigidity and Barcan while the two points disagree on arithmetic. Identity is a greatest fixed point. This lets us prove persistence without supposing that externally finite paths decide identity.

## The two universes

Initially take a standard positive presentation A, a negative set universe B presented in A, and a set structure T presented and countably saturated in B. Write j for the numeral embedding from B into T. We need an elementary e:A→T with its graph on $V_{\omega+\omega}$ in A, and different arithmetic in A and B.

Here are ZFC details for obtaining these requirements. Take λ=|$V_{\omega+\omega}$| and a regular κ sufficiently above $2^\lambda$. For B use a recursive set theory true in H(κ), with separation, collection, choice, the low towers and sufficient powersets for completeness and countable saturation of countable-language models. Add all true Π₁ arithmetic sentences. Its arithmetic consequences cannot be all arithmetic truth (they are arithmetically definable). Add the negation of a true arithmetic sentence not proved. Require an internally countably saturated set model T satisfying, externally, each sentence of Th(H(κ)). Finite satisfiability follows because consistency of each finite conjunction is true Π₁, and B can construct a countably saturated model of that conjunction. One can use ZFC minus Powerset with existence of the low towers, constructing the countably saturated model of size at most the continuum. Take the expanded B externally λ⁺-saturated of size at most $2^\lambda$. Thus T externally has the saturation needed to embed the low segment partially elementarily. Take A elementary in H(κ), of size λ, containing that graph, the entire low segment and the presentation; extend the partial embedding to e on A.

Use the two-parameter construction of [Recurrent arithmetic with array shifts](array-shift.html). Work in the positive universe A with standard numbers and its whole low segment $V_{\omega+\omega}$. It presents a negative universe B with a different answer to a fixed arithmetic sentence. B in turn presents T, countably saturated in B. We have $e:A\to T$ elementary, with its graph on the low segment in A. Write $j$ for numeral transport from B to T. All positive sets on which we actually apply the graph will be low, including subsets of any one fixed raw product. A can inspect B and its presentation of T.

Recall the mixed language at B. Local variables range over fixed shapes in $D=V_{\omega+\omega}^B$. Future variables range over specified sets in T. Only numerals $j(b)$ cross from the local to the future language. Fixed T formulas can use parameters in $e[A]$. The available local data belong to $L\prec D$, and available future data have the form $e(F)(h)$ for $h\in H\subseteq\omega^T$ and F a function in A on numbers. Both L and H have enumerations by positive reals in A, and H contains zero and is closed under pairing and projections. For low output shapes take F low by replacing ill-shaped values with defaults.

We use two facts of the cited construction. A mixed existential with available parameters has available witnesses. Also, any fixed mixed test on tuples of local and future variables can be written as a local test with one extra real consisting of the bits of a single T-table on the future variables and $j(b)$, $b\in\omega^B$. Indeed one eliminates future quantifiers by guessing their test traces and checking every bounded block, using saturation for joint realization. Pack the finitely many remaining T tests by numerical tags. With parameters fixed, the resulting local set and T-table can be formed **separately**, the former from local parameters and the latter from future ones. They are available on available parameters by elementarity of L and section in A respectively. These facts also apply with any fixed low A sets transferred by e as T parameters.

## The two readings

Individuals are singletons. Describe each relation on a full tuple, allowing the empty tuple. Use raw shapes first. At negative take $(Y,V,z)$ as in the cited construction. An argument has local component $Y'$ and future components $(V',z')$. With $a,t$ the tuples of these components, the current reading is
$$
                  (a,\{b:V(t,j(b))\})\in Y.
$$
The local set Y and future table V have the indicated shapes over lower arguments. The tag z is a positive raw entity of the same type in T. Write $z(y)$ for this projection.

A positive representative P is a tree on finite numerical strings. Each node carries

* an arbitrary current extension X on positive raw arguments,
* codes for available Y and V of this relation type,
* a code for one $h\in H$.

Use real indices and low functions for the codes, with fixed defaults. With $P_n$ the immediate subtrees, put
$$
          J(P)=(Y,V,e(n\mapsto P_n)(h)), \qquad K(P)=z(J(P)).
$$
The current positive reading uses X at the root. Apply J and K componentwise on tuples. All tree shapes have finite rank above $\omega$ by type induction, since only lower *argument* shapes enter X,Y,V. Thus J and K are set calculations in A. In particular **any available negative representative lifts** with any specified positive current row. Use its Y,V codes and, for a tag $e(F)(h)$, put $P_n=F(n)$. There is no requirement that every subtree be valid.

At a relation type let $C_+(P,Q)$ say that current rows agree on related lower tuples, including pairs of distinct representatives of the same tuple. Define $C_-$ at negative in the same way. On positive raw pairs take the greatest fixed point E of
$$
  \mathcal D(U)(P,Q)= C_+(P,Q)\land C_-(JP,JQ)
                          \land e(U)(KP,KQ).
$$
This is an ordinary monotone operator on subsets in A, since inclusion transfers by e. Its greatest fixed point is the union of all $U\subseteq\mathcal D(U)$ in A. At negative put
$$
             E_-(y,y')=C_-(y,y')\land e(E)(zy,zy').
$$
Use self-related codes modulo this comparison. Symmetry and transitivity follow by taking the inverse and the relational square of E as postfixed relations, using elementarity for these operations. The negative assertion then follows directly. Constant empty and full trees with the respective rows at both signs and index zero are valid. Both maps preserve comparison. The negative tests are mixed, using $e(E)$ as one fixed parameter. At each type E is formed after the lower comparisons, so there is no mixed validity test involving its own truth definition. In particular the lift above of a valid available object with congruent current row is valid. At B every valid T-tag has a lift with arbitrary congruent mixed current reading.

## Operations and equality

Work directly with the two local Henkin interpretations. An operation on a finite list of parameters has a low positive raw map f in A and a negative raw map g given by a mixed graph. Both maps are total on raw inputs. They respect comparison and, on valid p and valid y respectively, satisfy
$$
                   J f(p)\sim g(Jp),\qquad
                   z g(y)\sim e(f)(zy).
$$
Such operations compose. Variables are projections. The following construction supplies every required operation of relational result type.

Prescribe its current row on the parameters and the remaining argument tuple at both signs by any A-set test and any mixed test respectively, invariant on related valid inputs. At negative use the mixed calculation to give $Y(y),V(y)$ for that row, leaving the tag open. Here any fixed local constants in the mixed test lie in L, and its fixed future parameters are available. On $Jp$ both data have available codes. Choose these codes in A simultaneously for all valid p. This uses only the low graph and the two enumerations, since the mixed test with fixed parameters is evaluated on sets of the presented universes.

At a valid p give the output tree its prescribed positive root extension and those two codes. Pair the tag indices of the entries of p to one $h_p\in H$. Let $p_n$ consist of their subtrees at the respective numerical projections of n, keeping individuals fixed. Use total decoding functions with fixed defaults for malformed numerical codes. Keep the actual raw subtrees even when they are invalid. Then
$$
                        e(n\mapsto p_n)(h_p)=Kp.
$$
For no indices use zero. Give the tree index $h_p$ and child n the tree $f(p_n)$. This defines f by ordinary unfolding: to label a finite address, successively replace the parameter tuple by the indicated child tuples, then use the root prescription. At an invalid tuple stop and put the default empty tree at that address. The result is a low set map. Hence the tag of $Jf(p)$ is exactly $e(f)(Kp)$ for valid p. Set
$$
                    g(y)=(Y(y),V(y),e(f)(zy)).
$$
Its graph is mixed. For related positive p and q the output pair passes both current tests. Its tag pair belongs to the e-image of the set of all output pairs on related positive inputs, by the displayed equation. That set is postfixed. This proves positive validity and congruence, whence the negative ones and both commutation equations.

There is **uniqueness up to comparison** from the two current rows. For two operations agreeing there, put
$$
 S=E\circ\{(f(p),f'(q)):p\sim q\}\circ E .
$$
This low relation passes both current tests by commutation. The two outer comparisons give $e(E)$ on the tags by the defining equation of E. The two central tags agree up to $e(E)$ with the transferred maps applied to related K-inputs. Since e preserves this composition, each tag pair belongs to $e(S)$. Thus S is postfixed, giving positive equality and then negative equality by the tag equation. This argument uses no external bound on how far one has to look.

For application prescribe the current section at the supplied argument. For abstraction prescribe the body's current reading on the parameters, the newly supplied argument and every remaining argument. For logical constants prescribe the ordinary local clauses, using whole comparison for identity and all self-related representatives for quantification. All these negative prescriptions are mixed by induction, since the graphs of earlier operations can be used with bound variables. If identity is defined by Leibniz's test, singleton current tests are available at both signs by the same construction. Substitution follows by composition and uniqueness, in particular for abstraction after substituting for the parameters. The section and abstraction prescriptions give $\beta$ and $\eta$ by uniqueness. This supplies the local H interpretations. H-equivalent formulas agree under every assignment at both signs, so their abstractions agree by uniqueness. Thus Logical Equivalence holds, giving C. Interpret the fixed signature by the individual and constant top relations.

## One-step reasoning

For any formula P, $\Box P$ means identity with truth. The comparison equations and commutation therefore give
$$
  (\Box P)_+(p)\ \leftrightarrow\ P_+(p)\land(\Box P)_-(Jp),
  \qquad
  (\Box P)_-(y)\ \leftrightarrow\ P_-(y)\land e((\Box P)_+)(zy).
$$
Here positive predicates denote their low truth sets. If tests $I_+,I_-$ on valid parameters imply the respective current P tests and satisfy
$$
        I_+(p)\Rightarrow I_-(Jp),\qquad
        I_-(y)\Rightarrow e(I_+)(zy),
$$
they imply the boxed tests. Indeed pair the positive proposition outputs on $I_+$ with truth and close under comparison on both sides. The two implications make this a postfixed relation exactly as in uniqueness. Negative follows from its displayed equation. Only the positive invariant has to be a set in A. In particular, if a closed sentence holds at both signs it holds necessarily at both. If it holds at either sign it is possible at both by the equations and elementarity on the empty tuple. This proves both closed B schemas.

For Barcan use $I(D)=\forall x\,\Box D(x)$ at each sign. A failure at $JD$ has an available counterexample by mixed witnessing. Lift it to contradict $I(D)$ by the positive box equation. For the next step every tag lifts, so the negative box equation gives the same implication. Since $I(D)$ implies current universal truth, the invariant argument gives $\Box\forall x\,D(x)$. Barcan holds at both signs and therefore necessarily.

## Weak rigidity

Write $W(F)$ for weak rigidity, and say D covers F if $\forall x(Fx\to\Box Dx)$, with tuple notation. Weak rigidity implies persistence in C. Applying the two box equations to persistence already gives weak persistence at the next reading in each direction. To see that W passes through J it remains to check weak inextensibility. Otherwise a negative tester covering $JF$ but missing inclusion has an available witness by the mixed witness observation. Lift that tester with full positive current row. It covers F by persistence and the box equations, contradicting weak inextensibility. Likewise W at negative implies $e(W_+)$ on the tag, since a contrary T-tester lifts with full negative current row. Thus W is invariant in the preceding sense and implies its own necessity.

Next, every available weakly rigid negative Y lifts to a weakly rigid positive F. Set its current extension to **all** tuples x with $Y(Jx)$, and its jump to Y. Weak persistence follows from the box equations. If D covers F then $JD$ covers Y. Otherwise a tuple witnessing failure can be taken available and lifted to an F-member, impossible. Hence $Y\le JD$ by weak inextensibility, giving $F\le D$ by the current inclusion and the box equation. At negative, any weakly rigid T-relation lifts in the same way by taking the full preimage under z, a mixed current test. This time every tuple at T lifts.

Finally take the invariant on testers D given by
$$
                       \forall F\,(W(F)\to\Box D(F)).
$$
It passes through J by the just-proved lifting of available weakly rigid relations, using mixed witnessing for any counterexample. It passes through z by the unrestricted tag lift. It implies current inclusion of the W-field in D. Hence it implies necessary inclusion. This proves weak inextensibility of that field. Persistence was proved above, giving Weakly Rigid Weak Rigidity at both signs and therefore its necessity. Since W implies its own necessity at both signs, weak rigidity and rigidity coincide necessarily. This also gives necessary Rigid Rigidity.

## Disagreement

At positive let $a_n$ be the scalar with index zero throughout, negative current bits false and positive bits true exactly at depth n. These are distinct: the zeroth differs at the root, and comparison of two successor codes implies comparison of the predecessor codes by the tag clause and elementarity. The list is low. At negative use the scalars with false current bit and tag $e(a)(j(b))$ for each B-number b. Recognition on arbitrary representatives is a mixed test using tag comparison. Thus the arithmetic domain and graphs on these copies of the local numbers are admitted at both signs. Every admitted numerical restriction belongs to its local universe by separation on the displayed codes. Induction follows there. The [local Peano comparison](recurrent-worlds-with-disagreeing-arithmetic.html#comparing-the-peano-presentation-with-frege-arithmetic) gives the Frege guards at t and the two opposite verdicts. Both guarded verdicts are possible at either sign, as required.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 26 December 2026.
