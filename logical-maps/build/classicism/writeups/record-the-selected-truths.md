# Recording the values of the selectors

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 1 January 2027.

**Theorem.** ND, Intensional Choice and necessary Boolean Completeness imply necessary Actuality. Adding Rigid Comprehension gives necessary Rigid Comprehension.

In the first assertion one uses ND only on predicates of propositions, Intensional Choice only to pick a proposition, and joins only at the property type of predicates of propositions and the type of a relation between such a predicate and a proposition. Plenitude with necessary Boolean Completeness can replace ND with necessary Boolean Completeness by the existing ND implication.

## Two observations in C

Fix a tuple type and write d for a predicate of such tuples. At the source let D be the join of the haecceities of all predicates d, so D holds of every present d. It is weakly inextensible by leastness, since necessarily accepting each d makes the test an upper bound of every singleton. It is persistent because the property of necessarily belonging to D is itself an upper bound. If Rigid Comprehension is assumed we may instead take a rigid copy of the universal field of these predicates.

At every visit, distinct members of D stay distinct. Indeed ND and 4 give, for each current pair d,e, the necessary disjunction of identity and necessary difference. Apply weak inextensibility at the source twice. First hold d fixed and cover every future e in D. Then use this universal test on d. Thus
\[
 \Box\forall d,e\in D\ (d=e\lor\Box(d\ne e)).
\]
No Barcan assumption or later instance of ND is used.

Work now at any visit. Let E be a current partial function on members of D with tuple outputs. Take the join G of the haecceities of the pairs in E. Then for each present d in D we have
\[
 E(d,x)\ \Rightarrow\ \Box\forall y\,(G(d,y)\leftrightarrow y=x),
 \qquad
 \neg\exists x\ E(d,x)\ \Rightarrow\ \Box\forall y\,\neg G(d,y).
\]
The singleton of the pair gives the lower bound. For the upper bound use the test on (e,y) that e=d implies y=x, or just that e differs from d when there is no output. Distinct input labels stay distinct, so the test bounds every summand. Distinct outputs may merge.

## The truth test

Use propositional outputs. At each visit compute G on the current field D by putting E(d,p) just when p is the unique present instance of d. Define
\[
 b=\forall d,p\ ((Dd\land G(d,p))\to dp).
\]
The preceding observation makes b true. This is a local description from D, since a join is unique by identity. In particular, the rule can be used **inside** a single Choice request. Formally quantify over G satisfying the least upper bound condition for the indicated pair singletons.

At the source ask for a true p not entailed by the locally computed b if there is one, and otherwise any true p. This request is necessarily inhabited. Intensional Choice gives a single predicate c necessarily selecting one answer. D contains c throughout. Wherever c selects p, the join gives the whole pair (c,p) necessarily. Hence b entails cp, and cp entails p by the specification of c. This excludes the first alternative at every visit. Thus b entails every local truth, proving necessary Actuality.

## Arbitrary relations

Use the rigid D at each tuple type. At every visit each tuple is the unique present instance of some member of D. Otherwise by [the partial singleton argument](intensional-choice-with-rigid-comprehension-lifts-necessary-atomicity.html) use Intensional Choice at the source to pick a missed tuple wherever possible and an arbitrary tuple elsewhere. The resulting predicate is itself in D throughout, a contradiction. This uses the usual polyadic form of Intensional Choice.

At any visit, for a given extension X record only pairs (d,x) where d belongs to D, x is its unique current instance and Xx. With G as above put
\[
 F(y)=\exists d\,(Dd\land G(d,y)).
\]
The coverage and section calculations give exactly X now. Each current D-member has a necessarily empty section or a section necessarily equal to a singleton of some present tuple. This disjunction persists by 4 and the same witness. Weak inextensibility of D therefore gives it of every D-member at every further visit.

Thus F persists by persistence of D and the singleton sections. At any further visit suppose T necessarily accepts every current F-member. For every current d in D we have necessarily that its entire G-section satisfies T, by the two alternatives. Weak inextensibility of D at this visit gives the universal test throughout, hence F entails T. This proves rigidity. The last step explains why the second conclusion uses a rigid stock D, whereas the first needed weak inextensibility only at the source.
