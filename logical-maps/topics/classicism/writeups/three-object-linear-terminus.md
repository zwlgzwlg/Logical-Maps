# A linear countermodel to necessity of arithmetic

Arithmetic necessitism can hold at the root of a finite linear frame even when necessity of arithmetic fails at the first point. The distinction exploited is between the **local** infinity test in necessity of arithmetic and the **necessary** infinity hypothesis in arithmetic necessitism. We arrange two successive objects satisfying the former but disagreeing arithmetically, followed by an object defeating the latter at every type.

## Action domains on a finite chain

Use the thin category on $a<b<c$, including the identities and the unique composite from $a$ to $c$. Evaluation is at $1_a$.

Write $D_\tau(i)$ for a type domain. For a relational type $\tau=\bar\rho t$, put $P_{\bar\rho}(i)=\prod_k D_{\rho_k}(i)$, with the empty product a singleton. At an object $i$ with immediate successor $j$, represent an entity of type $\tau$ by a pair

$$ (E,B)\in\mathcal P(P_{\bar\rho}(i))\times D_\tau(j). $$

Its current extension is $E$, and its transport to $j$ is $B$. Further transports are obtained by composition. Thus equality of pairs is equality of entire intensions, not merely current coextension. At the terminal object only the extension is needed.

Call an object *current-full* if every such pair is admitted at every relational type. This does not require its successor to be current-full. In particular, arbitrary current extensions can be combined with the universal continuation, or with the empty continuation.

We use the following elementary arithmetic observation. At a current-full object with infinitely many individuals, the canonical arithmetic at $e$ satisfies $I_e$ and has standard first-order arithmetic. Indeed, the zero and successor clauses for finite cardinalities give, by external induction, that the current extension of the $n$th numeral consists of the properties with exactly $n$ current members: the zero clause tests emptiness and the successor clause removes one member. All finite sizes occur, so the numeral entities are pairwise distinct. For the induction defining the numbers, every inductive test contains all these entities. Conversely, the set of precisely these numeral **entities** is an admitted current extension of a test, with universal continuation. It contains zero and is closed under successor. Hence the current numbers are exactly the standard numerals. In particular zero is not a successor and successor is injective on numbers.

The same observation applies to the arithmetic recursions: the ordinary graphs on the numeral entities are available as current extensions. The recursion for addition starts with $(x,0,x)$ and passes from $(x,y,z)$ to $(x,Sy,Sz)$; multiplication starts with $(x,0,0)$ and passes to $(x,Sy,z+x)$. External induction gives all the required tuples, and the ordinary graphs themselves bound the respective least closures. Equivalently the recursion equations determine the values on every numeral. Thus the translations of ordinary first-order arithmetic sentences have their standard truth values. This argument uses fullness of current extensions, not an identification of properties having the same current extension.

## A two-object tail with nonstandard arithmetic

At $c$ take one individual and the full relational domains, recursively at every type. Every domain there is finite.

We first construct the tail $b<c$. Write $\pi$ for transport from $b$ to $c$, also writing $\pi$ for its componentwise action on tuples. Require the following:

1. The individual domain at $b$ is infinite, and every type transport is onto.
2. The relational domains at $b$ consist of pairs as above and are closed under the language operations with arbitrary admitted parameters.
3. All four propositional truth patterns on $b<c$ are admitted at $b$.
4. For each relational type and each $B\in D_\tau(c)$, the pair $(\pi^{-1}[B],B)$ is admitted at $b$.
5. The infinity sentence $I^*_e$ holds at $b$.
6. At every type all real-number structures at $b$ have the ambient CH verdict.

For (6) choose one of two effective schemes, asserting CH throughout or
its failure throughout, conditional on being a real-number structure.
Only the choice between the two schemes depends on ambient CH.

These requirements admit a recursively axiomatized many-sorted first-order presentation $T$. Here are details of the presentation, important because we will not require arbitrary subsets of the eventual domain at $b$ to be admitted.

Use sorts for the domains at each object, transport functions, and current application predicates for each relational type. At $c$ prescribe the finite full domains by their finite application tables, recursively in the types. At $b$ impose extensionality in the form: equal current extensions **and** equal transports imply equality. This gives exactly the required faithful representation by pairs. Surjectivity, the inverse-image lifts, the propositional patterns and the lower bounds on the size of the individual domain are first-order schemes.

For comprehension use the usual translation on the fixed two-object category. Quantifiers at an object range over its corresponding sorts, and necessity at $b$ is conjunction of the translation at $b$ and the translation at $c$ with transported parameters. At $c$ necessity is the identity. For each abstraction require an entity whose current application is given by its body and whose transported application is given by that body at $c$ with transported parameters. This is a first-order scheme, eliminating nested abstractions successively by their defining graphs. Uniqueness follows from the extensionality just specified. Include the translations of (5) and (6) at $b$.

Consequently every model of $T$ supplies genuine action domains closed under abstraction, including abstraction with higher-type quantifiers and parameters. Application respects transport by the pair representation. The identity and composition laws are immediate. These are the intension and closure conditions of the action semantics for C; in particular necessary coextension gives identity because it gives agreement at every outgoing arrow.

There is a model of $T$ with standard arithmetic at $b$: take countably infinitely many individuals there, transport them to the sole terminal individual, and use every pair at every relational type. Closure follows by taking the current extension computed by the body and its denotation at $c$. The arithmetic observation above applies. The same fullness of current
extensions makes every current real-number structure a full second-order
one. Its numbers are standard by induction and its reals have the ordinary
continuum size. All the subsets and comparison maps used in CH are available
as current extensions. Thus (6) holds simultaneously at every type.

For a first-order arithmetic sentence $A$, let $A^b$ be its canonical arithmetic translation at $e$ evaluated at $b$ in the first-order presentation. This translation is effective. The set

$$ \{A:T\vdash A^b\} $$

is recursively enumerable and, by the preceding full model, consists of true arithmetic sentences. It cannot contain every true arithmetic sentence: otherwise truth of arithmetic would be decidable by enumerating until either a sentence or its negation appeared, contrary to undecidability of arithmetic. Choose a true $A$ with $T\nvdash A^b$. By first-order completeness take a model of $T+\neg A^b$. Fix this particular tail henceforth. This construction requires no assumption about the consistency of an arithmetic theory beyond the exhibited model of $T$.

## Adding the first object

Set $D_e(a)=D_e(b)$ with identity transport to $b$. Recursively admit every pair at $a$. For the composite to $c$ use projection to the continuation followed by the already specified transport.

For any abstraction with parameters at $a$, its current extension is the set of tuples satisfying its body there, and its continuation is the denotation of the same abstraction at $b$ with transported parameters. The latter is admitted by tail closure, and the former is unrestricted. Transport to $c$ agrees with evaluation there by tail closure again. This verifies closure at all arrows, including the composite. It adds no entities or quantifier values to the tail. If constants are wanted, assign every individual constant one fixed individual at $a$ and every relational constant bottom, using the transported interpretations thereafter.

The arithmetic observation gives $I_e\land A$ at $a$, whereas our tail gives $I_e\land\neg A$ at $b$. Thus both disjuncts of the corresponding instance of necessity-of-arithmetic fail at $a$.

At $c$ the numbers at any type form a nonempty finite domain closed under successor. An injective self-map of this domain would be onto, contradicting the requirement that zero not be a successor. Hence $I^*_\sigma$ fails there for every $\sigma$. Every object sees $c$, so every instance of arithmetic-necessitism holds, with false antecedent.

At $a$ the same full-current argument as in the standard witness gives
the ambient CH verdict in every real-number structure. At $b$ this is
now a requirement of the theory, which makes no assumption of fullness
there. At $c$ there are no real-number structures. This proves
[[non-contingency-of-ch]].

## Transport and rigidity

All transports are onto at every type: at the first step this follows from unrestricted continuations and identity individual transport, at the second from $T$, and for the composite by composition. Given a possible witness to $Fx$, lift it along the witnessing arrow to a source entity. This proves $\Diamond\exists x\,Fx\to\exists x\,\Diamond Fx$ at every object and type. In particular necessary-barcan-r and its relational and propositional restrictions all hold.

We verify the stronger lifting fact needed for necessary-rigid-rigidity-r. Recall that weak rigidity combines persistence of current membership with weak inextensibility: any admitted tester necessarily holding of every current member must necessarily include the relation. Rigidity requires weak rigidity throughout the future.

For either adjacent arrow $i\to j$ and any rigid $B$ at $j$, take its lift

$$ L=(\pi^{-1}[B_{1_j}],B), $$

where now $\pi$ denotes that arrow's tuple transport. This lift exists by current fullness or requirement 4. Its current members persist by rigidity of $B$. Suppose an admitted tester necessarily holds of every current member of $L$. Every current member of $B$ has a preimage in $L$, by tuple surjectivity. Consequently the transported tester necessarily holds of every current member of $B$. Weak inextensibility of $B$ gives inclusion throughout the tail; inclusion at $i$ already follows from the hypothesis. Hence $L$ is weakly rigid at $i$, and rigid since its continuation is rigid. The argument includes nullary relations. Iterating gives rigid lifts along the composite as well.

Now the property of being rigid is persistent by definition. For weak inextensibility, any tester necessarily holding of all currently rigid entities includes every rigid entity at every successor, by the rigid lifts just proved. This works at each object, proving the required necessary rigidity of rigidity at every relational type.

## Propositions and modality

At every object the propositions are the full power set of its finite future, with entailment given by inclusion. This follows at $c$ by fullness, at $b$ by requirement 3, and at $a$ by unrestricted pairing. Every admitted property of propositions therefore has a meet and a join, obtained from the intersection and union of its current members. The empty-family cases give top and bottom respectively. This establishes necessary-boolean-completeness-t and, without needing any restriction on the witnessing injection, countable-boolean-completeness-t at every indexing type.

The last successor (possibly the object itself) at which a given truth
holds witnesses Grzegorczyk's principle. Once lost thereafter, that
truth never returns. At each object choose the proposition true just at its identity. It is an admitted true proposition $q$, and $\Diamond q$ holds only at that object. Being true only here, it entails every current truth and witnesses
Vanishing Actuality. Thus for every current truth $p$ we have $q\land\Box(\Diamond q\to p)$. This proves necessary-truths-are-nd-necessary. Applying the same fact at every successor to the transported proposition proves everything-entails-its-nd-necessity.

Finally the future of each object is linearly ordered. If both disjuncts of .3 failed, one future point would satisfy $\Box p\land\neg q$ and another $\Box q\land\neg p$. Whichever were earlier would contradict the other's negative conjunct. Thus necessary-modal-dot-three holds as well.

The same chain and the same interpretation give every verdict. Only the middle object uses restricted relational domains.
