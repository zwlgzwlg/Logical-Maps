# Recurrent arithmetic with opposite continua

The excursion needs only a consistent recursive strengthening of the negative theory together with true universal arithmetic. In particular its recurrence, local choices and modal conclusions are independent of how the negative theory treats the continuum. The earlier version uses the unstrengthened theory. Here we explain the extra consistency check for the version with opposite continua.

The [arithmetic excursion](recurrent-worlds-with-disagreeing-arithmetic.html#the-arithmetic-excursion) admits two implementations. The program method is useful when restricting the tests available locally. For the opposite-continua settings in the map we use [homogeneous returns](homogeneous-arithmetic-returns.html), which allow all local extensions and give necessary Well-Ordering. Both use the same change to the negative theory.

## Choosing the two signs

Keep the positive H with its actual arithmetic and CH verdict, writing χ for the opposite structural CH verdict. Here CH is the set assertion about the full powerset of the naturals, in the same coding as the map's CH assertion. Write S for the recursive theory in the source and replace the consistency sentence by

$$
\theta=\operatorname{Con}(S+\chi+\text{all true universal arithmetic sentences with recursive tests}).
$$

The theory in parentheses is consistent. For example the usual forcing of the prescribed CH verdict preserves the naturals and their arithmetic truths, and a sufficiently large regular H in that extension satisfies S, χ and those arithmetic sentences. This uses the same opposite-CH possibility as [priority profiles with disagreeing mathematics](priority-profiles-disagreeing-mathematics.html). Equivalently apply the forcing argument to a hypothetical finite proof of contradiction.

The same finite-premise incompleteness argument applies to the recursive base S + χ. It gives a negative universe satisfying S + χ, all the true universal arithmetic sentences and ¬θ. The positive H still satisfies θ. Crucially the negative universe needs only the consistency of each finite fragment of the theory of H to build a saturated model of that fragment. These assertions are still among the true universal arithmetic sentences, even for fragments containing ¬χ. In the program implementation the elementary enlargement, fold and mixed-language elimination therefore apply unchanged. Alternatively, take the homogeneous return for these same finite fragments with the extra rank axioms. Both implementations keep the original positive CH sign and θ.

## Current real structures

The [local Frege comparison](recurrent-worlds-with-disagreeing-arithmetic.html#comparing-the-peano-presentation-with-frege-arithmetic) at counting type $e$ gives the two guarded answers to θ, both reachable from either site. The Axiom of Infinity at e holds at both points. The current individuals support an injective nonsurjective successor, which contradicts internal finiteness by the finite pigeonhole lemma.

At each site present all reals at sort et by actual subsets of the local individual numbers with empty future part. Use singletons as number labels. At positive the empty future part here means an empty immediate negative row, with the positive extension repeated by the elementary return. At negative take an empty positive tail. These are private representations at the respective sites, with no demand of agreement between the two sites.

With full local extensions, all sets of tuples of these codes are immediate. This also works on the negative stack by using empty rows away from the current coordinate. All admitted predicates restrict to internal sets there, so the induced structures have precisely the intended relations.

For comparison, here is the argument with programs. At positive all the indicated sets, the field of codes and all relations on finite products of it are available by the quotient and unrestricted X argument of the source. At negative a unary predicate of individuals can be prescribed any local set of numbers as its extension, with a constant test table and empty positive tail. Its current extension and empty-tail condition are mixed-language tests. More explicitly, on a variable representative (Y,V,z) one tests membership of b by feeding Y the real read from V on the transported numerical argument j(b), and the emptiness of z is a test in the second language. In the first language one can quantify over a real r and require it to give exactly these membership answers for all b. Any fixed local set of tuples of such reals can therefore be used as a parameter in the first language to define the corresponding relation on these codes. The mixed-language elimination and negative abstraction construction in the source give admissible profiles, with a freely chosen empty tail. The tests respect whole equality. Conversely, any admitted relation on these codes gives a set in the local universe by Separation on their canonical representatives. At negative the second presentation, trace tables and tests are sets in the negative universe. This verifies exactly the intended range of quantification over sets of numbers and over sets of reals, including the binary relations needed for CH. It also verifies induction on the numbered labels.

The two local real structures disagree on θ already as a first-order analytical sentence, and on CH. They are reachable from either evaluation point. Hence Necessity of Analysis, Necessity of Second-Order Analysis and Non-contingency of CH all fail.

## The propositional calculation

For the remainder use a **single** local reading at negative. The calculation is independent of the continuum verdict and works with either implementation. For the homogeneous return the box equations give, in the notation below,
$$
 \Box(a,b)=(a\land b,a\land b),\qquad
 \Box(d,a,b)=(d\land a\land b,a\land b,a\land b).
$$
The two tag coordinates here are the transferred positive bits. Their action is fixed by elementarity even without an isomorphism folding the return onto the origin.

Propositions at positive are precisely pairs (a,b) of bits, positive then negative. At negative they are triples (d,a,b) with the extra current bit d. All choices of these bits are available by constant tests on the empty argument tuple. The quotient identifications of the source are exactly coordinate equality. A positive step to negative takes (a,b) to (b,a,b). A negative step to positive discards d. Thus the finite Boolean orders are full coordinate orders, giving necessary Atomicity and Boolean Completeness at t. Each future is a point of the alternating sequence including the starting point. Any two selected times are comparable, yielding necessary .3.

At positive the true atom P=(1,0) transports to (0,1,0) and then repeats. It is strong. At negative the true atom D=(1,0,0) vanishes on departure and is strong. There are no other possible self-atoms except (0,1,0) at negative. Indeed a positive self-atom with b=1 would have at its negative occupancy both first and third bits set, and a negative self-atom with d=0 can only have a positive tail that is itself a self-atom. Hence necessarily self-atoms at t are strong. The existence of true atoms also gives weakly inextensible comprehension everywhere by taking a predicate equal to the old extension masked by the true atom. A qualifying test holds currently of all members, so the atom entails that universal assertion.

Every positive truth is two-hat necessary with P as guard. At any negative visit P has image (0,1,0), which is not ND-possible since D is true there and is impossible wherever the image holds. At positive visits the proposed truth holds. However P is not ND-necessary, because at the negative visit P fails while every original truth is recoverable. At negative every truth is ND-necessary using D. This proves necessary Truths are 5-necessary by the comparison of the operators, and refutes the necessary two-hat-to-ND implication from either point. Irrecoverability fails at negative. For (1,0,1) every occurrence is negative, and after the next positive site it is regained with D no longer possible. At each occurrence the same fresh D witnesses the failure. Thus necessary Irrecoverability fails also at positive.

## Evaluation points

Take fixed relational symbols top and individual symbols zero as in the source. B holds for closed signature sentences at either site by recurrence. The positive computation also gives local modal 5, since any possible positive proposition recurs indefinitely. For the program implementation the positive [local choice and diagonal arguments](recurrent-worlds-with-disagreeing-arithmetic.html#local-choice-at-the-positive-world) and Gallin Extensional Comprehension apply unchanged. They use the full positive quotient and the programs available at negative, independently of χ. With full local extensions use [the countable tag argument](homogeneous-arithmetic-returns.html#plenitude) for Plenitude and test Gallin extensions on projections. At negative any current extension has an inextensible spelling by retaining its current reading and replacing its positive tail by bottom. Only the first row is occupied, so T proves the local test, and all proper successors have empty extensions. This gives Inextensible Comprehension there.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 and 26 December 2026.
