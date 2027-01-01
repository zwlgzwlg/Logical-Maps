# At a point with finitely many propositions

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

Write A for the Axiom of Infinity at t and Pσ for Potential Infinity at the indicated type. Two consequences of local Analytic Necessitism are

1. **With local Finite Rigidity, necessarily (Pσ → A)** at every fixed σ.
2. **With P_t and necessary Pσ, P_t holds necessarily** at every fixed σ.

In the first assertion even the weaker Pσ at the original point therefore suffices for A there. In the second the new instance is σ=e.

## A common step

At any point with Pσ and ¬A the true propositions form an internally finite set. Meeting them by finite induction gives a true atom. Hence Actuality and therefore [Transversal](actuality-implies-transversal.html) hold. There is a real number structure at type τσ = ((σt)t)t. Use the haecceities of the current Frege numbers as number labels with induced successor and zero. The numbers satisfy the Peano laws by Pσ. Each property of these labels is coded by a single representative chosen by the transversal from the coextension class of its pullback restricted to the Frege numbers. Taking all such representatives as reals and evaluation on Frege numbers as membership gives the full extensional coding. See [Guard](analytic-cbc-finite-rigidity-imply-finitude.html). This uses just the current Peano laws.

Consequently the **possibility** of Pσ ∧ ¬A and local Analytic Necessitism produce a rigid structure at τσ here that is necessarily a real structure. Its number field is infinite here by the successor injection missing zero. This contradicts local Finite Rigidity, proving 1.

## Transporting the coding across types

For 2 suppose ¬P_t somewhere. At that point ¬A and Pσ hold, so we obtain the above real structure at τσ here. Call its number field D, real field R and membership J. We only need its current properties in the next step.

Match D to the current Frege numbers N at t, using current P_t. The least matching containing the pair of zeros and closed under simultaneous successors exists by intersection. It is total on both fields by induction, and single-valued in both directions by induction using injectivity of successors, their omission of zero, and the decomposition of a matched pair as zero pair or successor pair. Write M(n,d) for this bijection. All parameters may be used in the induction predicates.

Give r in R the actual label at τt
```
L(r) = λn. Nn ∧ ∃d (Dd ∧ M(n,d) ∧ J(d,r)).
```
Use these labels as reals with evaluation at n as membership for the number label h(n)=λm.m=n. Use the h(n) as numbers with the induced zero and successor. If two real labels agree on the number labels, the original codes agree on D, hence are literally equal and give the identical label. For fullness pull back any property of number labels along h and M to D. The original real coding supplies r, and L(r) has the desired trace. Number induction follows by pulling back along h as usual. Thus we have a real structure at τt. This does not assign a literal label to a subset by picking one of its many presentations. Extensionality has already provided unique **objects** r.

Apply Analytic Necessitism a second time, now at τt. From the rigid necessary structure at this pure propositional type, [the numerical bound in the structure](analytic-necessitism-and-potential-infinity-t-imply-possible-infinity-t.html#a-bound-in-the-numbers-of-the-structure) gives necessary P_t. In brief, any unattainable count of propositions would give a numerical bound k throughout a continuation. The bound m for an argument type passes to (2^m)^k for its predicates, so three steps bound τt by a number of this system itself, impossible. This contradiction proves 2.

## A finite range of tests

Arithmetic Necessitism, necessary P_e and P_t give Possible Infinity at t. Indeed let D be the numbers at e. D is rigid and necessarily Peano. Necessarily there is a canonical function from D onto the numbers at t. Use the least relation generated from the pair of zeros by simultaneous successor. It is total and single-valued on D by induction on D using the zero or successor decomposition of a generated pair, and onto by leastness of the numbers at t. No injectivity at t is needed. Every matched pair remains matched by induction in the originating D with the boxed matching test. Both zeros match necessarily, successors of necessarily matched numbers necessarily match, and numbers necessarily remain numbers.

For n in D let p(n) assert that the corresponding number at t counts some property of propositions. P_t and persistence of matching make every p(n) possible. Also p(Sn) entails p(n) by the successor deletion rule at every visit. Hence the p(n) are linearly ordered by entailment, by ordinary Peano induction on the upper index with the lower index universally quantified.

If there are only finitely many propositions here, the range of these p(n) is finite as a subproperty. Its least member q is nonzero. Weak inextensibility of D applied to the test q → p(n) gives necessary simultaneous success under q, including on fresh n. At a q visit every number at t would therefore be attained. This implies actual Infinity at t there, since the successor of a finite count of the whole domain cannot be attained. If instead the propositions are infinite here the conclusion is immediate.

## Local finite rigidity

Local Finite Rigidity and any Pσ force actual Infinity at t under any of the following single additional hypotheses.

* BF at t
* Atoms are self-atoms at t
* 5-necessities are ND-necessary

Indeed assume t finite. As in [the necessary Barcan argument](necessary-barcan-t-and-finite-rigidity-imply-finitude.html), obtain Actuality by meeting the finitely many truths. Under local BF at t that proof from this point on uses only local BF. Under the second hypothesis use finite minimization below each nonzero scalar to get Atomicity at t, hence Self-Atomicity. Under either we now have the third hypothesis by the bridges Actuality to 5 implying two-hat and Self-Atomicity to two-hat implying ND. In all three cases Actuality gives Inextensible Comprehension by the third hypothesis, hence Finitude by Finite Rigidity. This contradicts Pσ since the number field then has an injective successor missing zero. Boxing gives the corresponding necessary conclusions from boxed premises.
