# Growth from a recurrent failure

Write A for Strong Actuality, H for the principle that two-hat necessity implies ND necessity, and Q for A ∧ H. Write D for ¬Q. We prove in C

$$
\text{Finitude}\land\Box(D\to\mathrm{ND}\,D)\quad\Longrightarrow\quad\Box Q.
$$

Consequently either No Pure Contingency or Everything Entails Its ND Necessity suffices as second premise. Indeed D is one fixed closed pure sentence. No Pure Contingency implies □D or □¬D according to the current verdict. Everything Entails Its ND Necessity supplies the displayed second premise directly.

## Counting at any return

Work at a point with a true atom w. If x,y are distinct propositions, w entails x≠y, and necessarily ◇w implies x≠y by necessity of identity. Put

$$
\operatorname{Good}(x)=(w\le x\lor w\le\neg x)\land(x\to w\le\Diamond x).
$$

Every current x necessarily satisfies Good(x). The first disjunction follows by atomicity and 4. For the second, either x is impossible, or ◇x is true now so w≤◇x, a necessary inclusion.

For every Frege number n at t, suppose n counts A, a property of propositions, and each current member x of A necessarily satisfies a test R. Then there is B coextensive with A such that

$$
\Box(\Diamond w\to[n(B)\land\forall x\,(Bx\to R(x))]).
$$

Prove this for all A and tests R by induction on n. For zero take the empty property. For successor remove a witness a and apply induction with test

$$
R'(x)=R(x)\land(\Diamond w\to x\ne a).
$$

It applies because distinctness is preserved wherever w is possible. Add the literal singleton of a to the resulting B. At a ◇w visit it was absent from B by the strengthened test, so addition gives exactly the successor count, and necessarily R(a). This is internal induction. No external enumeration of a nonstandard finite collection is used.

## The extra scalar

At a point satisfying D, for every true atom w there is a visit at which ◇w and ∃x ¬Good(x).

* If Strong Actuality fails, w itself cannot be a strong atom. A visit with a proposition splitting w has the required properties.
* If H fails, take p with two-hat necessity and without ND necessity. The former has a true witness r with □($\Diamond_{\mathrm{ND}}$ r → p), and w≤r. Applying the failure of ND necessity to the true candidate guard w gives ◇(◇w ∧ ¬p). There r is not ND-possible. Hence there is a truth a with □(◇a → ¬r). So w≤¬◇a, and w is still possible. The truth a violates the second conjunct of Good.

Whenever ND D also holds, w entails the true guard witnessing it, so every ◇w visit satisfies D.

## Finish

Finitude supplies, throughout, both its own instances and a true atom, by the finite collection of truths argument. Suppose ◇D. Induct at the source on Frege numbers n at t for

$$
\Diamond(D\land\exists A\,n(A)).
$$

Zero uses the empty property. At a witnessing point for n, n is still a Frege number by persistence. Choose a true atom w and use the counting lemma with R = Good. At the visit furnished by the extra scalar argument D still holds, n counts B and all members of B are good. Add one bad proposition to obtain the successor count. Composition of possibilities proves the induction step. This gives Potential Infinity at t, contradicting Finitude at the type (tt)t of the Frege numbers, since Potential Infinity makes successor injective and zero a nonsuccessor.

Thus □Q. The existing Finitude ⇒ necessary 5 implies two hats also gives the boxed comparison from 5 to ND. No step requires BF.

## References

The necessitation proof for [[finitude-r|Finitude]], the comparison definitions in [[varieties|Varieties of necessity]], the Frege addition, persistence and potential-infinity lemmas in [[arithmetic|arithmetic background]], and the true atom induction in [the finite-family argument](finitude-r-and-self-atomicity-t-imply-necessary-irrecoverability.html).

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.
