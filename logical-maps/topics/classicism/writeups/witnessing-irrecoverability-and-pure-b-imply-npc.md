# Witnessed Possibility and returns

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

## A local proof

**Theorem.** Over C, if Irrecoverability and B for pure sentences hold, either B holds or there is No Pure Contingency. In particular, adding Witnessed Possibility gives No Pure Contingency.

This uses the observation in the map's [necessary Irrecoverability argument](necessary-irrecoverability-and-pure-b-imply-necessity-of-arithmetic.html) with the second application made at the original point.

**Proof.** Write B for the pure sentence saying that every truth is necessarily possible. Suppose a true closed pure sentence P could be false. Both P and its negation are necessarily possible by Pure B, applied to P and to the possibility of its negation, and 4.

Apply Irrecoverability to P. At its witness P holds and B holds too. For if any truth there could become permanently impossible, from then on one could reach a point with P false and then another with P true, still without any chance to regain the lost truth. This contradicts the witness condition.

Thus B is possible. If B is false here, repeat the same argument here with the true pure sentence ¬B. This gives a witness satisfying both ¬B and B, a contradiction.

Finally, Witnessed Possibility makes B false here. For a relational constant c the two pure tests of being necessarily top and necessarily distinct from top have witnesses top and bottom. So c can be settled either way. Whichever way it presently is, the corresponding truth fails to be necessarily possible. □

## Returning sites with an individual missing on entry

**Theorem.** For signatures with an individual constant and a relational constant, Witnessed Possibility can hold with Pure B, necessary Barcan at all relational types and the necessary Axiom of Infinity at t, while Possibly Witnessed Possibility and Converse Witnessed Possibility both fail. In one setting Strong Atomicity holds necessarily. In another it holds necessarily that every self-atom is an atom.

An individual constant is essential to this route. In the absence of individual constants, relational Barcan suffices for the usual passage from Witnessed Possibility to Possibly Witnessed Possibility. Compare the map's [finite-branch collision](finite-branch-individual-collision.html).

Use the free path category on two objects R and S with an edge each way a loop at S and sufficiently many loops at R, one per request of Witnessed Possibility for the fixed signature. Use one individual at R and three individuals a,b,c at S. Map the R individual to a. The S loop fixes a and b and sends c to b. All other generating maps are forced. In the first setting use just these arrows. In the second give each path an extra label in the product of countably many copies of the additive monoid of natural numbers, composing by addition. The label has no effect on individuals.

Use full extensions on target tuples indexed by arrows. In the second setting the entire extension may depend on the path and on only a fixed finite set of coordinates of the extra label, fixed per relation. Transport by precomposition. These are C action models. In the second setting, two arrows with the same path agreeing on all coordinates used by a finite list of parameters transport that list identically, since the agreement survives every continuation. Thus abstractions, including those involving arbitrary target quantifiers, have the required finite dependence. A table differing at an arrow is detected at that arrow by a tuple there. Current extensions are unrestricted in both settings.

Pure B follows from return paths. Infinitely many propositions are distinguished by the different paths from either object, and unrestricted current extensions give the Axiom of Infinity at t. All relational transports are onto. To lift a table along a path, copy the rows on all continuations of the path and use empty values elsewhere. With extra coordinates, subtract the given label on the finitely many used coordinates, using empty values when subtraction is undefined. Free paths and cancellation give the required table. This proves necessary relational Barcan.

At R choose witnesses to every currently satisfiable request. Interpret each relational constant along paths beginning with a request loop by copying the corresponding witness on the remainder of that path. In the second setting use a **finite list** of requests at a time, along loops with zero extra label, so the union of the required coordinate sets is finite. All other rows are arbitrary subject to the same dependence. Individual constants already have the only possible R value. The loop for each satisfiable request thus realizes that request at the specified constants. For the whole signature in the second setting take a Henkin ultraproduct over finite lists with an ultrafilter containing every cone. All pure signs below hold in every factor.

Use the pure test Q(x) saying that for some y and z, y differs from x and it is possible that y=x while z still differs from x. At S the loop witnesses Q(b) with y=c and z=a. But Q(a) fails there. A path that merges another individual with a must go through R and hence merges all three. At R the test always fails. The individual constant can only reach a at S, so never passes the test. Conversely, the pure sentence that there are at least two individuals is possible but false at R. This refutes both required schemata.

In the unlabelled setting an occupied row with a single tuple and empty elsewhere is an atom. Any transport of such a table again has at most one occupied row with just that tuple, by path cancellation. Thus necessary Strong Atomicity and necessary Self-Atomicity hold. In the extra-coordinate setting any nonempty relation splits by testing an unused coordinate of its label, so there are no atoms at any site and consequently no self-atoms. This proves the boxed bridge.
