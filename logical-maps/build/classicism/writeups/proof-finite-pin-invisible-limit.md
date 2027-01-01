# A finite individual domain before an infinite one, with necessary joins

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

At the root BF holds at every type, Boolean Completeness at every relational type holds necessarily, and Potential Infinity of individuals holds necessarily. There are infinitely many individuals now but there can be just one.

In the [earlier limit example](proof-barcan-limit.html) an ultrapower at the end could lose joins indexed from the middle. Here the last site is full. Finite dependence on individual inputs replaces the ultralimit. The join argument adapts the [finite support calculation for surjective substitutions](surjective-substitutions-with-label-forgetting-exits.html#joins-and-inextensible-representatives).

## Arrows and tables

Use three sites R, K, L with individual domains D = ω, a singleton, and ω respectively. There is a unique arrow R to K and a unique arrow K to L sending the individual to 0. Their composite is denoted by z. The other arrows from R to L are **all** surjections f from D onto ω taking 0 to 0. Write F for this set of surjections together with the constant zero map z. There are just identity arrows besides those specified.

Use full extensional domains at L and full tables at K. Thus a K relation has arbitrary current extension and, independently, an arbitrary L value. Individuals interpreting constants are zero or the singleton, and relational constants are top.

Let G consist of all permutations of D fixing 0. It acts externally at R, leaving K and L fixed. Recursively in the argument types, an R relation has three entries.

* Its current extension A on R argument tuples is finitely supported. Some finite S containing 0 has the property that all permutations fixing S pointwise preserve A under the action on tuples.
* Its extension B on K argument tuples is arbitrary.
* Its extension C(f) on L argument tuples for each f in F depends only on the restriction of f to S, enlarging S if necessary. The same requirement includes z.

The projection to K is the pair (B,C(z)). The projection to L along f is C(f). The action of π in G takes the three entries to π[A], B, and the function f ↦ C(f ∘ π). The action respects the restrictions, sending a pin S to π[S]. Thus each R object is fixed by the pointwise stabilizer of its pin, including at the individual type. The projections commute with composition. In particular z uses exactly the L value entered through K.

## C

These data give the usual action interpretation. At each observation take the extension of a term on the transported free parameters with all arguments of the local domains under binders. For the R extension, permutations of D with the induced actions are symmetries of the entire interpretation, reindexing arrows f by f ∘ π⁻¹ and fixing z. Evaluation commutes with them by induction, since quantification relabels whole domains bijectively. Thus the current extension of an abstract has support contained in the union of the finite free-parameter pins. For its L entries, agreement on that union gives identical **whole** parameter values at L, uniformly in every new bound argument. The K computation is unrestricted and uses as its L entry exactly the z computation, because the input projections compose. The same calculations hold for sections at an application. This proves admission and commutation with observation, hence substitution and the two conversions. Current singleton tests are available using the support of their tuple. Equality is whole equality, and H-equivalent matrices give identical extensions at every observation, including all local bound arguments, so C holds.

## BF

Every type projects onto K. For relations take B as desired and the L function constant at the desired second entry. Every type projects onto L along any one surjection, by that same constant-table rule and individual surjectivity.

Suppose a tester necessarily accepts every original argument. It accepts all arguments now, at K and at every surjective L observation. It also accepts all arguments at z, since some surjection vanishes on its finite pin and thus gives **the same entire row** as z. This proves BF at R. At K the haecceity of its sole individual necessarily accepts every present individual, but does not cover L. Thus BF itself is not necessary.

## All joins

At K and L take arbitrary unions on each row. At R take the current extension U of any family of relations of a fixed relational type, supported by S. Use unions of the respective A and B entries for the first two entries of the proposed join. The first union is supported by S since U is invariant under its pointwise stabilizer. For the L entry put
```
C(f) = ⋃ { C_y(g) | y in U, g in F, g agrees with f on S }.
```
This is admitted and gives an upper bound. Entailment is row inclusion at every observation.

If Z is any upper bound with pin T, take any contributor C_y(g) in that union and a pin H of y. Move H outside S away from T by a permutation π fixing S pointwise. Then πy belongs to U. Choose a surjection a agreeing with f on T and with g ∘ π⁻¹ on π[H]. The prescriptions are finite and coincide on the overlap, which is contained in S. They fix 0 and extend to a surjection by the infinitely many remaining inputs. Thus
```
C_y(g) = C_{πy}(a) ⊆ C_Z(a) = C_Z(f).
```
This also holds for f = z. At the first two entries leastness is immediate. This proves joins for every admitted family and complements give meets. In particular the enlarged value at z is allowed because the two rows of a K relation are independent. We obtain necessary Boolean Completeness.

## Counting

At each site the ordinary successor iterates of zero are available as an inductive field. At R the set of these whole denotations is invariant under G, so it is admitted as a current extension, with empty later rows if desired. Thus every Frege number is a standard iterate, and standard iterates count exactly the indicated finite sizes by the finite deletion rule. All finite subsets are admitted. R and L satisfy actual Infinity of individuals. At K each standard iterate still has a possible instance at L by transport of closed terms. This proves necessary Potential Infinity while K itself has a one-element individual domain.
