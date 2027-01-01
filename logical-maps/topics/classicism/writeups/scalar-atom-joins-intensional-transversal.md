# Joins and the choice of representatives

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

## A scalar atom gives a canonical restriction

Assume local **Atomicity at t**, local Boolean Completeness and local Intensional Choice. Fix a type $X$, which may be $e$, and write $P=Xt$. There is one $J^{Pt}$ which necessarily selects exactly one literal representative of each current coextension class. The only completeness used is at $Pt$, for the following single join.

In the source take all scalar atoms $a$ and all $U^P$ with $U=aU$, where $aU$ abbreviates $\lambda x.a\land Ux$. Take the join $J$ of the corresponding properties
$$
     D_{a,U}(V)= a\land(V=U).
$$
The family has a literal definition by existentially binding $a,U$ and testing identity to this expression.

Any two pieces necessarily select identical representatives whenever they select coextensive ones. Different atoms are disjoint. For the same $a$, if $U,V$ are coextensive anywhere under $a$, then $a\le(U\equiv V)$ by atomhood. Off $a$ both are empty, hence $U=V$ by necessary coextension. This argument uses atomhood only where the join is formed.

For clarity, compatibility of $D,E$ means $D\le\Gamma E$, where
$$
 (\Gamma E)(U)=\forall V((EV\land U\equiv V)\to U=V).
$$
This condition is symmetric. For each piece $E$, $\Gamma E$ bounds every piece, hence bounds $J$. Therefore $\Gamma J$ bounds every piece, hence bounds $J$. This is the [two uses of leastness](boolean-completeness-and-modalized-relational-choice-imply-necessary-transversal.html). Individual instances of the join need not be individual instances of some old piece.

Suppose a class is missed somewhere. Put $M(V)=\neg\exists W(JW\land W\equiv V)$. Take a scalar atom $a\le\exists V\,M(V)$. By Intensional Choice on $\lambda V.(a\to M(V))$ obtain an $s^{Pt}$ necessarily selecting a single property, missed whenever $a$ holds. Now form at the source
$$
       U=\lambda x.a\land\exists V(sV\land Vx).
$$
It satisfies $U=aU$. Thus $J$ selects $U$ everywhere on $a$, yet there it is coextensive with the unique $s$-instance, a contradiction since $a$ is nonzero. No parameter naming a future class has been assumed.

Two alternative hypotheses give the same coverage argument.

* Relational BF at $P$ gives a current $V$ with $a\land M(V)$ possible, by applying it to the negation. Use $U=aV$ directly.
* Self-Atomicity at $Pt$ gives a self-atom $s$ below $\lambda V.a\land M(V)$, nonzero and single-valued wherever instantiated. Indeed at an instantiation the local atom meets the identity test for that instance, hence lies below it. The same $U$ as before contradicts the miss wherever $s$ is instantiated.

## Arbitrary equivalences

Even all three variants together cannot imply local Transversal Choice. Take a one-world Henkin structure with a distinguished individual and infinitely many disjoint pairs of other individuals. At every relational type take all subsets of the tuple domain invariant under independent pair swaps outside a finite pin. Term formation respects the group action and a finite list of parameters has a joint pin. Literal equality is tested by singletons, so this is a C model with trivial modality. Every nonempty relation contains a singleton and the union of any admitted family has its family's support. This gives Atomicity, Self-Atomicity, Intensional Choice, BF and Boolean Completeness throughout. Yet a transversal of the pair equivalence, with the distinguished individual alone, must choose a side at a pair outside its support. A swap there reverses its choice. One may equally use the corresponding pair equivalence on individual singletons with other classes trivial at type $et$.

With **local Relational Choice** added there is a direct uniform argument for arbitrary, even fresh equivalences. This implication is already covered by [the general result without Atomicity](boolean-completeness-and-both-choices-imply-modalized-relational-choice.html). Here is the specific extension of the atom method, exhibiting what is missing without the extra choice.

For the same $X,P$ use as literal requests the pairs $(a,U)$ with $a$ a scalar atom, $U=aU$ and $a\le\exists x\,Ux$. At each request Intensional Choice gives $s^P$ necessarily selecting one object and satisfying $a\le\forall x(sx\to Ux)$. Choose such answers simultaneously by local Relational Choice, with arbitrary answers off the requests. At type $PXt$ form the join $K$ of
$$
  K_{a,U,s}(V,x)=a\land(V\equiv U)\land sx
$$
for these requests with their selected answers. Necessarily any two pieces assign identical outputs on coextensive inputs. Indeed when both apply the atoms are the same and coextension forces literal identity of the masked requests as before, so the chosen answers are identical at the source. The same symmetric comparison applied twice gives this law for $K$. Every piece lies below $\lambda Vx.Vx$, so $K$ does too.

If some inhabited predicate had no answer somewhere, take an atom below this assertion. Use Intensional Choice to pick one such predicate there, with arbitrary fallback, then form its masked union $U$ as in the first proof. This is a source request and the associated piece answers the allegedly unanswered predicate everywhere on the atom. Thus $K$ necessarily answers every inhabited predicate. At any destination for any equivalence $E$ use $\lambda x.K(\lambda y.E(x,y),x)$. It selects one per class because all members' inputs are coextensive. This last application is local to the destination. It did not require an original $E$.

For the version using relational BF instead, the existence of a selecting $s$ at a request follows by applying BF to the *predicate* sort $P$, since a singleton predicate within $U$ exists wherever $a$ holds. Take a source spelling giving such a singleton somewhere on $a$, which suffices by atomhood. Similarly for Self-Atomicity take a self-atom below $U$, necessarily instantiated throughout $a$ by atomhood. In both cases only demand selection under the guard throughout the construction. The same two variants supply the masked union witnessing a missed request by the first argument. Thus for each of the three variants the additional assertion of necessary Transversal Choice is equivalent to local Relational Choice. The converse uses reflexivity and the ordinary implication from Transversal Choice to Relational Choice.

## The isolated root before permutations

Add **necessary scalar Boolean Completeness** to the existing [isolated root before permutations](symmetric-permutation-entrance-without-return.html), setting `permutations` itself. The argument at the later site is the scalar join proof of [the older model without the isolated root](symmetric-permutations-infinite-classes.html), allowing one extra fixed individual 0.

The root has four scalar elements. At V every scalar depends just on the equivalence pattern induced by an arrow on a finite pin of ordinary individuals. Indeed all arrows are permutations fixing 0. Two restrictions with the same pattern are related on the pin by postcomposition with an automorphism of the partition fixing 0, using the infinitely many infinite classes. Conversely every union of patterns on a fixed finite pin is an allowed scalar. Patterns on two pins agreeing on their intersection amalgamate. Identify classes as demanded through the overlap and keep the others separate, then send the combined finite set injectively to realize the result and extend to a permutation fixing 0.

Let X be a property of scalars at V with pin N, omitting 0 from pins throughout. Its present members are permuted among themselves by every automorphism of the partition fixing N pointwise. Take the scalar consisting of the N-patterns realized in at least one such member. It bounds them. If an upper bound with pin M containing N missed one of these patterns somewhere, take a witnessing member p and move its pin P outside N off M by permutations within classes fixing N. The moved scalar is still a member, with pin P' meeting M only inside N, and still realizes that N-pattern. Amalgamate this P'-pattern with the missed M-pattern. The upper bound then fails on a member. This proves minimality, and complements give meets.

The calculation applies on the whole later domain and no later arrow leaves V. Hence the new sign holds at the root. The existing necessary Vicinity and failure of necessary Transversal are unchanged. At the root current selectors are unrestricted, the identity-only proposition gives Actuality and even full relational joins hold by separate unions of the unrestricted current extensions and invariant exit extensions.
