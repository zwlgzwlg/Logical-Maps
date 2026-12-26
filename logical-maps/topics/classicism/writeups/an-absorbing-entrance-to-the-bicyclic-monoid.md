# Grz, witnessing and strong atomic refinements

Write $D p$ for $\Box_{\ne}p$. Thus $Dp$ says that some true $q$ satisfies $\Box(\Diamond q\to p)$. We use factivity of the S5 necessity $\Box_5$.

For the models, use the action semantics of *Classicism*, §3.5. A relational profile at an object assigns to each outgoing arrow an extension on the argument domains at its target. Transport along $h$ takes the profile $F$ to $u\mapsto F(uh)$. In particular, equality is equality of entire profiles, and the relational Boolean order is pointwise inclusion at all arrows, not inclusion merely at the identity. All individual domains below are singletons.

## 1. An absorbing entrance

Let $B=\langle b,c\mid cb=1\rangle$ be the bicyclic monoid. Its distinct normal forms are $b^ic^j$ for $i,j\geq0$. Take objects $o,d$, with only the identity at $o$, endomorphism monoid $B$ at $d$, a unique arrow $k:o\to d$, and no arrows back. Put $uk=k$ for every $u\in B$. Use full domains and interpret every relational name by bottom at $o$.

There are just two arrows out of $o$. For any true proposition $p$ there, either $p$ holds at both arrows or it is false throughout the future of $k$. In either case $\Box(\neg p\to\Box\neg p)$ holds at $o$ itself. This proves Grz.

At $o$ the identity singleton is a strong atom: its transport along $k$ is empty. At $d$ the identity singleton transports along $u$ to the set of left inverses of $u$. The normal forms show that only the $b^i$ have left inverses, uniquely $c^i$. Thus every transport of this singleton is empty or a singleton. This proves necessary Strong Actuality.

For completeness, at either object and any relational type, take the actual extension $E$ of a given relation. Give its representative at $h$ exactly the direct image $hE$ under transport of the argument tuple. These profiles exist by fullness. At every arrow their subsequent extensions are again exact direct images, so they are persistent. A tester necessarily accepting every current member accepts every such direct image, proving inextensibility at every arrow. Thus the representatives are rigid and necessary Rigid Comprehension holds.

At $d$ the entire future is the full one-object bicyclic model. By the full-model computation of the two necessities in **Full action model: free product of a free monoid with an idempotent, the bicyclic monoid and an involution, glued constants**, §3, $\Box_5$ ranges over the units and $D$ over the arrows with a retraction. The only unit of $B$ is $1$, whereas $b$ has retraction $c$ and is not a unit. Hence $\{1\}$ is 5-necessary but not ND-necessary at $d$. In particular the boxed implication fails at $o$.

## 2. Propagating Grz by witnessing

The following arguments use only classical reasoning, S4 for the underlying box, and propositional abstraction and instantiation.

First, Grz at a point implies $\forall p\,(p\to Dp)$ there. Otherwise put $r=p\land\neg Dp$ for a counterexample. Grz gives a possibility at which

$$r\land\Box(\Diamond r\to r).$$

At that possibility, $r$ itself witnesses $Dp$, since $\Box(r\to p)$. This contradicts $r$.

We next show that local Grz excludes even a possible failure of its matrix for any proposition already available. Fix such a proposition $p$, and abbreviate

$$T=\Box(p\to\Diamond(\neg p\land\Diamond p)),\qquad Q=T\land p.$$

Here $Q$ is exactly the failure of the Grz matrix for $p$. Suppose $\Diamond Q$. Form the two propositions

$$s_+=\Diamond Q\land(T\to p),\qquad s_-=\Diamond Q\land(T\to\neg p).$$

At least one is true. But at every accessible point satisfying either $s$, there is a further possibility satisfying $\neg s\land\Diamond s$. Indeed, first reach $Q$. From there one can reach $\neg p\land\Diamond p$ and then $p$ again, with $T$ persisting throughout. For $s_+$ the middle point is false and the last true; for $s_-$ the first point is false and the middle true. In the latter case the middle point satisfies $\Diamond Q$ because $T$ persists to the last. Consequently neither $s$ could satisfy its Grz conclusion. This contradicts Grz for the true one.

Now apply Possibly Witnessed Possibility to the pure matrix $Q(x)$ just used. If there were a possible failure of Grz for any newly quantified proposition, there would be a possible failure for a propositional name, contrary to the preceding paragraph. A relational name of positive arity works as well: replace the proposition variable by the universal closure of the relation applied to its arguments. Every proposition is represented this way by a constant-in-the-arguments abstraction, using nonempty argument domains. This is just one schema instance with a pure matrix.

We obtain $\Box\mathrm{Grz}$. Applying the first argument necessarily gives $\Box\forall p\,(p\to Dp)$, which by factivity implies the required necessary inclusion.

## 3. Dense strong atoms with a full bicyclic future

We now replace the absorbing entrance by a family of entrances. The target $d$ again has endomorphism monoid $B$ and full domains. The source $o$ has endomorphism monoid $L$, the free monoid on countably many letters. There are no arrows from $d$ to $o$.

Choose an uncountable alphabet $K$ with distinguished distinct symbols $0,1$. Let $A$ consist of pairs $(n,x)$ with $n\in\mathbb Z$ and $x$ an infinite sequence in $K$ eventually constantly $1$. Define a left $B$-action by

$$b(n,x)=(n+1,0x),\qquad c(n,x)=(n-1,\operatorname{tail}(x)).$$

These maps satisfy $cb=1$. The arrows $o\to d$ are $A\times L$, with compositions $u(a,v)=(ua,v)$ and $(a,v)w=(a,vw)$. The actions commute, giving associativity.

### Domains and abstraction

For a countable $S\subseteq K$ containing $0,1$, let $\pi_S$ retain the height and replace all sequence symbols outside $S$ by $0$. This operation commutes with $B$.

At each relational type admit precisely the profiles at $o$ with arbitrary extensions on $L$, and with some such $S$ satisfying

$$\pi_Sa=\pi_Sa'\quad\Longrightarrow\quad F(a,v)=F(a',v)\qquad(v\in L).$$

These are equalities of whole extensions, including for higher argument types. Define the domains by recursion on type. Transport along a word preserves the support condition, and transport into $d$ is unrestricted. The identity and composition laws follow from the arrow laws.

To check abstraction, take the union of the supports of the finitely many source parameters and names occurring in the term. Entrances with equal collapsed sequence and the same word transport each parameter to literally the same target entity: compare its extensions after every $u\in B$, using commutation with $\pi_S$. Thus evaluation at the target agrees for every tuple of bound arguments, including arbitrary higher entities quantified over there. The resulting extension satisfies the support condition. At source words no condition is imposed. This proves closure under abstraction; the usual evaluation by transport gives an action model of C. In particular the restriction is not an assumption that arbitrary external collections are available as tests.

### Strong atomic refinements

Call $a$ clean if its sequence contains no zero. Every fiber of $\pi_S$ contains a clean element: replace the zero symbols in the collapsed sequence by a fresh symbol outside $S$. The result is still eventually $1$. Moreover a clean element is isolated by an admitted support containing every symbol occurring in it: its collapsed fiber for that support is a singleton.

Take any nonbottom source relation $F$ of any relational type. Choose an occupied arrow and a tuple in its extension. If this is an entrance $(a,v)$, replace $a$ by a clean element with the same collapse for a support of $F$, retaining the tuple. At the chosen word or clean entrance keep just that tuple and put empty extensions everywhere else. The resulting profile $W$ is admitted by the preceding isolation observation and lies below $F$.

After any transport this profile occupies at most one arrow, with at most one tuple. For a source-word transport this follows by right cancellation in $L$. For transport along $(a',v')$, a source-word singleton vanishes; an entrance singleton requires $v'=v$ and $ua'=a$. Writing $u=b^ic^j$, cleanliness forces $i=0$, and the heights determine $j$ uniquely. These exhaust the arrows. Against every admitted tester at the transported type the singleton therefore lies either below the tester or below its Boolean complement; the empty profile does too. This proves the full strong-atomicity schema at $o$, including its propositional instance.

### Necessary inextensible comprehension

At $o$ retain a relation's actual extension just at the identity, putting empty extensions elsewhere. This is admitted, and all its nonidentity transports are bottom, since no nonidentity source word has a left inverse and no entrance returns. At the identity any tester necessarily accepting its actual members contains this profile. At all other arrows the inextensibility test is trivial. At $d$ use the full-domain direct-image construction of §1. This proves the necessitated schema at every relational type.

### Gluing both kinds of witnesses

Enumerate the pure matrices with matching distinct name tuples and a witness at either object, recording each witnessing object separately. This is countable. Choose witnesses before interpreting the names. Assign distinct free letters $f$ to the entries.

For an entry witnessed at $o$, prescribe each matching name on the arrows $wf$ and $(a,wf)$ by the corresponding whole witness profile at $w$ and $(a,w)$ respectively. Its transport along $f$ is then exactly the witness.

For an entry witnessed at $d$, fix $a_*=(0,111\ldots)$. The map $u\mapsto ua_*$ is injective: the initial zero count gives $i$ and the height gives $i-j$ for $u=b^ic^j$. On entrances $(a,f)$ prescribe the witness extension at $u$ when $\pi_{\{0,1\}}a=ua_*$, and the empty extension otherwise. This realizes the entire target witness by transport along $(a_*,f)$. Use empty extensions at unspecified positions. The sites are disjoint by final letters, and the union of the supports required for any name is countable. Hence these are admitted interpretations.

Every possible existential pure matrix is witnessed at one of the two objects, so the construction establishes Possibly Witnessed Possibility, and therefore Witnessed Possibility as well. Finally the future of $d$ has not changed at all. The bicyclic calculation of §1 again refutes the necessary inclusion at $o$.

The distinction underlying the last model is that density of strong atoms at the source does not require their transports to be dense among the target relations. The occupied clean entrances provide the refinements, while the full target still admits propositions detecting the noninvertible split monomorphism.
