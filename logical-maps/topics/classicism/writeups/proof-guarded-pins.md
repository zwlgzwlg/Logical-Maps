# Priority tables with two colours and guarded pins

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

In [Directed sinks and priorities](directed-sinks-and-priorities.html) an infinite weakly rigid field survives the two-hat test. Here we keep an infinite weakly inextensible field, but persistence forces all weakly rigid fields to be finite.

## Maps

Both $W$ and $V$ have two countably infinite colours $A,B$ of ordinary individuals and one fixed dummy $*$. There are also three sorts of auxiliary labels.

* Each ordinary individual $x$ has a guard tied to $x$.
* For each $b\in B$ there is one singleton label tied to $b$ and carrying $\{b\}$. There are also countably many empty labels of this sort.
* Incidence labels carry neighbour sets in a countable bipartite graph with the ordinary individuals on the other side. Every finite adjacency pattern on either side has infinitely many realizations on the other, in either colour where applicable. Use the same graph at both sites. At $V$ alone add countably many empty incidence labels with no neighbours.

Obtain the graph by alternating finite extensions realizing all requests. No label carries $*$. Ordinary moves between either pair of sites consist of a map $f$ on individuals fixing $*$, a sort-preserving partial injection on labels and a cap in $\mathbb N\cup\{\infty\}$ bounding the size of the domain of that injection. Call labels in its domain live. Require the following.

1. A live guard at $x$ goes to the guard at $f(x)$, which must have the colour of $x$.
2. A live singleton at $b$ goes to the singleton at $f(b)$. An empty label of this sort can go to either kind in that sort.
3. For singleton and incidence labels reflect membership. If $f(x)$ belongs to the set carried by the image label, $x$ belongs to the set carried by the source label.

Compose both maps and take the minimum cap. The conditions compose. Symmetries preserve colours, ties, incidence and the classes of empty labels, with bijections and infinite cap. A finite matching respecting these data extends to a symmetry by back-and-forth.

## Tables and interpretation

Use the [tables of the rational interval construction](proof-rational-gaps.html#tables), now with the ordinary maps above. Priorities commute with ordinary maps and act trivially on individuals. They are empty or $(i,n)$ with $i<\omega_1$ and $n\in\mathbb N$. In a product keep the first occurrence of the least ordinal. Use a free ultrafilter on the columns $n$.

At each relational type take equivariant extension tables on all local tuples. Uniformly in the priority a row depends on the ordinary map only through its target, images of finitely many individual and label pins (including undefined), and cap truncated at a finite bound. Above a countable cutoff all rows agree with empty priority. Compare exactly at empty priority and, for each $i$, on almost all $n$ simultaneously on all ordinary maps and whole extensions. Read the identity row currently. Name $*$ and top relations.

The cited C verification applies because agreement on pins and truncated caps survives common postcomposition, and the target symmetries act bijectively on the domains. Prefixing $(i,n)$ keeps lower rows and fills the remaining rows and the empty one with that column. Thus representatives give identical shifted parameter classes almost everywhere at each $i$, independently of the new arguments at a binder. Necessity tests all ordinary maps at empty priority and at almost all columns of each priority.

Any current field supported by finite pins is available. Prescribe its translates at endomorphisms agreeing on the pins with a symmetry and empty rows elsewhere. This includes singletons and the invariant set of ordinary Frege iterates. Those iterates therefore exhaust the Frege numbers, and count precisely finite fields by deletion at successor steps.

## Two hats

For a truth $q$ at $W$ close its pins under ties to individuals, adding a neighbour of each pinned incidence label and guards for all pinned ordinary individuals. Take the true condition $g$ requiring an endomorphism matching a symmetry on these data, sufficient cap, and empty priority or one above the cutoff of $q$.

If $g$ is still possible after a move $h$, the pinned images already form a matching of finite diagrams, even at $V$. Indeed some continuation gives such a matching. The individuals retain their colours by the guards and remain distinct. Reflection at both steps makes incidences exact on the pins, and the selected neighbours prevent incidence labels becoming empty. Empty singleton-sort labels cannot have become singletons since the reverse change is forbidden. Cap and priority already meet the bounds.

For any local truth $p$ enlarge this image diagram by its pins and the individuals tied to them. Map the enlarged finite diagram into $W$ extending the inverse on the original pins, respecting all colours, ties and incidences. Represent new empty incidence labels at $V$ by fresh ordinary labels having no neighbours among these finitely many individuals. Send all other individuals to $*$ and leave other labels undefined, with infinite cap. This is legal by reflection, as is the inverse finite matching completed the same way. Both moves use empty priority. The first restores $q$ and the second allows $p$ to hold again. Hence at $h$ every local truth $p$ permits $q$ with $p$ still possible, exactly $\Diamond_{\ne}q$. This works on the very columns used to test a two-hat witness. Thus if $q$ witnesses $\hat{\hat\Box}r$, then $g$ witnesses $\Box_{\ne}r$.

## An infinite weakly inextensible field

Use the field with extension $A$ at every row from $W$. Given a test necessarily accepting each current $A$ member, choose a fresh individual in $A$ incident to all the pinned incidence labels, avoiding pinned individuals and those tied to pinned labels. At any ordinary map and for any target $a$ of colour $A$, send this individual to $a$ without changing the pinned observations. Retain only the pinned labels that were live, with the same cap. Reflection holds since the chosen individual is incident to every required source label and singleton labels cannot carry $a$. The same individual works for every map and column, so its necessary acceptance forces inclusion of the whole field. This proves weak inextensibility.

## A common pin for all members

Take a weakly rigid $F$ at $W$, or just a weakly inextensible $F$ at $V$. Let $E$ be its current tuple field. Enlarge the label pin to a set $T$ of size $k$ at least the cap bound. Let $P$ contain its individual pins, all individuals tied to $T$ and $*$. Let $d$ act identically on individuals with label part the partial identity on $T$ and cap $k$. Then $dF=F$ by the pin and cap bounds.

In fact $d$ fixes every tuple in $E$. To see this, test at endomorphisms of cap $k$ carrying all of $T$ live for fixedness by the partial identity on their image labels, with cap $k$ and identity on individuals. Elsewhere allow everything. Every transported tuple passes since those $k$ labels exhaust the live images. Apply weak inextensibility at $d$.

For $x\notin P$ let $d_x$ be $d$ also deleting $x$ to $*$. At either site $d_b$ fixes every tuple in $E$ for $b\in B\setminus P$. Use an extra empty singleton-sort label $z$ outside $T$. Test at endomorphisms carrying all of $T$ live and $z$ to a singleton $\{c\}$ with $c$ untied to the image labels of $T$. Require fixedness by the analogue of $d_c$ on the image of $T$. Elsewhere allow everything. This test is equivariant and finitely pinned. Every transported member passes, since we may first apply $d$ and reflection at $z$ excludes $c$ from the image. Now carry $z$ to $\{b\}$, fix $T$, delete $b$ to $*$, fix all other individuals and use just these $k+1$ live labels with cap $k+1$. This fixes $F$, so weak inextensibility gives the assertion.

At $V$ use instead an extra empty incidence label and deletion of the entire neighbour set of its image whenever that set misses the individuals tied to the image of $T$. For any $x\notin P$ choose an image incidence label outside $T$ meeting $x$ and missing $P$. The map deleting all its neighbours again fixes $F$. Fixedness by that deletion with label part $d$ implies fixedness by $d_x$ by composition.

At $W$ use persistence. For $a\in A\setminus P$ choose $b\in B\setminus P$ with matching incidences to $T$. Give $h$ the label part and cap of $d$, sending $a$ to $b$ and $b$ to $*$ and fixing all other individuals. It fixes $F$, so $h[E]\subseteq E$. The return $r$ with the same label part sends $b$ to $a$ and fixes the rest. Both maps satisfy reflection. Hence on $E$, in function order,
$$
 1=d_b=rh=r d_b h=d_a d_b=d_a .
$$
Here the middle insertion of $d_b$ uses $h[E]\subseteq E$. Thus all deletions fix $E$ in both cases.

## The finite bounds

Each tuple in $E$ has representatives pinned on $P,T$ alone with cap bound $k$. Prefix by $d$ and delete any remaining unpinned individuals of the chosen representatives by the $d_x$. This leaves the class unchanged.

If $E$ were infinite take distinct $b_n\in E$. Choose $j$ above the cutoffs of their reduced representatives and of $F$, then $i>j$. At $(i,n)$ and endomorphisms of cap at least $k$ matching a symmetry $\pi$ on $P,T$, omit exactly $\pi b_n$. Use full rows elsewhere. The common pin makes the test well defined and equivariant.

A fixed tuple in $E$ can hit an omission only when its $(i,n)$ shift equals $b_n$, by its reduced representative. This happens for at most one $n$. Indeed shifting again at $(j,m)$ for almost all $m$ gives the same original $j$ column regardless of $n$, whereas all $b_n$ are unchanged by that shift. Two hits contradict intersection of the two large sets. Thus the test necessarily accepts every member of $E$, yet misses a member of $F$ at every identity-map column at $i$. This proves Finite Weak Rigidity at $W$ and Finite Weak Inextensibility at $V$.

Finally include $W$ into $V$ by identity with infinite cap, and return by identity leaving the added empty incidence labels undefined. The composite is identity. Any inextensible field at $W$ is weakly inextensible on arrival, hence finite there. A finite union of tuple haecceities covers it necessarily there by weak inextensibility. Returning bounds the original field by the same finite number. Thus Finite Inextensibility holds at both sites and is necessary.
