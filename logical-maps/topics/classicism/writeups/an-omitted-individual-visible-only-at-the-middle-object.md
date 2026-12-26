# An omitted individual visible only at the middle object

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026.

Weakly Rigid Power and even necessary BF at $t$ can hold without
necessary Tame Rigidity. The
[[relational-barcan-and-weakly-rigid-power-imply-necessary-weakly-rigid-power|positive result]]
uses BF at every relational type.

## Weak rigidity

Write $W(F)$ for weak rigidity. We use its persistence condition and its weak inextensibility condition. The latter says that, for every admitted test $Z$ of the same type,
$$
[\forall\bar x\,(F[\bar x]\to\Box Z[\bar x])]\ \longrightarrow\ F\le Z.
$$
In particular, two weakly rigid relations with the same current extension are identical: apply weak inextensibility in each direction, using persistence of the other relation. Rigidity requires weak rigidity throughout the cone.

We use the action semantics of *Classicism*, Appendix D. An entity of relational type specifies an extension at each outgoing arrow, on tuples of the target domains. Transport is restriction by composition, and entailment is inclusion at every arrow. Identity is identity of whole entities, not equality of current extensions. All domain constructions below are recursive in type.

## A common entrance argument

Take an entrance object $D$ before the remaining objects $A,B,C$, with only the identity endomorphism at $D$, and exactly one arrow $d_U:D\to U$ for each other object $U$. Thus $f d_U=d_V$ for every tail arrow $f:U\to V$. Returns to $D$ are also allowed if each such arrow composed with its entrance is the identity. At $D$ allow arbitrary extensions at its identity and arbitrary extensions invariant under the target symmetry groups at its other arrows. Interpret individual constants by the distinguished point and relational constants by top.

For a set $E$ of current tuples at $D$, let $T_D(E)$ have extension $g[E]$ at every arrow $g$ out of $D$, where the image is taken by whole-entity transport. These are admitted extensions: each transported tuple is fixed by every target symmetry. Moreover, at any tail object $U$, for any subset $L$ of $d_U[E]$, the analogous image profile $T_U(L)$ is admitted at $U$. Indeed each tuple in $L$ has the same transport along all arrows to a given object, and those transports are fixed by target symmetries. Thus these profiles are equivariant and have empty pins.

An admitted image profile is rigid: it is persistent, and every test necessary on its current tuples contains all its arrow extensions. The same argument applies after transport, by composition. Consequently $D$ satisfies Rigid Comprehension and Tame Rigidity.

For Weakly Rigid Power, let $W(F)$ at $D$. Then $F=T_D(E)$ for its current extension $E$. Put
$$P_F=\lambda Y\, .\, W(Y)\land Y\le F.$$
Its current instances are exactly the $T_D(E')$ for $E'\subseteq E$. At $U$ its instances are exactly the $T_U(L)$ for $L\subseteq d_U[E]$: any weakly rigid instance has such a current extension and hence is identical to the indicated rigid profile. Each of these is the transport of $T_D(E')$ by taking $E'=E\cap d_U^{-1}[L]$. Thus $P_F$ itself is an image profile, indeed rigid. This argument works at every relational type.

## One-way entrances

Take the [intermediate marker construction](the-anterior-site-of-the-shifting-markers.html#an-intermediate-marker-with-and-without-returns) with no returns. Here $D$ denotes its singleton root $R$. All arrows with the same source and destination agree, on any prescribed finite pin, up to a target symmetry. At the middle site include its marker in the pin. At the last site an injection on this enlarged pin extends to a permutation fixing the distinguished individual. Hence every admitted proposition has just one bit per reachable object. Conversely every such assignment is empty-pinned and equivariant.

Transport restricts the assignment to the reachable targets. It is therefore surjective on propositions at every arrow, proving necessary Barcan at $t$ by lifting an arbitrary target proposition. The bit supported at the source object witnesses Actuality at each object. The common proof at the middle marker gives the failure of necessary Tame Rigidity with these same arrows.
