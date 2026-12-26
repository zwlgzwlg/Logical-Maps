# Witnessed entrances with a terminal detector

The two Strong Atomicity implications with Witnessed Possibility have a common countermodel. We modify the construction of *Injective entrances with root permutations* in three respects. Words provide independent places for writing witnesses, countable pins allow all the required writings in a single constant, and a terminal marked site makes the moving coordinates observable as propositions. The last modification allows the genuine individual domain to be used independently for interpreting individual names.

## Sites and arrows

Work in ZFC. Take four sites $R,E,O,D$, each equipped with an auxiliary set $U_V$ of cardinality $\aleph_1$. Mark one point $*$ at $O$ and one point $\dagger$ at $D$. These sets are not the individual domains. Use the following coordinate maps:

* At $R$ use permutations, and from $R$ to each other site use all injections.
* From $E,O$ to $E$ use all injections, and from $E,O$ to $O$ use all injections missing $*$, together with the permutations at $O$ fixing $*$.
* From $E,O$ to $D$ use all injections. At $D$ use just permutations fixing $\dagger$.

There are no other coordinate maps. The list is closed under composition. The designated symmetry groups are the full permutation groups at $R,E$ and the marked-point stabilizers at $O,D$.

Take a common nonempty individual set $I$ large enough to give the individual constants distinct initial values. Let $K$ index all syntactic requirements $(P,\bar x,\bar c)$ of Witnessed Possibility. Take the free monoid on $K\times I^I$, adjoining a spare generator if necessary. Every coordinate map is allowed with every word label. Labels concatenate in traversal order; on individuals a letter $(k,d)$ acts by $d$, the spare letter by the identity, and words by successive application. Identities and designated symmetries have empty label. Thus individual transport is functorial, with no injectivity requirement on the individual action.

## Typed interpretation

At each relational type take tables on outgoing arrows, whose rows are arbitrary subsets of the full target argument product, subject to the following two conditions. At $t$ the rows are bits.

1. Some countable source pin $S\subseteq U_V$ determines the rows: equal target, equal label and agreement on $S$ suffice for equality of rows.
2. Postcomposition by a designated target symmetry carries the row to its direct image under that symmetry.

Transport of tables is precomposition. The image of a pin pins the residual. Moreover, arrows agreeing on a pin with the same label and target transport the entire object identically, by considering all further compositions. Individual objects require no coordinate pins.

We use repeatedly that a countable partial bijection between auxiliary sets extends to a bijection, and that countable injections with prescribed old range extend to injections with old range. Indeed the unused sets have cardinality $\aleph_1$. At a marked source enlarge pins to include the mark.

Every current extension is invariant under the stabilizer of a countable pin. Conversely any such invariant extension is available. Propagate it on the empty-label designated group by direct image, using empty rows elsewhere, except at $E$, where it must also be propagated on empty-label endomorphisms by completing their restrictions on the pin to permutations. Invariance makes the answer independent of completion. At $O$ the marked source pin distinguishes permutations from old-range endomorphisms. This proves the converse, and in particular gives current singleton tests at all types.

For clarity, the interpretation of terms uses current classical evaluation on the transported assignments at every arrow. Application takes sections and abstraction assembles the whole local argument table. The union of the finitely many parameter pins suffices: agreement gives identical transported assignments, including the same individual action because the labels agree. Equivariance follows by bijective relabelling of the target domains, including all quantified domains. Composition gives transport and substitution, and sections and assembly give both conversions. Singleton tests separate literally distinct objects. Current classical evaluation validates H; H-equivalences give identical abstract tables at all transported assignments, validating C. In particular native entailment is rowwise inclusion. These checks do not require auxiliary coordinates to be individuals of the language.

## Joins and weakly inextensible coextensions

Here is a common interpolation argument at every site. For a current tuple family $A$ invariant on a countable pin $S$, write $k\sim_S f$ for agreement on $S$ with equal target and label. Put

$$Y(f)=\{kx:x\in A,\ k\sim_S f\}.$$

This table is pinned and equivariant. Its identity row is $A$: at $E$ complete the relevant countable restriction, including a pin of $x$, to a permutation fixing $S$; elsewhere the identity class already uses symmetries fixing $S$. Every current member is necessarily accepted.

Suppose $L$ necessarily accepts those members. Given a contributor $kx$, enlarge a pin $T$ of $L$ and a pin $U$ of $x$ to contain $S$. There are a source symmetry $\pi$ fixing $S$ and an arrow $a$ of the prescribed target and label such that

$$a|_T=f|_T,\qquad a\pi|_U=k|_U.$$

Indeed, match each element of $U$ whose $k$-image lies in $f[T]$ to its corresponding preimage in $T$. Send the unmatched elements outside $T$ and complete to a permutation. The combined prescriptions for $a$ are injective and extend to the required map. At a marked source the mark belongs to $S$, so the prescriptions respect the distinction between group and old-range arrows. At a marked target requiring old range both prescriptions already avoid the mark. For group arrows use permutation completion. The labels cause no additional constraint since $\pi$ has empty label.

Consequently $kx=a(\pi x)\in L(a)=L(f)$. This proves weak inextensibility of $Y$. For a current family $A$ of relations the same calculation gives the join

$$J(f)=\bigcup\{P(k):P\in A,\ k\sim_S f\}.$$

It is an admitted upper bound; for any upper bound $L$ the interpolation with a pin of $P$ gives $P(k)=(\pi P)(a)\subseteq L(a)=L(f)$. Complements give meets. Both arguments apply at every reachable site and in every arity.

## Strong atoms and Barcan at the root

Take a nonempty row of a root relation and a tuple in it. Replace its coordinate map off the relation's pin by a bijection to the same target, keeping the label. Enlarge the pin by the preimages of a countable tuple pin and of the target mark, if present. On the orbit of this enlarged restriction under target symmetries use the corresponding transported singleton, and elsewhere use empty rows. This is well-defined by tuple pinning and lies below the original relation.

After any prefix, two occupied continuations have the same target and the same remaining word, by left cancellation. They align on any additional countable pin by a target symmetry: at a marked target both send the same specified coordinate of the intermediate source to the mark. Include the image of the enlarged root pin in the alignment. Thus a nonempty admitted subrelation of the residual contains every occupied singleton, using its own pin in this alignment. Every residual is therefore bottom or an atom. This proves Strong Atomicity in all relational types, hence also scalar Strong Atomicity and Self-Atomicity.

For propositional Barcan, a possible failure of a universal property can be retained while replacing the witnessing arrow from $R$ by a coordinate bijection $b$ agreeing on the property's pin, with unchanged label. Every target scalar $Q$ lifts along $b$. Pull its pin back along the coordinate bijection; on a root arrow use $Q(g)$ if a composite $gb$ agrees with that arrow on the pulled-back pin and has its target and label, and use false otherwise. Cancellation and pinning give independence of $g$; the prescription is equivariant and pinned. Its $b$-residual is exactly $Q$. Hence the counterexample would already contradict the universal necessary premise at $R$.

## Simultaneous signature witnesses

Construct the domains before assigning the signature. For each pure formula and ordered variable tuple admitting witnesses at $R$, choose one witnessing tuple there. Up to renaming variables there are only countably many such pure syntactic patterns in the simple type language. Reuse the chosen tuples for every matching list of constants. All their relational entries together have a countable union of pins.

For each satisfiable requirement $k$ choose its letter $(k,d)$ so that $d$ sends the initial values of its individual names to the required individual entries. Distinctness of the names and their initial values ensures that such a function exists. For a relational name occurring in the requirement, prescribe its table on words beginning with that letter as follows: remove the initial letter and use the chosen entry's row at the remaining word with the same coordinate map and target. On all unprescribed rows use empty extensions. These prescriptions are disjoint, equivariant and countably pinned, even when the signature is uncountable, by the reuse of witnesses.

Along the root identity coordinate map with the selected one-letter label, each prescribed constant consequently transports to its chosen entry as a literal object. Individual values transport as prescribed as well. Purity makes the original witness choices independent of this signature assignment. The full Witnessed Possibility schema follows.

## Failure of comprehension at E

For $V=E,O$ and $u\in U_V$ let $p_u^V$ be the scalar true exactly on arrows to $D$ sending $u$ to $\dagger$, with no label restriction. These scalars are admitted and pairwise distinct at each source, since injections into $D$ are unrestricted. Along any arrow $f$ between $E,O$ they transport to $p_{f(u)}^{\mathrm{target}(f)}$.

Apply the [missing-marker lemma](one-new-individual-upper-point.html#missing-marker-lemma) to $A=\{p_u^E:u\in U_E\}$, available by symmetry invariance. With empty labels use an entrance $i:E\to O$ and return $m:O\to E$. Their composite agrees on each countable pin with a permutation preserving $A$. The first tester permits just old codes $p_v^O$ on empty-label entrances into $O$. The second omits $p_{m(\ast)}^E$ on each empty-label return $m$. Give both tests full rows elsewhere, including at the detector. They are equivariant with pins $\varnothing$ and $\{\ast\}$ respectively. Injectivity and distinctness ensure that the second accepts all old codes yet omits a member of $A$ on return.

The failure is at type $tt$ at the accessible site $E$, and therefore refutes necessary Inextensible Comprehension at the root. The construction establishes both separations without restricting the supply of individual or relational names.
