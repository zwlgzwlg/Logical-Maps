# Finite-pin countermodels with universal exits and a blind predecessor

## Typed actions and universal exits

Use the typed action semantics of *Classicism*, §§3.4–3.5 and Appendix D, with the symmetry condition illustrated in *One new individual at the upper point*. We give the construction including the exits, since these must preserve abstraction and literal identity without assuming full higher-order domains at their targets.

### Witnessed diagrams

We first obtain a set of pointed Henkin diagrams realizing the required consistent formulas. Use a reserve of names of every type and take complete locally C-consistent witnessed theories in this language. A consistent starting set using only a subalphabet with sufficiently many fresh names admits such a completion by the usual successive decisions and existential witnesses: adding a fresh witness preserves consistency by generalization. In particular every closed term is named, by witnessing its equality to something.

At a diagram $D$, entities are names modulo identity in $D$. Application and abstraction use the corresponding named terms; substitutivity makes this independent of representatives. An arrow $s:D\to D'$ is a type-preserving substitution of names by names such that
$$
\Box A\in D\quad\Longrightarrow\quad sA\in D'.
$$
T and 4 give identities and composition. Persistence of identity makes transport well-defined and transports naming equations, hence term values.

If $\neg\Box A\in D$, the boxed matrices of $D$ together with $\neg A$ are consistent: a finite inconsistency would yield $\Box A$ by normality and necessitation. Injectively rename into a subalphabet leaving fresh names and take a witnessed completion. This supplies an arrow falsifying $A$. Thus the Boolean clauses, witnesses, beta conversion and this arrow argument give the truth lemma, including quantification over the entire diagram domains. By the C law
$$
F=G\ \longleftrightarrow\ \Box\forall\bar x\,(F[\bar x]\leftrightarrow G[\bar x]),
$$
relational entities are separated by their extensions at continuations, including at arity zero.

Use a set of labelled pointed diagrams for all consistent pure possibility instances with their displayed variables named, and for the negations of all nonprovable closed identities, both pure and in the fixed signature. For the latter replace the finitely many occurring constants by designated names. Inconsistency after this replacement would give a proof of the original identity by substitution. Fresh naming of the possibility parameters likewise preserves consistency. The theories, substitutions and labels all range over sets.

### Profiles and closure

The core objects below have individual maps closed under composition and specified groups of symmetries among their automorphisms. In the models with exits, from a core object $U$ allow an entrance $(a,d)$ to each labelled diagram $D_a$ for every individual map $d:U\to D_a^e$. Thereafter follow only diagram arrows. An exit history consists of $(a,d)$ and a diagram arrow $s$ out of $D_a$, possibly its identity. Precomposition by a core arrow $f$ replaces $d$ by $df$; postcomposition by a diagram arrow composes the tail $s$. These rules are associative. Different histories need not be identified by their final individual maps.

Inductively on types, a core relation $F$ has:

- an extension $F_f$ on the entire target tuple domain for every outgoing core arrow $f$;
- a whole diagram entity $F_{a,d}$ of its type at each entrance.

Require $F_{gf}=g[F_f]$ for every target symmetry $g$, and a finite source pin $S$: core arrows with common target agreeing on $S$ give equal extensions, and entrance maps agreeing on $S$ give equal entities for each fixed label. Admit all these profiles. For propositions the extensions are truth values. Without exits omit the second coordinates.

Transport along $f$ is precomposition, with coordinates $F_{hf}$ and $F_{a,df}$; along an exit history it is $s\cdot F_{a,d}$. These are actions, and $f(S)$ pins the core transport. Agreement on $S$ gives equality of whole transports along core arrows with common target, by precomposing every subsequent coordinate. Individual entities use singleton pins. Equality of extensions at all continuations implies equality of profiles, by diagram separation for the entrance coordinates. Conversely equal profiles have equal extensions throughout.

For abstraction form the extension at each core arrow by evaluating the body with transported parameters and all current target arguments. At an entrance use the diagram denotation of the abstraction with its transported parameters. The union of the free parameters' pins suffices: agreement gives identical transported parameters independently of the bound arguments. Equivariance follows by changing arguments under the target symmetry, which acts bijectively at every type by its inverse. More explicitly, the simultaneous term induction uses transported slices for application, whole-entity equality for identity, and the classical current operations for Booleans and quantification. Symmetries preserve these clauses; for the box they biject continuations by composition. The abstraction clause just given therefore preserves equivariance and commutes with precomposition, including at entrances by the diagram term equations. This verifies closure, beta conversion and transport of term values. The box tests every continuation, as required also by the identity law. No arbitrary extensions are added inside a Henkin diagram.

### Simultaneous interpretation

Choose the core cardinalities large enough for distinct designated individuals for all individual constants. Give each relational constant full core extensions and at each entrance its designated diagram entity, independently of $d$, using top for unspecified constants. These are empty-pin profiles. Interpret constants subsequently by transport along histories, equivalently in the rooted unfolding.

For a signature identity failure choose the entrance map carrying the designated individuals to the corresponding diagram values. The relational values already match. Root identity would persist there, a contradiction. The pure identity failures follow in the same manner. For every pairwise distinct displayed tuple choose a map to the named individual witnesses of the desired pure formula. Maps need not be injective, and the empty tuple needs no constraints. This establishes both distinctness schemas and every instance of Possibility Plus simultaneously in each exit model.

## Marked-tail shifts

Take one core object $W$ with a neutral individual $c$ and slots indexed by $n\in\mathbb Z$. Each slot has an old part of the same infinite cardinality, and slots $n\ge0$ also have a marker $b_n$. Symmetries independently permute the old parts and fix everything else.

An arrow of kind $(k,t)$, where $k\in\mathbb Z$ and $t\ge\max(0,-k)$ is an integer, fixes $c$, injects slot $n$ into slot $n+k$, and sends old individuals to old individuals. It sends $b_n$ to $b_{n+k}$ for $n\ge t$ and to an old individual otherwise. Allow all such injections. Following $(k,t)$ by $(l,u)$ gives kind
$$
(k+l,\max(t,u-k)).
$$
The identity has kind $(0,0)$. Any two arrows of the same kind agree on any prescribed finite pin after postcomposing one by a symmetry, by extending finite partial bijections in the old parts. Thus propositions are constant on each kind.

Let $w$ hold exactly on kind $(0,0)$, with bottom entrance coordinates. It is pinned by $b_0$, since its core test is whether $b_0$ is fixed. It entails every current truth. After $(k,t)$ it is impossible unless $t=0$, in which case its continuation event is exactly kind $(-k,k)$, by the composition formula. Such an event decides every proposition by interpolation; at exits the transport is bottom. Hence $w$ is a true strong atom.

For any current truth $p$, use $w$ as the two-hat witness. At a continuation where return to $w$ is impossible, top witnesses $\Box_{\ne}\neg w$ there, reading $w$ as transported. At a nonactual recoverable core arrow $f$ we have $k>0,t=0$. Choose the local kind-$(0,0)$ event $r$ at its target. Every $g$ with $w(gf)$ has threshold $k>0$, so $r$ is impossible after $g$. Consequently $r$ witnesses $\Box_{\ne}\neg(f\cdot w)$. On $w$ itself $p$ holds. This proves $\Box(\Diamond_{\ne}w\to p)$.

For weakly inextensible comprehension put $Y=\lambda\bar x\,(w\land X[\bar x])$. It is currently coextensive with $X$. A tester necessarily accepting every current member gives a true current universal inclusion, which $w$ entails. Off $w$, $Y$ is empty, so the tester is entailed by $Y$. This works at every arity.

For all individuals apply the [missing-marker lemma](one-new-individual-upper-point.html#missing-marker-lemma) to shifts of kinds $(1,0)$ and $(-1,1)$. On core arrows with positive shift the first test excludes just $b_0$, which no such arrow hits. One old individual pins the shift. On core arrows $h$ the second test excludes $h(b_0)$, so it accepts all other individuals by injectivity. These tests are equivariant. Use full rows everywhere else, in particular top at every exit for both tests, since exits can identify individuals. The composite has kind $(0,0)$ and hence agrees on every finite pin with a symmetry. Thus Inextensible Comprehension fails at $W$. The strong-atom and failure arguments work unchanged without exits.

## Irreversible block enlargement

Instead use one core object partitioned into infinitely many singleton blocks and equally many two-element blocks. Allow all injections mapping each block into a block and distinct blocks into distinct blocks. These compose; the symmetries are all block automorphisms. Add the universal exits.

For a true proposition $p$ pinned by $S$, let $q$ hold on core arrows sending every singleton represented in $S$ to a singleton, and give it bottom entrance coordinates. This is a true, equivariant proposition pinned by $S$. Each such arrow agrees on $S$ with a symmetry, by extending the finite block correspondence, so satisfies $p$. Enlargement cannot be undone, and exits cannot return. Therefore $\Box(\Diamond q\to p)$, proving ND-necessity of every truth.

If $Y$ is currently universal with pin $S$, choose a singleton $a$ outside $S$. An arrow fixing $S$ can send $a$ into a pair: shift a countable sequence of pair blocks disjoint from $S$ forward by one, and use the vacated first block. At this arrow $Y$ is universal by pinning. The tester excluding just the mate of the image of $a$ whenever paired, otherwise accepting everything, with top at exits, is equivariant and pinned by $a$. Every original individual necessarily passes because distinct blocks have distinct target blocks. This contradicts even weak inextensibility, hence also inextensibility.

## A blind predecessor

Use the shift object without exits. Add a singleton object $R$ with only its identity endomorphism and a unique arrow $j:R\to W$ landing at $c$, with no arrows back. Every core shift satisfies $fj=j$. The profile construction applies, and the outgoing arrows and domains of $W$ are unchanged.

The current-only event at $R$ is a true strong atom, becoming bottom at $j$. Together with the strong atom at $W$ this proves Necessary Strong Actuality. Yet the failure of comprehension at $W$ disproves Necessary Inextensible Comprehension at $R$.

For every proposition $p$ at $R$, its transport at $j$ is constant throughout $W$, since $fj=j$. If true there it is ND-necessary there using top. If true at $R$ it is ND-necessary at $R$ using the current-only event. These exhaust the arrows from $R$, giving $\forall p\,(p\le\Box_{\ne}p)$.

Finally, for any $p$ true at $R$, every accessible point where it is false is a point where it is necessarily false, by the same constancy. Hence $\Box(\neg p\to\Box\neg p)$ holds at $R$ itself. Reflexivity supplies the possibility required by Grz. This does not propagate Grz to the new propositions at $W$: every occurrence of its local kind-$(0,0)$ event admits a departure of kind $(1,0)$ followed by a return of kind $(-1,1)$. The distinction between the current quantifier and a necessary quantifier is therefore essential.
