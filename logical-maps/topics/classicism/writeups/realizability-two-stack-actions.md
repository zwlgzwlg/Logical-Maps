# Fitelson’s two stacks in the action semantics

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.

The [Isabelle/HOL development](https://github.com/fitelson/hom-isabelle/tree/ae95a56/Applications/relational-choice)
and [[realizability-two-stack-bottoms|Fitelson’s proof]] are the sources of the construction.
The Lean proof makes the auxiliary points into an action model. For **every signature**, at **every
root** in one inhabited category, it proves the validity conditions for C and the following
simultaneous assertions.

* Relational Choice, necessarily Relational Choice and necessarily Modalized Relational Choice.
* For **each** closed type, necessarily the negation of Transversal Choice and necessarily the
  negation of Transversal at that type.
* For **each** type, necessarily the Axiom of Infinity.

In particular, even adding both necessitated choice schemata to C does not prove a single
closed instance of either transversal principle.

## Where the arrows come from

Use the two-bottom machine of sections 1–3. A point decides tests on parameter assignments,
contains the uniformly realized tests, and is closed under modus ponens. A box tests whether
some standard program realizes the argument. Each ground sort has a supply of parameter slots
in levels. A name depends on a bounded initial segment of the levels. For each test on such a
segment and an extra argument, the next level reserves a witness slot. At the points we use,
a failed universal test has a counterexample in its slot.

An arrow changes the assignment of parameters. It preserves bounded dependence and carries
each boxed fact at the source to a fact at the target. Reflexivity and positive introspection
give identities and composition. The converse is the crucial step. If a box fails, shift the
old parameters along each slot, freeing its first entry. Require the shifted boxed facts and
the negation of the shifted argument. A finite inconsistency would already prove the box by
distribution and necessitation. Add the witness requirements using the fresh entries, then
extend to a maximal consistent point. This gives an actual arrow witnessing failure. Thus the
map's quantification over continuations computes exactly the auxiliary box, including for
open tests with parameters.

Use the partial equivalences of sections 5–7 on names. At the base types use necessary equality
or necessary equivalence of truth. At higher types require related results on related arguments
at every continuation. Quotient the self-related names and transport by precomposition.
Application at all continuations gives the relational tables of the action model. The
induction on terms checks that the tables for abstractions belong to the domains, with
new arguments quantified at the target. It also justifies Logical Equivalence by validity.
Checking material agreement only at a designated root would not justify that rule.

## The two directions of Choice

On the positive side, the auxiliary order on $W=\omega_1+1$ has least members for nonempty
definable fields. The enumeration of standard programs supplies candidates for a least
representative of each class. At that representative, search the ground list of proposed
outputs for the first one related by the given relation. The construction is a ground operation
on the relation. Its graph gives a functional subrelation for serial inputs at every
continuation, including inputs first available there. This proves the modalized assertion.

On the negative side, individuals code bounded subsets of $\omega_2$ together with bounds.
A transversal for equality of the coded sets would prescribe one strict upper bound for each
such set. Consider the coded towers that append this bound to each preceding segment.
The order requires strict increase at both Boolean atoms and well-ordering for definable
subsets. The towers agree up to the shorter length. Their union is a definable chain.
One coordinate determines a chain member, so hold the other coordinate fixed and use the
program list to recover the member. At the fixed coordinate the list is bounded by regularity
of $\omega_2$. Repeating this on the other side bounds the entire chain. Its code now
allows the same operation to extend the union, contradicting maximality. An embedding of individuals into propositions obtained from the
two-bottom tests, and constant functions at higher types, carry this obstruction to every
type by restricting back to the embedded copy.

The same embeddings give a countable sequence of distinct elements at every type. On that
field the successor shift is injective and misses its first element. The finite-cardinality
induction of section 12 excludes finiteness. The construction works at every point.

## Scope of the certificates

The Lean entry points in the TwoStack namespace are **strengthened**, **exists_root**,
**transversal_choice_not_derivable** and **rc_not_tc**. The first combines the separation
and Infinity in one action model. For the map we specialize to its one-symbol signature
and one fixed root. The same witness also gives signature B, failure of signature
Independence, failure of .2 by incompatible permanent settlements and failure of McKinsey
by a proposition that remains unsettled. The individual verdicts marked as verified identify
the exact scope of the map audit. The further informal results recorded for the model have
separate proofs.
