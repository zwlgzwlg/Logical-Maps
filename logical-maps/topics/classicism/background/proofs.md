# Proofs to read together

A proof often gives several entries in the map. These paths start with the common
argument and point out where a hypothesis changes. For constructions in the opposite
direction see [[models|Choosing a construction]].

## Choice and joins

* **Recovering transversals.** Under Relational Choice it suffices to
  [[relational-choice-and-countable-boolean-completeness-t-imply-transversal-choice|name one tail filter]]
  on a sublist of disjoint losses. Two countable joins of propositions do this
  by separating the even and odd terms. Weakly inextensible comprehension
  does it by bounding the finitely many exceptions and also gives
  [[relational-choice-and-weakly-inextensible-comprehension-imply-actuality|Actuality]].
* **From a well-order to Vicinity.** With full Boolean Completeness at $t$,
  [[well-ordering-and-boolean-completeness-t-imply-vicinity|encode each piece of a proposition on a later piece]].
  Only the propositions need to be well-ordered. Relational Choice supplies this
  well-order by the countable result, so the
  [[vicinity-boolean-completeness-t-and-relational-choice-imply-actuality|Vicinity theorem]] gives Actuality here too.
* **Recording membership.** A join of singletons preserves each positive
  answer and rules out any object that must stay distinct from the generators.
  The [[modal-b-and-necessary-rigid-comprehension-imply-atomicity|transfer of Atomicity]]
  uses this once, at a new tuple. The
  [[necessary-boolean-completeness-and-rigid-power-imply-necessity-of-second-order-analysis|proof for analysis]]
  uses it on both parts of a partition, with distinctness conditional on a proposition.
* **Lifting a countable join.** Under necessary Distinctness at every type,
  [[c5-scalar-countable-joins|alternating differences of finite prefixes]]
  let countable joins at $t$ supply countable joins at all relational types.

For the limit of the first argument, compare [[extensions-of-the-two-stack-construction|the two-stack models]].
Even necessary Barcan together with necessary Modalized Relational Choice can coexist
with necessary failure of Transversal Choice.

## Atoms, rigidity and finiteness

* **Recognizing .3.** Under Self-Atomicity at $t$, .3 is equivalent to
  [[self-atomicity-t-and-self-atoms-are-atoms-t-imply-modal-dot-three|every propositional self-atom being an atom]].
  The [[modal-dot-three-implies-self-atoms-are-atoms-r|forward implication]] holds at all relational types
  without Self-Atomicity.
* **Testing equality.** A proposition deciding equality of each pair of current
  instances lets [[vicinity-and-finite-rigidity-imply-finite-inextensibility|Finite Rigidity bound an inextensible relation]]
  wherever that proposition holds. Vicinity and
  [[dot-three-and-finite-rigidity-imply-finite-inextensibility|.3]] supply a true proposition.
  [[atomic-localization-of-inextensible-relations|Atomicity]] lets the proof work one atom at a time.
* **Passing from weak to full conditions.** When 5-necessities are ND-necessary,
  [[finite-inextensibility-and-five-implies-nd-necessity-imply-finite-weak-inextensibility|an inextensible coextension]]
  transfers both a finiteness bound and a comprehension principle. In a different argument,
  [[relational-barcan-and-weakly-rigid-power-imply-necessary-weakly-rigid-power|coding tuples by relations]]
  explains why the proof for Weakly Rigid Power uses relational Barcan locally and
  the proof for Rigid Power uses it necessarily.

## Possibility and counting

* **Which truths can be lost?** [[irrecoverability-and-barcan-t-imply-necessary-irrecoverability|Irrecoverability]]
  first controls the propositions available at the starting point. The argument
  identifies where Barcan is needed to cover propositions available later.
* **Moving witnesses.** [[barcan-r-and-witnessed-possibility-r-imply-possibly-witnessed-possibility-r|Moving existentials out of possibility]]
  uses Barcan at the types of the requested names. In
  [[trees-for-simultaneous-witnessing|trees with separate branches for witnesses]],
  the distinction between individual and relational names matters.
* **Finding an infinite domain.** Under necessary Finite Rigidity,
  [[necessary-finite-rigidity-and-potential-infinity-t-imply-possible-infinity-t|order atoms by drops in the number of propositions]].
  Under Possibly Witnessed Possibility and Pure B, use a
  [[possibly-witnessed-possibility-and-pure-b-imply-axiom-of-infinity-t|pure description of the last alternation]]
  to prove infinity at the current point.

## Analysis

Compare the proof [[atomicity-r-and-countable-boolean-completeness-r-imply-necessity-of-analysis|through one propositional atom]]
with the proof [[necessary-boolean-completeness-and-rigid-power-imply-necessity-of-second-order-analysis|using Rigid Power]].
In each, look for the step from representing individual reals to representing
relations on the reals. Two [[full-boolean-valued|Boolean-valued examples]] keep the reals
and the complete algebra of propositions fixed while changing whether
[[sections-of-eventual-classes|eventual equality has a transversal]] or whether
[[bounded-reals-and-finite-positive-conditions|CH holds]].
