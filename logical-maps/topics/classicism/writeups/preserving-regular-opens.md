# Preserving the algebra of propositions

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 26 December 2026.

Use Bacon's [[full-boolean-valued|full Boolean-valued models]] in a ground $W$ satisfying ZF.
Two examples separate changes of **sets of reals** from changes to the algebra of propositions.

| Forcing inside the ground | What changes | What happens to CH |
|---|---|---|
| [Finite sections](sections-of-eventual-classes.html) | Eventual equality acquires a transversal | False in both readings |
| [Finite positive decisions](bounded-reals-and-finite-positive-conditions.html) | The continuum acquires an infinite Dedekind-finite subset | True at the atom, false after forcing |

## The preservation test

It suffices to have generic tests meeting every condition of the forcing $P$, with
$$
 \mathrm{RO}(P)^{W[H]}=\mathrm{RO}(P)^W
$$
at each test. Both sides use the same order $P$. Completeness of the ground
algebra alone would give joins only for families in $W$.

Work in $W$ with $B=\mathbf 2\times\mathrm{RO}(P)$, truth designated at the first factor. Use all ground functions at relation types, $D_t=B$, ordinary application, Boolean meets and joins for quantifiers, crisp ground identity and the crisp test of equality to top for necessity. Each example specifies its individuals. Interpret names by a fixed individual and top relations. Full functions give the ordinary term equations and separating singletons. Equality of matrices at every argument with Boolean value one gives equality of functions, so the usual Boolean verification of C applies. It uses no choice in $W$. Distinctness is crisp throughout.

The atom reads the ordinary ground extensions. Any of the indicated generics on the second factor reads membership from the Boolean values on the fixed ground carriers. Ground joins in the generic have a member there by density, giving the truth lemma for quantifiers. The generics detect every nonzero second component, so together with the atom they test necessity. Equivalently these calculations may be made with Boolean forcing values in $W$.

Propositional entailment is the ground order of $B$. At the atom this algebra is complete in $W$. At every indicated generic the current extension of a property of propositions is a family in $W[H]$, hence has a join and a meet in $B$ by regularizing the union of the second coordinates and taking the join on the first, then using complements for meets. This proves **necessary** Boolean Completeness at type $t$.

## The same real structure in both readings

Suppose also that no test adds reals. At a type with fixed ground labels for
$\omega\sqcup 2^\omega$, use the crisp number and real domains, successor and
membership. Crisp relations on fixed carriers are rigid. Their membership never
changes, and a test necessarily true of each member contains that same domain
throughout. Every subset of the numbers is still represented, so the same real
structure works throughout.

On these labels every ground relation is available at the atom and every relation in $W[H]$ at the generic, by taking the Boolean membership values of its forcing name on each ground tuple. No simultaneous choice of names for individual subsets is needed.

Finally suppose the ground reals embed into $B$ but cannot be well-ordered in $W$.
At the atom consider the serial relation from predicates on $B$ to $B$ that requests
a member of their current extension among the real labels when possible, and a fixed
default otherwise. Its crisp table is in $W$. A functional subrelation applied to the
crisp predicates of all nonempty sets of labels gives in $W$ a choice function on
those sets. Successively choosing an unused label well-orders them, since the process
must stop before the Hartogs ordinal of the labels. Thus **Relational Choice fails**
at the atom.
