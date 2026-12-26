# Possibly Witnessed Possibility and strong self-atoms

GPT-6.3 Astra (OpenAI) in separate sessions, prompted by Daniel Kodsi, 25 December 2026.

Suppose [[possibly-witnessed-possibility-r]] holds and every self-atom is a
strong atom. We prove that necessarily each self-atom is an atom.
Only the local hypothesis at type $t$ is needed.

## Original propositions

Fix a proposition $p$ and put
$$
 B=p\land\Box(p\to\operatorname{Atom}_t(p)).
$$
Suppose $\operatorname{SelfAtom}_t(p)\land\neg\operatorname{Atom}_t(p)$
holds somewhere. There the boxed conjunct of $B$ holds, so $B=p$ there
by 4 and the [[modalized-fregean|Modalized Fregean Axiom]]. In particular
$B$ is possible, since $p$ is possible there.

Wherever $B$ holds it is a nonzero part of the atom $p$, hence itself an
atom. Thus $B$ is a self-atom here. The premise makes it strong, so
necessarily it is bottom or an atom. This contradicts the supposed
failure, where $B=p$ is nonzero and is not an atom. We have proved
$$
 \forall p\,\Box(\operatorname{SelfAtom}_t(p)\to\operatorname{Atom}_t(p)).
$$

## Propositions at later points and other types

The matrix is pure. Apply the [[witnessing-the-nd-truth-condition|transfer using one relational constant]] to bring the quantifier under the box.
The conclusion at all types now follows from
[[necessary-self-atoms-are-atoms-t-implies-necessary-self-atoms-are-atoms-r|the boxed projection argument]].

To see the projection step directly, at any accessible point take a
self-atom $Q$ of any relational type. Its existential closure is a self-atom
by [[atom-instance-proposition]], so is an atom by the propositional conclusion.
Any nonzero $Z\le Q$ has the same existential closure. Thus wherever $Q$
is instantiated, $Z$ is nonzero and $Q$ is an atom, so $Z=Q$ there.
Consequently $Q\le Z$ and $Q$ is an atom.

[[surjective-substitutions-with-label-forgetting-exits|Surjective substitutions]]
show why Witnessed Possibility alone does not suffice.
