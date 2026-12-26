# Witness trees with group exits

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026.

In the [finite binary trees](ultraproduct-finite-binary-trees.html), keep the ordinary
vertices but add the same finite list of terminal sites below each leaf. The root can
still have just finitely many propositions in each factor. What changes is which
numbers can be realized at a later site.

## Entrances

There is one individual throughout. At a terminal site take a one-object action
with abelian loop group $G$. From any ordinary ancestor use arrows labelled by
$G/H$ for a subgroup $H$. Following the entrance by a loop adds its label modulo
$H$. Preceding it by an ordinary arrow leaves the label unchanged. These rules
are associative.

At each relational type choose independently an arbitrary whole tuple extension at
each ordinary descendant, including the source, and one $H$-fixed terminal entity
$B$ for each attached terminal below the source. Restrict to subtrees on ordinary
arrows. On entering at $g+H$, transport to $gB$. This is well defined by fixedness
and commutes with further loops. All the entrance rows together determine $B$,
since they read its extensions at every loop. In particular, the root sees one
scalar bit per coset when every union of cosets is available there.

For term closure the ordinary rows use the full tuple domains at their respective
vertices. At label zero interpret the term in the terminal model on the transported
parameters. Its value is $H$-fixed since the parameters are fixed and term formation
commutes with loops. This includes abstraction with **all** local arguments, even
those that cannot be transported into the terminal. The other labels read its
translates. Thus the usual section and substitution rules apply, and equivalent
matrices yield identical abstracts by comparison at every arrow and local tuple.
This gives C. Necessity tests every ordinary descendant and every terminal translate.

## Which tuples can be named?

Fix a finite list of instances
$$
\Diamond\exists\bar x\,P(\bar x)\ \longrightarrow\ \Diamond P(\bar c)
$$
for pure matrices and distinct matching names in each tuple. First fix the terminal
systems for this list, *before* looking for witnesses at ordinary sites.

**Periodic exits.** Use the terminal integer action of
[periodic sites](witness-tree-with-collapsed-periodic-leaves.html).
Each relation has some finite positive period for its entire sequence of extensions.
The common period of finitely many parameters also works for every term on them,
uniformly over fresh bound tuples. Choose a witness tuple for each listed matrix
realized there. Choose $k>0$ divisible by all periods of their entries, taking
$k=1$ if none are needed. With $H=k\mathbb Z$ every chosen tuple is available
at label zero.

**Hyperfinite and finite exits.** Use the [hyperfinite group](absorbing-entrance-hyperfinite-group.html)
obtained from the full actions of $\mathbb Z/j\mathbb Z$ by a nonprincipal
ultraproduct over positive integers $j$. Take $H=G$ here. For each listed matrix
realized at this site, the pure existential sentence holds in some finite cyclic
factor by Łoś's theorem. Attach one such factor too, with $H=\{0\}$. Every tuple at
these finite sites is now available at label zero. Choose witnesses for **all**
listed matrices realized in the finite sites, including any that were false in
the ultraproduct. This covers every terminal demand without lifting arbitrary
tuples into the hyperfinite site.

For each listed matrix realizable at an ordinary vertex of any finite height with
these attachments, choose a witnessing height and tuple. Equal remaining heights
give isomorphic rooted subtrees at every type by the domain recursion. Take
enough different branches at a common depth for all chosen ordinary and terminal
witnesses, and enough further height for the largest prescribed height. Descend
on each branch to the intended subtree or leaf. Prescribe the named relational
constants there by copying their entire witnessing profiles, using label zero at
terminal witnesses. These independent prescriptions extend to the root even
when different instances use the same name. The individual is unique. Every
possible antecedent in the resulting factor has now been covered.

## Propositional counts

At every ordinary vertex the scalar algebra is the powerset of a finite arrow set.
Indeed all unions of cosets are available, since in the periodic case they have
period $k$ and in the hyperfinite case there is just one coset. Thus Boolean
Completeness holds there and a standard numeral counts all propositions.
Every number at such a vertex is a standard numeral as a whole entity. The set
of successor iterates of zero is an admitted current inductive extension, and
conversely each iterate is a number. Transport takes each closed numeral to the
same numeral at its destination.

* The periodic terminal has infinitely many propositions, for example the tests
  for divisibility by distinct positive integers. It has unrestricted current
  extensions by constant rows. Its numbers are therefore standard too, all
  realized, and none counts the entire domain. This proves necessary Potential
  Infinity and Possible Infinity at the root.
* The hyperfinite terminal realizes every fixed standard numeral, since the
  $j$th finite factor has $2^j$ propositions. This gives Potential Infinity at
  the root. Each cyclic factor satisfies Boolean Completeness and has a finite
  count of all its propositions. It fails Potential Infinity, since the numeral
  for $2^j+1$ has no witness there or at any loop. These three sentences transfer
  to the hyperfinite site. Together with the ordinary and added finite sites this
  gives necessary Boolean Completeness and refutes both Possible Infinity and
  necessary Potential Infinity at the root.

Finally apply the [finite-list ultraproduct argument](ultraproduct-finite-binary-trees.html).
Each named instance holds on a cone, and every fixed count or completeness
assertion just proved holds in every corresponding factor. No standard bound
on the size of the root scalar domain is needed in the final model.
