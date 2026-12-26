# Universal Henkin coordinates with paired and unpaired individuals

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026.

In ZFC, for every fixed set-sized signature, Possibility+ for that
signature and local Finite Weak Rigidity hold together with failure
of Finite Inextensibility. We use the individual maps of
[the ordinary priority model on paired and unpaired individuals](paired-and-unpaired-priorities.html)
and the family of models from
[the Henkin exits for homogeneous tables](homogeneous-priority-tables-with-maximalist-exits.html).

## The additional coordinates

Take a set $D$ containing infinitely many disjoint pairs and infinitely
many unpaired individuals $E$, with $s\in E$. Make $E$ large enough to
assign distinct representatives to all individual names. Write $x\sim y$
for distinct mates. Use all maps $h:D\to D$ fixing $s$ with
$h(x)\sim h(y)\Rightarrow x\sim y$. Their monoid is $M$. The arguments
of the paired and unpaired construction use only the availability of
fresh points outside finite sets, so apply at this cardinality.

Name each remaining individual by a fresh constant. As in that construction,
for each consistent request
$P(\bar x)$ of Possibility+ and each eligible tuple $\bar d$ take a
Henkin evaluation $j$ satisfying $P$ with the names of $\bar d$
substituted. Indeed these names are distinct and absent from $P$, so
a refutation would generalize to one of $P$. The empty tuple is allowed.
Existential witnesses and completion with fresh names give the ordinary
term model modulo identity. Write $B_{j,\tau}$ for the resulting
type domains and $\rho_j(d)$ for the interpretation of the name of $d$.

In Sections 1–2 of *Paired and unpaired priorities* replace each raw
extension at $(w,h)$ by a pair consisting of that extension and a vector
in $\prod_j B_{j,\tau}$, for the same relational type $\tau$. Keep the
same rules on the **whole pair**. In particular one finite set of inputs
to $h$ determines the entries at all priority words $w$. Priority shifts
prefix the word and ordinary shifts precompose the map. Keep the same
cutoff, entrance and return equations. Equality requires one broad tree
of agreement for all $h$, retaining all returns and cofinitely many
entrances at each priority. Truth reads the extension at the empty word
and identity map.

At row $(w,h)$ an individual $d$ has local image $h(d)$ and coordinate
$\rho_j(h(d))$. Thus one pin $\{d\}$ works at all coordinates.
Interpret individual names by their assigned representatives and each
relational constant by full ordinary rows with constant vector of its
Henkin denotations. Treat signature constants as parameters in term
evaluation, so an individual name shifts just as its assigned individual
does.

## Interpretation

Use the ordinary current clause on the shifted classes for the first
entry. For coordinate $j$ evaluate the term in $j$ with the projected
parameters, including any constants treated as parameters. In particular
an abstraction there is the entire old abstraction on the old domains.
The finitely many parameter pins and cutoffs suffice jointly for both
entries. Agreement of the shifted parameters on one broad tree gives
equality there for all bound arguments simultaneously. The priority
equations persist by applying the same evaluation to identical
residuals. Shifting commutes with the computation by prefixing and
precomposition, including the individual formula $\rho_j(h(d))$.
Hence substitution and conversion hold as before, and separately by
the Henkin equations. Arbitrary ordinary current extensions remain
available by constant rows with fixed vectors. Logical Equivalence
holds by evaluation on all local tuples and by the same rule in
each Henkin interpretation. In an H-proof one may replace the finitely
many nonlogical names uniformly by fresh variables. This justifies
evaluation at the shifted values even for names of moving individuals.
This verifies C.

At the initial row a requested formula is true in its designated
coordinate. Its negation therefore cannot equal top, so it is possible
as required. No uniformity of the witnesses at later rows is needed.

## The two finite bounds

Take the property $F$ with constant extension $E$ and with the empty
property $\lambda x^e.\bot$ at every coordinate. If a tester necessarily
accepts each member of $E$, choose an unpaired $x\ne s$ off its pin.
On one broad tree the tester accepts $h(x)$ for every $h$. Change
just $h(x)$ to any desired unpaired point. The map is still allowed
and the tester row has not changed. This proves ordinary inclusion
on that tree. Coordinate inclusion holds because $F$ there is bottom.
This proves weak inextensibility. Every ordinary residual of $F$ is
$F$ itself. In every Henkin coordinate weak inextensibility of the
empty property has value **top**, since the assertion is a theorem
of C and may be necessitated. Hence the weak inextensibility sentence
for $F$ equals top in every entry, proving inextensibility. The field
is infinite by the finite counting argument with unrestricted current
extensions.

For Finite Weak Rigidity, use Sections 4–5 of *Paired and unpaired
priorities*. Give both omission testers **top** coordinates everywhere.
They obey every raw equation, and a necessary acceptance test now adds
only tautological coordinate conditions. Explicitly, if $S$ is a pin of
a weakly rigid relation, closed under mates and containing $s$, all its
current members are fixed by maps fixing $S$. The paired deletion test
still works because $d_b h=h$ whenever the image of $h$ misses $b$,
where $d_b$ changes just $b$ to $s$. This equation fixes the whole
transported tuple, including its coordinates. Moving an unpaired input
to a fresh paired output and then back proves the same deletion law
off $S$ for unpaired inputs. Deleting the finitely many extra pins of
a tuple thus gives representatives pinned by $S$.

For an infinite current field the priority diagonal of Section 5 now
applies verbatim to those representatives. The choice of omitted
tuples uses only equality of classes, the mandatory return after an
entrance and eventual agreement at that entrance. All three hold for
the enlarged entries. The tester deletes one tuple in column $n$ on
the exposed frame when $h$ fixes $S$. Each fixed member passes on a
broad tree, including its top coordinate tests, whereas inclusion fails
at every initial entrance of the chosen priority at the identity map.
Thus every weakly rigid field is finite at the evaluation point. No
boxed finite bound is asserted.
