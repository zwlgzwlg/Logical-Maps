# Priority cuts with two kinds of return

Work in ZFC. A return can restore arbitrary bounded observations at the starting site. Whether it can also restore a marked point **at the other end** separates three necessity operators. A separate priority index controls the size of weakly inextensible relations. The same arguments apply without any extra coordinate, with syntactic data, with finite terminals and with an exit carrying infinitely many unpaired individuals.

## Sites and priorities

Compose in travel order. Take $W=\omega_1$ and two copies $V,U$ of $\omega_1$ with one extra point $s$ apiece. In each site $A$, for $0<\alpha<\omega_1$, the projection $e^A_\alpha$ fixes ordinals below $\alpha$ and the extra point if present, and sends other ordinals to $0$. Use identities, the projections and all composites with the following generators.

* For $A=V,U$ take the inclusion $i_A:W\to A$ and $g^A_\alpha:A\to W$ acting like $e^A_\alpha$ on ordinals and sending $s$ to $\alpha$.
* For $V$ alone take $h_\alpha:W\to V$ fixing ordinals below $\alpha$, sending $\alpha$ to $s$ and larger ordinals to $0$.

Thus $i_Ag^A_\alpha=e^W_\alpha$ in both cases, but only $V$ has the second return $g^V_\alpha h_\alpha=e^V_\alpha$. No map into $U$ from outside hits its extra point. Every map fixes $0$ and any other point has at most one preimage. In particular a self-map fixing the range of $e^A_\alpha$ also satisfies $f e^A_\alpha=e^A_\alpha$.

An arrow out of $W$ injective on $[0,\gamma)$ for a nonzero countable limit $\gamma$ fixes that prefix pointwise. Otherwise consider the first generator of index $\delta<\gamma$. Earlier generators fix the prefix. The new one collapses $\delta$ to $0$, or, for $h_\delta$, collapses $\delta+1$ to $0$.

Independently attach to each arrow the unit grade $\infty$ or a grade $H_{j,n}$ of priority $0<j<\omega_1$ and column $n\in\mathbb N$. A product retains the first grade of least priority, counting the unit as larger than all ordinary priorities. This is associative. Suppress unit grades in the notation.

## Objects and interpretation

Use the same nonempty individual set at the three sites with identity transports. In addition to its table each relational object carries the chosen extra data, unchanged by every arrow. These data are empty, whole denotations in fixed interpretations of C, or terms modulo provable identity as specified below. Individuals have fixed projections into these interpretations. The interpretations of names agree with the projections and each relational name has full ordinary tables.

At type $\bar\sigma t$ an ordinary table at $A$ assigns to each $(f:A\to B,r)$ a subset of the argument product at $B$, using the singleton empty product for propositions. Require one countable bound $c>0$ with
$$
 P(f,r)=P(e_c^A f,r),\qquad
 P(f,H_{j,n})=P(f,\infty)\quad(j>c).
$$
This also works with every larger bound. Identify tables agreeing at all unit grades and, for each $j$, at cofinitely many columns **simultaneously for all function coordinates and all tuples**. Require equality of the extra data as well. Read current extensions at the identity. Every current extension is available by choosing a constant row per target and any extra data of the right type.

The term check uses the same leftmost minimum as [least-priority tables](homogeneous-priority-tables.html), with cofiniteness in place of the ultrafilter. We give the details for the extra function coordinate.

1. Shift a raw table by prepending the given arrow and grade. It remains bounded. Indeed $e_c^A f$ has countable range and is fixed by sufficiently high projections on the target. A sufficiently high following grade leaves an initial nonunit grade unchanged, and with initial unit the original priority bound works. Reassociation is literal on raw tables.
2. Unit shifts respect classes. At a fixed priority $j$ equivalent representatives have equal shifted classes for cofinitely many initial columns, uniformly in $f$. At the same or higher subsequent priorities the initial column wins. Below $j$ the original cofinite agreements apply separately at each lower priority. This is why one can use a finite tuple of parameters even though an isolated column need not act on classes.
3. At each entry use the classes of the shifted parameters and the current rules at the target. Application takes the operator row sliced at the operand. Abstraction gives the body extension for **all** target arguments. Quantifiers range over the whole target sort, and identity compares whole objects, also distinguished by current singletons. The rule for any term gives a bounded table by the common bound for its finitely many parameters. The same cofinite comparisons work for the whole extension of an abstraction and for a quantifier since they ensure equality of parameter classes before the argument varies. The extra data evaluate the term on projected parameters in their own interpretations, including the full binders there.

Induction now gives the shift law by reassociation, using step 2 when changing raw representatives. This proves substitution under binders. The application and abstraction clauses give conversion at each entry, including for partially applied relations. The classical current rules and these checks give H. An H-equivalence holds on all shifted assignments and all bound tuples. It gives identical abstract tables, and equal extra denotations by C, so Logical Equivalence holds. In a syntactic coordinate these checks are the substitution and identity laws in C itself.

Thus a box requires all unit entries, cofinite truth at each priority uniformly over function coordinates, and equality to top in the extra data. Relational entailment compares whole rows by the same convention and requires entailment in the extra data. In particular a closed formula true at all three sites and denoting top in every extra coordinate holds necessarily. These tests do not require onto projections.

## One omission test at every site

Current Frege finiteness is external finiteness. Zero and successor count by deletion, and current fullness puts the ordinary numeral values in an available inductive extension. This applies also to the empty argument tuple.

If $F$ has infinitely many current members at $A$, choose distinct such tuples $u_n$. Take $\alpha$ above bounds for $F$ and all these tuples, then $\gamma>\beta>\alpha$. Make $X$ full including the extra data, except at
$$
 (f:A\to A,H_{\beta,n})\quad\text{with}\quad
 e_\gamma^A f=e_\gamma^A,
$$
where it omits $u_n$. The rule has bound $\gamma$ by idempotence. It defeats inclusion of $F$ at $(1_A,H_{\beta,n})$ in every column.

For any fixed raw tuple $v$, a hit of the omission means its shift at that entry equals $u_n$ as a class. Apply a further shift $(e_\alpha^A,H_{\alpha,m})$. For cofinitely many $m$ this equality of classes survives and the shift of $u_n$ is $u_n$ itself. But the composite is exactly $(e_\alpha^A,H_{\alpha,m})$, independently of $n$ and $f$, by the preimage observation above. Two hits would therefore give equal omitted tuples by taking $m$ good for both. So every fixed tuple passes necessarily. This proves Finite Weak Inextensibility, hence Finite Inextensibility and Finite Weak Rigidity, at all three sites.

It also refutes BF at type $t$ locally, hence necessary relational BF. There are infinitely many propositions already from separate priority rows. Apply the test to the universal property of propositions.

## Splitting rows and a missing join

Any nonzero ordinary table splits. Some priority has infinitely many columns with an occupied entry, using repetition above the cutoff for a nonempty unit entry. Divide these columns into two infinite parts. Restriction to either part at that priority alone, with bottom extra data, gives disjoint nonzero subobjects. The new bound can exceed that priority.

For a countable family of propositions without a join, partition the columns at one priority into infinite blocks. Each proposition is full at its block for every $f$, empty elsewhere, and has bottom extra data. The family and its injection to the corresponding Frege numerals at $t$ exist by current fullness. Every upper bound is full for all $f$ at cofinitely many columns of each block. Delete the least such column of each block. This still bounds each separate proposition but strictly lowers the bound, since infinitely many columns were removed. This proves failure of Countable Boolean Completeness at $t$.

## Two modal separations at W

Use the [hat identities](../index.html#background/varieties). In particular $\Box_{\ne}p$ requires a true $q$ with $\Box(\Diamond q\to p)$, and two hats replace that inner diamond by $\Diamond_{\ne}$. Two-hat necessity implies 5-necessity. All arguments about shifted terms at a priority apply uniformly in the function coordinate outside the finite exceptional set in the shift law.

**Two observations suffice for two hats.** Suppose $p$ holds at the identity of $W$ and at $i_V$. Choose a countable limit $\gamma$ above its bound. Let $a$ have bottom extra data and test that the target is $W$ or $V$, the map fixes $[0,\gamma)$, and the priority is at least $\gamma$. This is bounded and true. Wherever $\Diamond a$ holds the map is injective on the prefix and the priority is still at least $\gamma$. For targets $W,V$ the prefix lemma and the bound for $p$ then give the corresponding one of its two true entries. This covers $\Diamond_{\ne}a$ there as well.

At target $U$ use a fresh true $v$ with bottom extra data testing that a map out of $U$ ends in $U$ and takes $s$ to $s$. This test is bounded since projections fix $s$. Wherever $\Diamond v$ holds the target is still $U$, since the mark cannot be regained after leaving. There the transported $a$ is false. Thus $\Box(\Diamond v\to\neg a)$, so $\Diamond_{\ne}a$ fails at $U$. The auxiliary checks use $\Diamond\bot=\Diamond_{\ne}\bot=\bot$. Hence $a$ witnesses two-hat necessity of $p$.

**Every truth is 5-necessary.** Fix any S5 operator $D$ and put $D^*b=\neg D\neg b$. It satisfies N, K and B necessarily, so it passes necessary implications and $b\to DD^*b$. Let $m$ mean the target is marked ($V$ or $U$), with top extra data. At $i_V$ take $b$ with bottom extra data testing that a map out of $V$ ends in $V$ and sends $s$ to $s$. After any move to $W$ this $b$ is false both at the identity and at $i_V$, since its tracked point is now an ordinal. The two-observation result applied to $\neg b$ gives $D\neg b$ there for the transported S5 operator. Consequently $\Box(D^*b\to m)$ holds at $V$, with the auxiliary implications automatic. B on $b$ and K give $Dm$ at $i_V$. Back at $W$, B on $\neg m$ gives $D\neg Dm$. For any current truth $p$ the disjunction $Dm\lor p$ therefore holds both here and at $i_V$. By the two-observation result $D(Dm\lor p)$ holds, whence $Dp$ by N and K.

**The converses fail at different inclusions.** The truth $\neg m$ is not two-hat necessary. For any true $q$ at $W$ and true $r$ at $V$ choose $\alpha$ above both bounds. Then $q$ holds after $i_V g^V_\alpha$ and $r$ after $g^V_\alpha h_\alpha$. Thus at $i_V$ no $r$ witnesses $\Box_{\ne}\neg q$, and $\Diamond_{\ne}q$ holds there although $\neg m$ fails. On the other hand the proposition with top extra data true exactly at targets $W,V$ is two-hat necessary by the first result. It is false at $i_U$, where any original truth is possible by the return $g^U_\alpha$ for sufficiently large $\alpha$. Hence it is not ND-necessary.

## Choices of extra data

**Signature terms.** For a fixed set-sized $\Sigma$, adjoin infinitely many spare individual names. Use closed terms modulo provable identity in C of this enlarged language. The individuals are the individual terms, simply the distinct name tokens. Give each signature name its own syntactic coordinate. Interpret operations there by term formation and abstraction by substitution of closed parameter representatives under the binder. Substitution of identicals and the abstraction laws in C make the result independent of representatives. This is an extra equality test only. The construction never interprets a current quantifier by ranging over closed terms in place of its full ordinary domain.

Unprovable closed identities remain unprovable on adjoining names by fresh-variable generalization. Thus Distinctness holds for the signature. For a consistent $P(\bar x)$ in Possibility+ take any assignment satisfying its guard. Its substituted names are distinct and absent from $P$, so a proof that $\neg P$ at those names equals top would refute the original formula by generalization. This also handles the empty tuple. The extra coordinate therefore prevents necessity of that negation. The pure schemas follow by the same conservativity argument.

**Cantor families.** Keep the name tokens and add two more individuals $a,b$, both projected to one spare token. At each relational type use all locally constant maps from Cantor space to the discrete syntactic coordinate above, with pointwise operations and constant interpretations of names. Only finitely many parameters enter each expression, so its value is locally constant even for an abstraction. The constant term values still give signature Distinctness. Every nonzero auxiliary part splits by cutting a cylinder on which it is constant and nonzero into two nonempty cylinders. Combined with the splitting of ordinary rows this gives Atomlessness at each site. The pure formula saying that two displayed individuals differ and a propositional atom exists is consistent in a full two-individual one-world model. At $a,b$ it is false on every ordinary row and provably bottom in the extra data by coalescence. This refutes pure Possibility+.

**No extra data.** Take one individual, as also in the last two settings, with all individual names denoting it and relation names top. Finite Weak Inextensibility, Atomlessness and the Axiom of Infinity at $t$ are now necessary, since they hold at all sites. In particular no self-atom is possible, since a possible instance would have to be an atom at an occupied entry. There cannot even possibly be two individuals. The second successor of zero at $e$ is a number with no possible instance, so Potential Infinity fails too.

## Finite terminals

Add countably many independent full one-world interpretations with one individual. Each type is finite in each terminal. Thus Finite Weak Inextensibility remains necessary. Arithmetic Necessitism holds since each boxed Peano antecedent fails. The terminal number property is nonempty, finite and successor-closed, so successor cannot be injective while missing zero. Potential Infinity at $t$ fails at every terminal since the third successor of zero is a number there and three distinct propositions are impossible. This defeats its necessity. The only propositional atoms at the ordinary sites are single terminal bits with empty ordinary part. Each is a self-atom since its supporting terminal has precisely two propositions.

For [Mathematical Possibilism](../index.html#principle/forcing-possibilism) use the [singleton bound](paired-stages-with-zero-arrows.html). At type $(eet)(et)t$ take the finite set of uniform Boolean tables on the two current bits of order and field on the sole individual. Each uses that rule at every ordinary entry and every terminal. Such tables are admitted and so is the property listing them. Zero and successor preserve this form since well-orderhood and the initial segment operations use only the two bits and both subsets of the singleton are available. For limits, a rigid family of these tables is the finite union of the haecceities of its current members. Persistence gives one inclusion, weak inextensibility applied to this union the other. Thus its limit again uses one uniform table. This bounds the current inexact ordinal benchmark by a finite set.

Any infinite current carrier contains a countably infinite subset above that benchmark. Every strictly smaller subset is finite. Its power can be coded on a finite subfield of the countable subset by assigning a code to every extension and using current fullness for the graph on all presentations. Thus the countable subset is power-closed and the original carrier fails revised smallness. Every qualifying complete Boolean algebra is finite. With $k$ atoms it is represented by the interval below the proposition supported on $k$ terminals with empty ordinary part. This is exactly the powerset of those terminals, and current fullness supplies the isomorphism graph.

## Paired and unpaired exit

Use the whole denotations of [paired and unpaired priorities](paired-and-unpaired-priorities.html), mapping the individual to the fixed unpaired point. At this exit every instance of Finite Weak Rigidity holds necessarily by the common pin and priority arguments in §§4–5 there, since true closed sentences have constant profiles. The same instances hold on all ordinary sites by the omission test, hence are necessary at $W$. But the exit has an infinite inextensible property of **individuals** by §3 there. Its failure of Finite Inextensibility defeats necessity at $W$, even though the ordinary individual domain is a singleton.
