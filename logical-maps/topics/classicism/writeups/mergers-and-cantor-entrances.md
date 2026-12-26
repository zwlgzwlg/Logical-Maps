# Finite diagrams with Cantor entrances

Two uses of Cantor space separate claims about atoms. Repeating the exits
to canonical models lets us enforce Possibility+ while controlling exactly
the atoms at the source. Repeating the entrances to a finite diagram lets us
give it a common return to a site satisfying Gallin Extensional Comprehension.

## Tables

At each relational type let $A_s$ be the product of the argument domains
already constructed at $s$, with the empty product a singleton. An
extension at $s$ is a subset of $A_s$. A full table at $s$ assigns to each
arrow out of $s$, including the identity, an extension at its target.
Transport reindexes tables by composition. Use the diagram
$$
 d:U\to L,\qquad a,b:L\to V,\qquad ad=bd=h,\qquad a\ne b,
$$
with just the indicated nonidentity arrows. Its full tables form
$$
 B_U=\mathcal P(A_U)\times\mathcal P(A_L)\times\mathcal P(A_V),\qquad
 B_L=\mathcal P(A_L)\times\mathcal P(A_V)^2,\qquad B_V=\mathcal P(A_V).
$$
Thus $d$ copies the $h$ entry into both the $a$ and $b$ entries.

Use current extensions for application, with partial applications obtained
by slicing each extension at the transported arguments. For abstraction put
at each arrow the extension of the body on the transported parameters and
all actual arguments at its target. Quantification uses the full local
domains. We check the extra coordinates and restrictions below. These
prescriptions commute with transport, by composition, and give the
conversion and substitution clauses. Equality predicates are available by
the same prescriptions with singleton extensions. Distinct relations
differ in extension along some arrow, so identity is literal equality,
necessity tests all arrows, and necessarily coextensive abstracts coincide.
These are the action-model checks for C. Order is extension inclusion on
all arrows.

Write $K=2^\omega$ and $C_K(D)$ for the locally constant maps to a discrete
set $D$. If $D$ has a bottom, the pointwise order on $C_K(D)$ has no
atoms. Around any nonbottom value there is a clopen cylinder of constancy.
Restrict to a proper nonempty subcylinder, setting all other values to bottom.

## Atoms of the finite tables

A singleton tuple at one finite arrow, with all other coordinates
bottom, is an atom. It is instantiated after transport only when
that arrow has been reached. Its transport there is a current-only
singleton since no nonidentity continuation fixes that arrow.
Thus such atoms are self-atoms. But the scalar singleton at $h$
splits at $L$ into the entries $a,b$, so it is not strong.
This applies to the bare diagram, as used in the
[cluster construction](cantor-cluster-with-finite-exits.html),
and to the finite coordinates in the following two products.

## The auxiliary cones

For clarity, the canonical cones used here and in
[Paired sites with canonical possibility cones](paired-sites-with-possibility-cones.html)
can be obtained as follows. Use local consistency, meaning that C refutes
no finite conjunction. Take a complete Henkin extension, with fresh
individual and higher-type names as needed. A fresh witness for an
existential sentence preserves consistency by generalization. Repeated
rounds in growing set-sized languages cover all new sentences. Use closed
terms modulo asserted identities at the resulting theory. Current truth is
membership, with the quantifier clause given by the witnesses.

For each $\neg\Box D$ in a theory $w$, take a new such theory extending
$$
 \{B:\Box B\in w\}\cup\{\neg D\}.
$$
Finite consistency follows from distribution and necessitation on theorems.
Iterate in a tree. Old terms transport to their classes in the enlarged
language, well-defined by necessity of identity. Boxed contents persist
necessarily by S4. The truth lemma now follows by substitution for terms,
the witnesses, and these successors. To check separation, put
$B=\forall\bar x(F[\bar x]\leftrightarrow G[\bar x])$. Logical Equivalence in C
identifies the abstracts of the H-equivalent formulas $B\land F[\bar x]$ and
$B\land G[\bar x]$. Under $\Box B$, substitute $B=\top$ and use conversion
to get $F=G$. This includes the nullary case. Hence distinct relations
differ on some tuple at some continuation. The construction can be made
for each required consistent instance by treating its variables as fresh
names. No completeness assumption on the extensions at a cone site is needed.

## Possibility+ and the merger

Give $U$ distinct individuals for the individual constants and infinitely
many additional individuals. Take one individual at $L,V$ with the unique
maps from $U$ and between those sites. For each consistent formula in the
signature and each tuple at $U$ satisfying the distinctness antecedent of
Possibility+, take a cone realizing the formula. This includes closed
formulas. At the entrance assign the displayed individuals and the
individuals named by occurring constants to their realizing values. These
prescriptions are compatible by distinctness. Extend arbitrarily to the
other individuals, interpreting any unused individual constants in that
cone accordingly. Index the cones by $i$ and write $w_i$ for their roots.

At every relational type take
$$
 D_U=B_U\times\prod_i C_K(D_{w_i}),\qquad D_L=B_L,\qquad D_V=B_V.
$$
For each $i$ and $k\in K$ attach a separate copy of cone $i$ at $U$, with
entrance given by evaluation at $k$ and the individual assignment above.
The finite arrows ignore all cone coordinates. Relational constants use
full finite tables and the constant sections of their cone interpretations.

For an abstract at $U$, its cone section at $k$ is the whole abstract at
$w_i$ on the projected parameters. This is locally constant, since finitely
many parameter projections are simultaneously constant near each $k$.
Partial application works in the same way. Thus terms commute with all the
entrances and their continuations. Distinct cone sections are separated by
an entrance followed, if needed, by a cone arrow. Every required formula
holds at its assigned entrance, proving Possibility+ for the signature.

The order at $U$ is the product order. By atomlessness of the section
factors every atom consists of a singleton tuple at a single finite arrow,
bottom elsewhere. It becomes bottom in all cones, so the finite table argument gives
selfhood at every relational type and failure of strength at $t$.

## A merger with a common return

Use the original merger with a singleton individual domain everywhere and
no auxiliary cones. Add a root $R$, entrances $i_k:R\to U$ for $k\in K$
and returns $r_s:s\to R$ for $s=U,L,V$, with
$r_U i_k=1_R$ and $r_t f=r_s$ for every diagram arrow $f:s\to t$. Take
all composites. Write $H_{s,k}$ for the entrance to $s$ via $i_k$.
At each relational type construct, in order,
$$
 D_R=\mathcal P(A_R)\times C_K(B_U),\qquad D_s=B_s\times D_R.
$$
The first step uses only the previously constructed argument domains.
Return is projection to $D_R$. The diagram arrows reindex the finite
tables and preserve this projection. Write $E_{s,k}(x)$ for the extension
at $s$ in the table $x(k)$ of a root entity $x$. Then $H_{s,k}x$ has
return $x$ and at each finite arrow $f:s\to t$ the entry $E_{t,k}(x)$.
These maps satisfy the equations. Interpret relational constants by top.

At $R$ fill the current extension of an abstract and all the $E_{s,k}$
by evaluating the body on the corresponding parameter images. The images
$H_{s,k}x$ are locally constant in $k$, including their return, so the
result is admitted. At a diagram site use the finite table and return the
whole abstract at $R$ on the returned parameters. This recursion first
computes the root case using only proper subterms. Slices use the same
order of construction. Transport respects these operations since
$fH_{s,k}=H_{t,k}$ and $r_sH_{s,k}=1_R$. Root values are separated by
current evaluation and entrances, and diagram values by finite rows or a
return followed by root separation.

For any current extension $E$ at $R$ take $Y$ with this extension and
$$
 E_{s,k}(Y)=\{\bar z:r_s\bar z\in E\}.
$$
These constant sections are admitted. Every path from $R$ to a diagram
site acts as an entrance and every path back acts identically. Along every
arrow the returned tuple is unchanged, taking $r_R=1_R$. Hence both
truth and falsity persist on all tuples at all reachable sites. This is
Gallin Extensional Comprehension at $R$.

The displayed orders are product orders since all entries are tested by
arrows and all further transports preserve inclusion. At $R$ the atoms
are current-only singletons. At diagram sites they are finite-row
singletons with bottom return or bottom finite tables with a root atom
as return. A root atom travels to a bottom finite table with that atom
as return, so it is instantiated only at $R$. The same holds for a
return-supported atom in the diagram. A finite-row singleton with bottom
return becomes bottom upon returning and satisfies selfhood within the
diagram as above. This proves necessary selfhood at all relational types.
At the accessible site $U$ the scalar atom on $h$ with bottom return
still splits into $a,b$ at $L$, refuting necessary strength at type $t$.
