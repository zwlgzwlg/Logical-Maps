# Intensional selection at free and split entrances

All three implications have countermodels. The first construction combines a single-site substitution model with a Stone alphabet. The second uses a split entrance to distinguish actual from necessary selection without losing representation of operations.

## Action conventions

Use the action semantics of *Classicism*, Appendices D–E. Write $hf$ for first following $f$, then $h$. At a site $v$, a relation $R$ of type $\sigma_1\cdots\sigma_n t$ has a table $R(f)$ of extensions on the target domains, indexed by arrows out of $v$. For propositions the tuples are empty tuples. Transport is
$$
(T_fR)(h)=R(hf).
$$
Actual extension is the identity entry; identity of entities is literal identity of tables. Application sections a table at the transported argument. In particular, equality of the resulting entities requires agreement at every arrow, not just at the identity.

For abstraction the entry at $f$ is computed in the target with the parameters transported by $f$, allowing the bound arguments to range over the entire target domains. We check below that the specified tables are closed under this interpretation. Necessity tests all outgoing arrows, including the identity. Accordingly, relational entailment is inclusion of extensions at every arrow.

## A recurrent site with a Stone alphabet

Choose an infinite individual set $I$ large enough to interpret the individual names distinctly. Put
$$
K=2^{|\mathcal P(I^2)\times\mathcal P(I)|}
$$
and choose an infinite strong limit cardinal $\mu>K$, for example by taking the supremum of an increasing countable sequence of successive power-set cardinalities starting above $K$. Let $L$ be the Boolean product of representatives of all nontrivial complete Boolean algebras of cardinality below $\mu$, and let $S$ be its Stone space.

There is one site. Its monoid has generators an involution $s$, a letter $a$, the distinct letters $z\in S$, and free letters $b_{j,d}$, where $d:I\to I$ is arbitrary and $j$ ranges over a set indexing all eligible pure-formula and matching-name instances. Include an extra free letter if necessary. The only relations are
$$
s^2=1,\qquad sa=a.
$$
The individual action of $b_{j,d}$ is $d$; all other generators act identically on individuals. The units are $U=\{1,s\}$. Normal forms are words of nonunit letters with intervening and end units, deleting a unit immediately to the left of $a$. In particular, the left cones $Mb$ of distinct free letters are disjoint, and $h\mapsto hb$ is injective.

Recursively admit precisely the relational tables satisfying

1. $R(um)=T_u[R(m)]$ for $u\in U$, acting componentwise on tuples;
2. for each $m$, the map $z\mapsto (R(hzm))_{h\in M}$ is locally constant on $S$.

The second condition concerns the whole transported table, not merely its current extension. Both conditions survive right translation. The individual action also has locally constant transports along $zm$. For abstraction, at $um$ the transported parameters are obtained from those at $m$ by the bijections $T_u$. These preserve satisfaction with correspondingly transformed assignments: in the modal clause right multiplication by a unit permutes the arrows, and in the quantifier clause the entire argument domains are permuted. This gives the first condition. Near any given $z$, the finitely many parameter transports at $zm$ are simultaneously constant as entities, hence so are all their further transports. The abstraction therefore satisfies the second condition, including when its body quantifies over higher types. The same checks give application and the logical operations. This establishes closure with the indicated literal identities.

Every external current extension $V$ is admitted: put $T_u[V]$ at the units and the empty extension elsewhere. No product containing a Stone letter is a unit. This observation applies at every type, including to arbitrary graphs.

### Matching constants

The domains and the interpretation of pure formulas are determined before assigning nonlogical names. For each indexed instance $j$ for which $\forall\bar x\,P$ fails, choose a falsifying tuple. Choose $d$ taking the distinct individual names in that instance to the prescribed individual entries. At the free letter $b=b_{j,d}$ prescribe the transport of each displayed relational name $c$ to be its corresponding tuple entry $A$, by setting
$$
c(hb)=A(h)\quad(h\in M).
$$
Make these prescriptions simultaneously, using empty entries outside the prescribed cones for each name. They are compatible by normal forms and satisfy unit equivariance. For local constancy, if $m$ already lies in a prescribed cone, the required condition is that of the prescribed entity. Otherwise no $hzm$ can enter such a cone: the Stone letter separates the prefix from the right end. Thus these are admitted interpretations. Distinctness of the displayed names ensures that no conflicting entry is required.

Every false universal instance now has a matching counterexample at an arrow. Conversely, a true universal pure formula holds of the transported names at every arrow, since there is just one site. This proves the full stated Logical Necessity schema, including the empty tuple.

### Infinity and the Boolean intervals

All subsets and graphs on the individuals are available currently. The current predicate of the standard Frege numerals is admitted and inductive, and the usual finite counting induction shows that none counts $I$. Thus Infinity holds, and holds necessarily because it is pure and there is just one site.

For the ordinal benchmark use the uniform-table argument of *Signature Possibility+ and Mathematical Possibilism without Transversal*. At $\rho=(eet)(et)t$ let $Z$ consist of the tables given at every arrow by one and the same truth function of the current order and field extensions on $I$. There are at most $K$ of these, each fixed by every transport. The current test for $Z$ is admitted.

Zero and successor preserve this test: actual well-orderhood uses all subsets of the field, and restriction below a point computes the initial-segment extensions from the current order and field alone. For the limit step let a rigid family have current extension $V\subseteq Z$. The tester with extension $V$ at every arrow is admitted by fixedness of its members. Every current member necessarily satisfies it, so inextensibility bounds every transported family extension by $V$; persistence gives the reverse inclusion. The limit consequently uses the same extensional test at every arrow. Induction under the three ordinal constructors bounds the actual inexact ordinal collection $H$ by $K$. This argument does not identify arbitrary coextensive order entities.

If a carrier has external size at least $\mu$, take a subcollection $Y$ of size $\mu$. All comparison graphs are admitted, so $H<Y$, and any internally smaller $A\subseteq Y$ has external size below $\mu$. Choose $2^{|A|}<\mu$ distinct codes in $Y$ for its subsets. The membership graph and the assignment of each subproperty to the code of its current extension are admitted. This codes nonrigid subproperties too, identifying their codes exactly for coextensive extensions. Hence $Y$ is power-closed. Every small CBA therefore has size below $\mu$ and, since every subset is admitted, is externally complete.

The propositions supported on words $uz$ with $u\in U$ and $z\in S$ form a principal interval isomorphic to $L$. Indeed unit equivariance forces agreement on $z$ and $sz$, and local constancy forces the selected set of letters to be clopen. Conversely every such clopen gives an admitted table: in the local constancy test a word $hzm$ can have the indicated form only for $m=1$ and $h$ a unit. The interval order is inclusion. Cutting down to the unit of the appropriate product factor gives the required interval for each nontrivial small algebra; bottom handles the trivial algebra. The isomorphism graph is admitted by the current-extension observation. This proves forcing-possibilism at all carrier types.

### The fixed entrance

For a free letter $b$ let $p$ be the proposition supported on $Ub$. It is admitted, and $T_sp$ is distinct, supported on $Ubs$. The property of propositions with constant extension $\{p,T_sp\}$ at every arrow is admitted and necessarily instantiated. At $a$ every transported property is fixed by $T_s$, since $sa=a$. Its current extension must therefore be invariant under the interchange of the two propositions. No subproperty can have a singleton extension there. This refutes Intensional Choice and, by reflexivity, its necessitation.

## A split entrance with pair-indexed returns

Let $D$ be a countably infinite set of atoms. Use sites $r,w$, an arrow $a:r\to w$, and arrows $b_i:w\to r$ for $i\in[D]^2$, subject only to $b_i a=1_r$. Thus the outgoing arrows at $r$ are $1_r,a$; those at $w$ are $1_w,b_i,ab_i$. Composition is word composition with the indicated cancellations. Both individual domains are $D$, with identity transports.

The full permutation group of $D$ acts on the category by permuting indices. Recursively admit all tables of finite support under the simultaneous action on arrows and argument tuples:
$$
(\pi R)(f)=\pi[R(\pi^{-1}f)].
$$
Here finite support means invariance under the pointwise stabilizer of some finite subset of $D$. This is not a requirement that every table be invariant under the entire group. Transport preserves admissibility since $\pi T_fR=T_{\pi f}(\pi R)$ and each arrow has finite support. Abstraction is supported by the union of its parameter supports: permutations carry the entire target domains bijectively to themselves, preserve composition, and reindex all arrows in the modal clause. This verifies closure also for higher quantification. Any finitely supported current extension is available by filling other entries with empty extensions. Interpret individual names by a fixed atom and relational names by top at $r$, with their indicated transports.

At $r$, a necessarily instantiated property has a witness at each of its two arrows. Put the respective singleton extensions at those arrows. The resulting table is supported by the union of the two witness supports and gives Intensional Choice at every type.

For Plenitude, let the current extension of $U$ be the graph of a total function $q$ from the $r$-domain of $\sigma$ to that of a relational type $\tau$. This function is finitely supported by uniqueness. Define the operation table $X$ by prescribing its sections at $1_r$ and $a$:
$$
X(1_r)_x=q(x)(1_r),\qquad
X(a)_{T_a x}=q(x)(a).
$$
Use empty sections off the image at $a$. The prescription is unambiguous because $T_{b_i}T_a=1$; it is finitely supported because $a$ is permutation invariant. These two entries give $Xx=q(x)$ literally as tables at $r$, even for outputs with further argument places. Thus the full actual Plenitude schema holds.

Finally let $P_d$ be the singleton property of individual $d$ at every arrow out of $r$. At $w$ take a property $F$ of type $(et)t$ with full extensions at $1_w$ and all $ab_i$, and extension $\{P_d:d\in i\}$ at $b_i$. This entire table is permutation invariant and necessarily instantiated. A necessarily singleton subproperty would have finite support $J$. Choose a pair $i$ disjoint from $J$. Swapping its two atoms fixes the proposed table and the arrow $b_i$ but exchanges the only two permitted witnesses there. This is impossible. Consequently Intensional Choice fails at $w$, accessible from $r$, although both actual premises hold at $r$.
