# Pinned permutation models and a full root

Two constructions give counterexamples to four implications. The first uses invertible arrows to obstruct Transversal while retaining Vicinity, and further arrows to implement the signature schemata. The second places a full current extension space above the obstruction, with a restriction on transport that guarantees entailment of ND-necessity.

## 1. The permutation site

Partition a set $A$ into $\aleph_1$ classes of size $\aleph_1$, with equivalence relation $E$. Write $M=\operatorname{Sym}(A)$ and $G=\operatorname{Aut}(A,E)$, allowing permutations of the classes. Let $W$ be a free word monoid, possibly trivial. The site $s$ has loop monoid $M\times W$, with composition written with the later arrow on the left. Individuals form a singleton, with identity transport.

Use [ordinary rows](class-symmetries.html#ordinary-rows)
with countable pins, word index and no exits. The lemma supplies
closure and identity and realizes every current extension invariant
under the pointwise stabilizer of a countable pin.

The proposition true exactly on the empty-word loops is admitted with empty pin. Every such loop has an inverse, so every current truth is possible after it. This proves Vicinity at the site, and hence Necessary Vicinity since there is only one site.

## 2. The obstruction to Transversal

Use the [fresh class argument](class-symmetries.html#failure-of-transversal)
with its $b$, propositions $p_a$ and countable pins. It applies to
every word monoid here.

Relational Choice also fails here. Admit the current serial relation on propositions whose outputs at $p_a$, for $a$ outside the class of $b$, are precisely the $p_z$ with $z\ne a$ in the class of $a$, and whose other inputs have sole output $\bot$. The observation applies with pin $\{b\}$. For a purported functional subrelation, choose a class avoiding its pin and $b$, and take an input $p_a$ from that class. A within-class permutation fixing $a$ and moving the selected index $z$ contradicts uniqueness. Functional Choice at these types would supply the functional graph by abstraction, so fails too.

Finally take $a\ne b$ in the class of $b$. Then $p_a$ is currently true but false after some invertible loop. Every currently true $q$ is possible after that loop by inversion. Thus no such $q$ witnesses $\Box_{\ne}p_a$, refuting universal entailment of ND-necessity.

## 3. Simultaneous signature witnessing

For the first model use one free generator $d$ for every instance specified by a pure formula, its finite variable tuple and a matching tuple of distinct constants of $\Sigma$. Construct the pure domains first. For each pure formula and variable tuple with true existential closure, choose one witnessing tuple at $s$. Up to renaming variables there are only countably many pure finite expressions and type tuples, so the entries chosen have a common countable pin.

For the generator of each true existential instance prescribe that transport along $(\mathrm{id},d)$ sends its constants to the corresponding chosen entries. Specifically, if $B$ is prescribed for the relational constant $c$ at $d$, set

$$c(f,wd)=B(f,w).$$

Use empty extensions on unprescribed coordinates, including the empty word. Distinctness of the constants prevents conflicts within an instance, and uniqueness of the last letter prevents conflicts between instances. These tables have the common pin and satisfy left equivariance. Individual prescriptions are automatic. In particular the transported names equal the prescribed entities in their entire residual profiles.

If $\Diamond\exists\bar x\,P$ holds for pure $P$, then $\exists\bar x\,P$ holds at $s$, since every arrow returns to that same pure site. The prescribed generator therefore witnesses $\Diamond P[\bar c/\bar x]$. This proves Possibly Witnessed Possibility. Moreover universal truth of $P$ at $s$ gives truth at every transported tuple of constants. Conversely, if universal truth fails, the generator for $\neg P$ refutes necessity at those constants. This proves Logical Necessity with the same interpretation and all the stipulated side conditions.

## 4. A full root with invariant successor coordinates

Take this permutation site with trivial $W$ in the [invariant entrance construction](dense-pivot-cuts-with-class-labels.html#an-invariant-entrance-without-return). Its common proof supplies the full root calculation. Section 2 above supplies the failure of Transversal at the successor.

The same Vicinity argument applies with finite pins and the zero-fixing permutation group. In the alternating chain use at each site the proposition true just on the loops of that site. All those loops are invertible. The [entrance and alternating chain](dense-pivot-cuts-with-class-labels.html#an-invariant-entrance-without-return) give the remaining calculations.
