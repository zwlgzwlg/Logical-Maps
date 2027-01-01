# Compressing returns to one row per site

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 1 January 2027.

## A return with 32 propositions

**Result.** Barcan at every type, Pure B, Countable Boolean Completeness at all relation types, Finite Inextensibility and necessarily infinitely many individuals are compatible with reaching a site with only 32 propositions.

Use a finite-depth version of *Exact forests returning to a root*. The only positive levels needed for the omission argument are a forecast and one layer of its children. This leaves just finitely many kinds of current row to remember on a return. At every root word there will be uncountably many copies of that return, each of which can be changed separately. These two features give the count and Barcan respectively.

### Tables and transports

There are four sites R,P,Q,S with ω individuals, transported identically, and zero and top for names. At a relation type let an X-row mean any set of local argument tuples at X. Construct simultaneously in sites by induction on type. A vector z is one row at each of the four sites.

An R object is an exact record at all finite words on two disjoint uncountable alphabets I and J, each of size ℵ₁. At word w keep
* a current R-row,
* a P-row and a sequence of Q-rows for each next letter i of either alphabet,
* an S-row and a vector z(w).

Write x_w for the entire subtree and C_R(z) for the constant record with every entry of the indicated kind equal to the corresponding row of z, vector z everywhere. At each w impose
$$
x_{wi}=x_w\quad\text{for all but countably many }i\in I,\qquad
x_{wj}=C_R(z(w))\quad\text{for all but countably many }j\in J.
$$
The P and Q rows on the edge to a child belong to the parent record and are not the rows of the child record. Constant records satisfy both conditions.

P consists of a parent in R, a current P-row and a sequence of Q-rows modulo eventual agreement of whole rows. Q consists of a parent in P and a current Q-row. S consists of a current S-row and a vector z. All these descriptions make sense in order after the R domain is given. Write C_P(z) for the P object with parent C_R(z), current and all child rows from z. Define C_Q(z) using C_P(z), and C_S(z) using z and its S-row.

The exact observations at R are the subtrees at w, the P on edge (w,i) with parent x_{wi} and the indicated P-row and sequence, each Q with that P parent and the actual n-th row, and the S at w with its row and vector. In P take the parent projection to R and the sequence of children in Q modulo eventual agreement, each having this same P parent. In Q take the P projection. In S take the projection to C_R(z). Current evaluation at all sites reads the current row. The constant records are closed under these moves, changing only the site.

### Term verification

Calculate the current rules on the exact observations with the local arguments of each binder ranging over the whole local domain. For an output vector on z-valued parameters calculate the four current rules on the four constant observations. At R use all the exact current rules and this vector rule. For P use the R output on parents and the current rules on its present and child parameters, the latter modulo finite error. At Q use the P calculation on parents and the current Q rule. At S use the S rule and the vector rule. Current rules use only proper subterms and ordinary sections, as in the forest proof.

The R result at a constant tuple is constant with the calculated vector, entry for entry. Thus both letter laws hold by combining the countably many exceptions for finitely many parameters before ranging over any new bound tuple. The R output commutes with taking subtrees by concatenation. It commutes with the P observation since the parent output is that same subtree and the calculated sequence supplies the indicated representative. At every exact Q observation use this representative, giving the right output even at an exceptional index. Changing independent P representatives alters only finitely many entire child rows. The S observation agrees by construction and commutes with projection because of the constant calculation. This proves the term equations including sections, substitution and the conversions. H-equivalence throughout the four sites gives equality at every row by applying it to the indicated parameters and all local bound tuples, including the constant observations. Current singletons separate literal objects. This gives C.

### Verdicts

Each exact observation from R is onto separately. At a finite chosen word install an arbitrary R subtree by treating each successive path letter as exceptional. At an ancestor with prescribed exceptions, repeat the ancestor on all other I letters and use the constant record on all other J letters. This is an ordinary unfolding on finite words. An S-row and vector can be chosen freely at a node. At an edge install any requested parent at the indicated child as an exception, and prescribe the P-row and any representative of its sequence. At one Q observation one may even change the requested position of this sequence while preserving the P class.

If all current arguments necessarily pass a test, the universal is therefore true at every exact observation. This covers every ordinary scalar entry of the universal. The vector at each w is also all ones, since some J-child is its constant record, and the four entries occur there as actual R, P, Q and S observations. This proves BF for all types at R. At S a scalar entering R by projection is constant in each kind of row. An R predicate excluding one nonconstant scalar here and otherwise full can be used as the R component of an S vector only if constant evaluation along its continuations permits it. For failure of BF at S use instead the vector with R-row excluding that one scalar and all other rows full, and S current row full. Every projected input stays in the constant records, while the R observation has fresh arguments. Thus BF at t is not necessary.

Countable unions at R are coordinatewise. Both exception sets stay countable at each word, and taking constant records commutes with unions. Entailment compares the exact entries pointwise, including the vector rows. All current extensions are available at every site. At R arbitrary roots can use repeated I returns, empty edge data and constant empty J records. Thus finite counts and any current countable indexing have their standard meaning, giving Countable Boolean Completeness at R and Transversal throughout.

Here are the two omission tests for Finite Inextensibility. If an inextensible P field is infinite, at cofinitely many of its Q children the field is weakly inextensible. At each such child every current P member has a current lift. Otherwise use a Q tester full now whose P parent excludes just that member now and is full on its R parent and its numerical sequence. Every child member then passes necessarily, contrary to inclusion on returning. At infinitely many different indices select child members with pairwise distinct P parents. A P tester full except for deleting the chosen tuple at each such child necessarily accepts each current P tuple, since it can hit only at its own parent and one child may be discarded. The infinitely many omissions contradict inclusion at P. Now for an inextensible R field take an I letter fixing it. The corresponding P forecast is inextensible by exact observation and persistence of the boxed condition. It is finite, so by weak inextensibility it entails the finite union of haecceities of its current tuples. Returning gives the same bound on the original R field.

Each site sees R, so Pure B holds at R. S has precisely five independent bits. R has infinitely many propositions already by varying one edge at a time. The guarded numerical calculations are standard throughout. Every site has access to every finite size of propositional field at R, so propositional Potential Infinity holds necessarily, but Infinity fails at S. Its possible failure refutes Converse Witnessed Possibility.

## A finite stop in the existing symmetric forest

For forest-countable-stop use *Countable joins in a symmetric return forest*, with ω individuals fixed on all ordinary moves. Independently append a single terminal coordinate at the root, invariant under every symmetry and ordinary shift. It lands in the ordinary one-person one-world full model, projecting individuals to zero. Positive levels inherit this coordinate through their root ancestor. Calculate terms on that coordinate by the entire terminal interpretation. The ordinary shifts, broad trees, supports and protection checks are unchanged. Every ordinary observation has access to this terminal. All site projections to it agree with ancestry, so H-equivalence gives equality here too.

In the two omission tests use full terminal values for the testers. The chosen high letter still fixes the whole field, and positive projections restore the root including this coordinate. Thus Finite Inextensibility remains necessary, since terminal types are finite. Countable unions take the extra union at the terminal. For the failure of Transversal use exactly the family q_c of the cited proof, with empty terminal value. Its support and change under the flip at b are unaffected. A unique selected spelling would still be fixed by the same automorphisms and violate the same protection condition. Standard finite counts at the root give Infinity at e and t. Both fail at the terminal, even in the potential form. Thus Pure B and Converse Witnessed Possibility fail. Every counting type has finite terminal carrier, where its Peano guard fails. Arithmetic Necessitism is therefore vacuous, while guarded first-order arithmetic is standard.
