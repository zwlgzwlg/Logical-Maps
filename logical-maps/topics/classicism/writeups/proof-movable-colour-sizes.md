# Exchanging the finite and infinite colours

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

Necessary Barcan and necessary Boolean Completeness at every type are consistent with Converse Witnessed Possibility and failure of Inextensible Comprehension. We use one object. In [recurrent colours](symmetric-recurrent-colours.html) the number of coloured labels varies between objects. Here it is the position of the distinguished colour among a fixed stock that changes.

## One stock

Use a single individual, fixed throughout, and top for every relation constant. Use disjoint countable sets of auxiliary labels D and U, both infinite, with D the union of one colour C_m of size m for each positive integer m. Add another countably infinite colour C_∞ disjoint from D and U. The labels in U are uncoloured.

An arrow consists of a permutation σ of the colour indices and a surjection f on the label set. Require f[C_i] ⊆ C_{σi}. Require also that all but finitely many labels of D belong to f[D]. Compose both coordinates in function order. The latter requirement is preserved since a finite exception set has finite image. There is no restriction on the colour of the image of an uncoloured point. Use all permutations preserving each colour and U as symmetries, with identity index permutation.

An allowed pin is D with finitely many further labels, or any subset thereof. The image of a pin fits in a pin since only one finite colour can go to the infinite colour. Use all tables on arrows with these two conditions.

* The extension depends only on σ and on f restricted to a pin P for the table.
* Postcomposition by a symmetry sends the extension to its direct image on arguments.

As usual, precomposition transports the table and the image pin suffices. Agreement on the index permutation and a parameter pin determines the entire transported parameter, by composing with every further arrow. At each type evaluate an abstract on all local argument tuples after transporting its parameters. The union of their pins works by this observation. Equivariance follows by bijectivity under symmetries, including on the quantifier domains. These prescriptions commute with precomposition by associativity and give the section and conversion laws. Any current tuple has a singleton test. On arrows of identity grade agreeing on its pin with a symmetry give the translated singleton, otherwise the empty set. Equality throughout on all tuples determines the table. These are the C checks. The single object and fixed interpretations give signature noncontingency and Converse Witnessed Possibility.

## Barcan and completeness

Given an arrow h, choose a section of its underlying surjection using preimages in D for all but finitely many elements of D. This section s is only a set function. For a required target table X with pin P, pin a preimage table on s[P]. At g use X(f) if g has the grade of fh and agrees with fh on s[P] for some arrow f, and use the empty set otherwise. The grade of f is uniquely determined, and so is its restriction to P. The prescription is equivariant by composing f with the target symmetry or its inverse. The preimage transports exactly to X along h, so every map is onto at every type. This gives Barcan.

For a present family E with pin M enlarged to contain D, take at f the union of X(g) over X in E and g agreeing with f on M and in grade. This is admitted and is an upper bound. Let Z be any upper bound with pin N containing M. Fix a contributor X(g). Move the finite extra points of the pin of X outside M off N by a symmetry π fixing M, using the two infinite reserves separately. Then πX is in E. Prescribe an arrow b agreeing with f on N and with gπ⁻¹ on the moved pin, with the common grade. The prescriptions agree on their overlap, and b already agrees with f on D. Fill the remaining coloured points by any legal images and use unused uncoloured points for surjectivity. Thus X(g) = (πX)(b) ⊆ Z(b) = Z(f). This proves leastness for arbitrary admitted families. The scalar algebra is atomless since at any occupied row two fresh uncoloured points can be made equal in image or kept apart without changing the row's pin. The equality test splits that proposition.

## Failure of Inextensible Comprehension

For finite A ⊂ C_∞ of size at least two let p_A test whether the arrow is injective on A. The field of all such propositions is invariant under the symmetries. Take it as the constant extension of a property. Suppose Y inextensible has this current extension. Enlarge its pin P to include D and choose m positive at least the size of P ∩ C_∞.

Take h interchanging indices m and ∞, and k with the same interchange, so kh fixes P. Indeed send C_m injectively to C_∞ and P ∩ C_∞ injectively to C_m. Reverse these choices under k. Fix the other finite colours and the pinned uncoloured points, extend within the two exchanged colours, and use unused uncoloured points to finish both surjections. Thus Y(kh) is its current field.

Let B_m be the field of propositions for which **some pin of at most m labels** suffices, with the grade still available. It is invariant under symmetries and preserved by all transports. At grades sending ∞ to m demand B_m, with no requirement elsewhere. This is an admitted test. It necessarily accepts each original p_A since its transported value is either bottom or pinned by the image of A inside C_m. Weak inextensibility forces Y(h) ⊆ B_m. At h use the constant test B_m and apply weak inextensibility there again, obtaining Y(kh) ⊆ B_m. But p_A for A of size m+1 is not in B_m. For any proposed small pin collapse an omitted label of A onto another while fixing the pin and keeping the identity grade. This finite prescription extends to a surjection as before. The resulting arrow changes the truth value from the identity. This is the contradiction.
