# Scalar Barcan with .3, atomlessness and a moving marker

Use three ordered objects $W<V<U$, each with a countably infinite ordinary individual field including a distinguished point 0. Add a marker $*$ at $V$ alone. Loops on individuals are all permutations fixing 0 and preserving the ordinary field. For strict arrows take all injections fixing 0 and sending ordinary points to ordinary points. Thus a strict arrow from $V$ sends $*$ into the ordinary field of U. Decorate every arrow independently by a member of the additive group G of binary streams with addition modulo two. Compose individual maps by composition and decorations by addition. The distinguished individual interprets all individual names, and relation names denote top.

## Relations and C

At each object a relation has an extension at each outgoing arrow, a subset of the target tuple domain or a bit for nullary relations. As usual transport by h precomposes the table, using the row kh at k. Require a finite pin of source individuals and a finite set of bit positions such that arrows with the same target agreeing on both have identical rows. Also require target equivariance under undecorated permutations π, meaning

$$
R(\pi h)=\pi[R(h)].
$$

Here π acts on whole lower entities by transport. This is inductive on type. Shifts preserve the conditions, sending an individual pin to its image and keeping the bit set. Arrows agreeing on a pin, bit positions and target transport the entire relation identically by comparison after every continuation. Individuals are pinned by themselves.

Every entity and tuple has finite support under the undecorated loop permutations by the same pin property. Thus every current singleton has a representing property, with the transported singleton on each loop and empty rows at all later objects. This table is equivariant and finitely pinned. Current quantifiers range over all actual tuples, and identity separates entire entities.

Term calculation uses the transported parameters at each arrow with every local argument in an abstract. The union of the parameter pins and bit sets suffices. The equivariance check is by induction using that undecorated loop permutations biject each domain, preserving the current evaluation on moved parameters and arguments. For application this is exactly target equivariance, for quantifiers use the bijections, and for an abstract it gives equivariance of its full target extension. Composition gives substitution, beta and eta. This gives H, and provable equivalences on every such assignment give equal abstract tables, hence C by Logical Equivalence. Box tests all arrows.

## Scalar and relational tests

Scalar rows depend only on the target and finitely many bits of the decoration. Indeed at a fixed target and fixed decoration, the images of any finite pin under two arrows agree up to a target permutation. For strict arrows the only exceptional source marker can occur on V→U, where its image is always an ordinary point distinct from the other images and 0. Conversely all such scalar tables are admitted. Consequently scalar transport simply truncates the list of targets and shifts the group argument, hence is onto. This gives necessary scalar Barcan. Each nonzero scalar splits using a fresh bit, giving necessary atomlessness. At any two observations, the one at the earlier object can reach the later target with any desired total decoration. This suffices for .3 because scalar values depend only on target and decoration. The argument applies at every object.

At W let F consist of all ordinary individuals at each target. It is equivariant and weakly rigid. Its current members persist. A tester accepting them necessarily covers all ordinary individuals at loops. At a strict arrow change the image of a fresh individual off the tester pin to any missed ordinary point, keeping the decoration fixed. This proves inclusion in every tester row.

Apply the [missing-marker lemma](one-new-individual-upper-point.html#missing-marker-lemma) to F itself along $W\to V\to U$. Use F as first test and $x\ne\ast$ as second. Injectivity lets all ordinary individuals pass the second test. Yet the composite row of F contains the marker image at U, so F is not rigid.

For failure of relational Barcan let M at V be the haecceity of $*$, including the singleton of its transported image in each U row. Take a tester on individual properties at W full except at arrows to V where it omits exactly M. Equivariance holds since M is fixed by the undecorated V loops. If h:W→V transported a property to M, an image of a W pin would pin M, with finitely many bits. But two arrows V→U with identical decorations and identical maps on all ordinary individuals may send $*$ to different points, by leaving two spare points outside the common range. This contradicts any pin not containing $*$. So the tester necessarily accepts each current property and fails inclusion at V.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.
