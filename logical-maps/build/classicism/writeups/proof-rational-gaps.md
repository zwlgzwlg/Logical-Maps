# Rational intervals and the two-hat test

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

In ZFC the site W has scalar Atomicity, necessary Finite Inextensibility and the implication from two-hat necessity to ND-necessity. But the universal individual property is weakly rigid and infinite. The point is that a fresh label can make an open interval inaccessible to earlier individuals. This is compatible with exact separation of all old individuals at all times.

## Ordinary maps

Adapt [directed sinks](directed-sinks-and-priorities.html). Both W and V have individuals the rationals, with 0 distinguished. The auxiliary labels are countably many copies of each rational interval (r,u) with r<u. At V include also countably many copies with r=u. Call the latter singular. These labels are just data specifying maps.

Ordinary maps between either pair of sites have a strictly increasing injection f on the rationals fixing 0, a partial injection g on the labels and a cap k in the natural numbers with infinity adjoined. At most k labels are live, i.e. in the domain of g. If y=(r,u) goes to (s,v), require s=f(r) and

$$
f(x)\in(s,v)\quad\Longrightarrow\quad x\in(r,u).
$$

For regular y this last condition is exactly f(u) ≥ v. For singular y it is omission of the open interval (s,v). Compose both maps and take minimum cap. These requirements compose by reflection of interval membership. Symmetries are order automorphisms fixing 0 with bijective lifts to labels carrying both endpoints exactly, cap infinity. Any finite order isomorphism fixing 0 and compatible finite bijective matching of copies extends to such a symmetry, by rational homogeneity.

## Tables

Use the ultrafilter priorities of the linked proof, commuting with the ordinary maps. A priority is empty or (i,n) for i below the first uncountable ordinal and n natural. Compose in travel order taking the first occurrence of the least ordinal, with empty as identity. Fix a free ultrafilter on the columns n.

At each relation type take raw tables of extension sets on the local argument tuples for each priority and ordinary map h. Impose the following requirements.

* One finite list of individual and label pins and a finite bound b suffice throughout. Rows depend on h only through its target, values on those pins (including undefined) and min(k,b).
* Postcomposition by a symmetry translates the extension by its action on local tuples.
* Above one countable ordinal cutoff the entire table at (i,n) agrees with the empty priority table.

Compare exactly at the empty priority and for ultrafilter-almost all n at each i simultaneously on all maps and whole extensions. Use the identity row currently and name 0 and top relations.

These conditions give the same C verification as for directed sinks with [bounded partial injections](bounded-partial-injections.html). Prefixing transports a table, using the images of individual and live label pins and the same cap bound. Agreement on these finite observations persists under common postcomposition. Symmetries act bijectively, with inverse given by the inverse map. A priority shift at (i,n) leaves lower priorities alone and replaces the remaining tables and the empty one by that column, raising the cutoff if necessary. Equal representatives therefore have equal shifted classes for almost all n at each i, simultaneously for all maps.

Compute terms rowwise on shifted parameter classes with all local arguments at a binder. Combined pins, bounds and cutoffs suffice because whole parameter values agree, and symmetry equivariance follows by bijectivity. The finite intersections of the parameter agreement sets suffice independently of the bound arguments. Composition gives the transport identities, hence substitution and conversion. Classical current evaluation and agreement on all rows of abstracts of equivalent bodies verify C. Necessity tests all ordinary maps at empty priority and almost all columns simultaneously for all maps at each priority.

In particular any current field E invariant under symmetries fixing a finite pin has an admitted representative. At endomorphisms agreeing there with a symmetry π put π[E] and elsewhere put the empty extension, ignoring priority. This includes singletons by the pin conditions. Frege numbers are the ordinary iterates since that set is symmetry-invariant, and finite fields are Frege finite by adjunction. The ordinary iterates count exactly the ordinary finite sizes, by removal of a single member at each successor. Thus the infinite individual field is internally infinite.

## An infinite weakly rigid field and scalar atoms at W

Every finite ordinary prescription occurring out of W can be matched with f onto. Keep just the finitely many prescribed live labels and the same cap. Keep f on the prescribed individuals, all endpoints of pinned labels and 0, then extend to an order automorphism. This works since the source labels are regular and the only inequalities required are $f(u)\ge v$. To prove the universal individual field weakly rigid, take a tester necessarily accepting each individual. For fixed pins choose **finitely** many individuals, one in each open gap of the finite individual and endpoint list, plus the list itself. Their possible images over maps agreeing on the pin cover all target individuals by the same interpolation. After intersecting the large column sets for just these individuals, the tester has to be full at every map on those columns. The same argument applies at empty priority. This proves weak rigidity.

For scalar Atomicity choose an occupied priority and finite observation pattern for a nonzero proposition. At a nonempty priority i this means the same pattern on almost all n. There are only finitely many patterns modulo target symmetries, recording the order and coincidence of all pinned images and endpoints with 0, undefined slots, target and truncated cap. A current occupation repeats at high priorities, so always work at one i. Choose an actual finite cap k matching the pattern, fill up to exactly k live labels with fresh copies, choosing singular-free source labels and image endpoints satisfying the inequalities. Use f onto as above. Pin the entire live list, and for every image endpoint pin its individual preimage too. Isolate this pattern of those enlarged pins up to target symmetry, requiring exact k at i only. At a nonempty priority retain this pattern in all columns where the original proposition accepts it. The resulting table is admissible with cap bound k+1 and cutoff above i. It gives a nonzero part.

This part is an atom. Every further finite observation has determined pattern there. Indeed the live list exhausts k, the order of individual images is forced, and all image endpoints are images of fixed individuals. So any scalar subtest is constant on this pattern separately for each column n. Ultrafilter dichotomy gives the assertion.

## Two hats

Given a true guard q at W, enlarge its pins to include all label endpoints and 0. Require in a true guard a that the target be W, that the pins agree with a symmetry, that the cap be at least q's bound and that priority be empty or above q's cutoff. If a is still possible after a move h, the priority and cap already satisfy these bounds. Every pinned label is live and carried with both endpoints exact. Indeed if its new upper endpoint is strictly below f(u), any further map must carry it to an upper endpoint still strictly below the image of u. For a singular intermediate label use a rational strictly between f(r) and f(u), whose further image must be at least the new upper endpoint by reflection.

At this h take any local truth p. Choose an ordinary map back to W with infinite cap, matching the inverse on h's images of the original pins. Include in the finite data also the pins of p and their endpoints. On these rationals prescribe an increasing finite map extending the required inverse. Carry regular labels in the data with exact endpoints. For each pinned singular label at r choose a regular target interval starting at the prescribed image of r and ending strictly below the next prescribed point if there is one. Use distinct copies throughout with the required inverse assignments. Extend the individual map by increasing injections on intervening gaps, leaving out each of these new short intervals immediately to the right of its lower endpoint. Thus reflection holds. The composite realizes q. Moreover p is still possible, since one can restore its pins by extending the inverse finite rational map to an automorphism and sending these labels back to their originals. Returning a regular label to a singular one imposes no upper constraint.

Hence wherever a is possible the transported q is ND-possible. Indeed ND-possibility of q means that for every local truth p it is possible to have q with p still possible. We just produced such a continuation. If q witnessed two-hat necessity of P, then a witnesses ND necessity of P, using the same large sets on which the witness condition for q holds. The recovery used only ordinary moves, including for fresh local truths in any given column.

## Finiteness at V

Let F be weakly inextensible at V, E its current field. Choose a finite set T of labels including its label pins with size k at least its cap bound. Let P include its individual pins, 0 and all T endpoints. Write d for the partial identity on T with cap k and identity on individuals. It fixes F.

Every member of E is fixed by d. Test at endomorphisms of cap k carrying all of T live by requiring that a tuple be fixed by the analogous partial identity on their images, with cap k. Use full rows otherwise. This is equivariant and finitely pinned. Every transported tuple passes because these images exhaust the live outputs. Inspect inclusion at d.

In addition each member of E is fixed by the following symmetries. Take a bounded open rational interval (r,v) whose closure misses P, and any order automorphism supported inside it lifted to fix T. Choose a singular label z at r outside T. Test at endomorphisms carrying z to a regular label and all T live, with the endpoints of their images outside the closure of the image interval of z. Require the tuple to be fixed by every symmetry supported in that interval on individuals and fixing the images of T as labels. This condition is equivariant and uses just the displayed pins. Every transported member passes. Indeed use a representative of the member prefixed by d, which is legitimate by the preceding test. At every priority the resulting transport passes, and the indicated symmetries fix this composite by interval omission and agreement on T. Now send z to (r,v), fixing T and P, with an increasing individual injection skipping (r,v), and cap at least k+1. This fixes F. Inclusion there gives the claimed invariance.

Consequently every x in E transports to πx at any endomorphism agreeing on P,T with a symmetry π and of cap at least k. To see this, first apply d, so only T can matter on labels. On the finitely many additional individual pins of x match the given map, after undoing π, by a symmetry fixing T. On each gap of P use a bounded subinterval with closure inside the gap containing those finitely many points and images. Compose these finitely many symmetries, taking the lifts to preserve T. The composite fixes x by the preceding paragraph. Thus matching these additional pins suffices, since after d the composite cap is exactly k.

If E is infinite choose distinct $b_n$ in E, an ordinal j above the cutoffs of F and their representatives and i above j. At priority (i,n) and endomorphisms agreeing on P,T with a symmetry π and having cap at least k, omit just $\pi b_n$. Use full rows elsewhere. This is well defined by the preceding consequence and equivariant.

Each fixed x in E passes necessarily. Use a representative obtained by prefixing an original representative by d, since d fixes x. For every tested map the finite-pin matching argument gives a correcting symmetry σ fixing P,T such that applying that map to this representative agrees **as a raw table** with applying πσ to the same representative. Indeed the two composites starting with d have equal cap k, identical label maps and agreement on the original individual pins. Thus a hit at (i,n) forces πσ applied to the (i,n)-shift of this representative to equal $\pi b_n$ as a tuple of classes. Since σ fixes $b_n$ by the preceding consequence, the shift itself must equal $b_n$. This avoids intersecting large sets for different maps.

There can be at most one such n. Shifting further at (j,m) for almost all m gives the original (j,m)-shift of that same representative equal to $b_n$, since the lower priority wins and $b_n$ is unchanged. Two hits contradict intersection. But F has $b_n$ at the very identity-map row of each of these columns. This contradicts inclusion.

Finally any inextensible F at W transports by inclusion into V with unchanged labels and infinite cap to a weakly inextensible field. Return on regular labels by identity, leaving singular ones undefined, with identity on individuals and infinite cap. The composite is identity. At V a finite current field bounds its weakly inextensible relation by the finite union of tuple haecceities. Returning gives a finite bound on the original field. Thus each pure Finite Inextensibility instance holds at both sites, so its row calculation gives necessity.
