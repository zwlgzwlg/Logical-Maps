# Word instructions preserving a finite number of terminal positions

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

Use the original auxiliary machine, including tokens and testers, of [Fitelson §§1–10](realizability-two-stack-bottoms.html). Use the unrestricted [word interpretation](two-stack-words.html) and the finite singleton interpretation of [terminal projections](two-stack-henkin-exits.html). Neither the word decoder nor conditional instructions are needed. Work in ZFC.

We let an instruction protect an initial segment of terminal positions. Any observation at a given prefix must ignore sufficiently high instructions protecting sufficiently many positions. The two bounds may change with the prefix. This allows one response to use a whole list of different bounds **after** receiving its index.

## Interpretation

Fix one of the two auxiliary atoms o by a parameter and guard G saying that it is neither zero nor one. Write B for the §6 box relativized by G. Use all such guarded assignments. Equations persist. Comparison at o, written =ₒ, and its negation persist too by the four-element calculation. We have S4 and the universal counterexample list (1) in the word proof. These only require that a guard be included among the parameters.

For each type σ let Dσ be its finite carrier in the full one-individual extensional hierarchy. Take one individual throughout. At a relational type σ the raw object is a pair of ground tables interpreted in the auxiliary model.

* The ordinary table takes a word w and lower raw arguments to a set of stacks. Its truth is denoted by X[w;u].
* The terminal table tX takes a word w and natural r to Dσ.

The sorts are ground sorts as in §2. Words are finite strings of letters (α,h,m,z) with α below ω₁, h and m natural, and z a bounded-set code of §10. All parsing definitions below are ground functions. T_w prefixes w on both tables. For each r, let R_r(w) delete the longest final string consisting of letters with h>r. Terminal tables must satisfy
```
tX(w,r) = tX(R_r(w),r)
```
as a ground function equation at o. This requirement is preserved by all shifts, since R_r(wv) depends only on w and R_r(v). An equation of whole tables at o can equivalently be tested on all internal arguments there, by the ground functions choosing a disagreement whenever there is one.

A bound d is a ground function on words giving pairs (a,n) of an ordinal below ω₁ and a natural. Its normalization N_d scans from the left. With retained prefix u, ignore the next letter if α≥a and h≥n for (a,n)=d(u), otherwise retain it. N_d is idempotent. In particular
```
N_d(wv) = N_d(w) N_{d_w}(v),      d_w(s) = d(N_d(w) s).
```
All ground equations apply on both coordinates, with no external finiteness assumption on internal words.

As in the unrestricted word proof, compare ordinary tables by B∀w,u,v (u∼v → (X[w;u] ↔ Y[w;v])) on related valid tuples. Also require equality of whole terminal tables at o. Write E for this joint comparison. V_d(X) requires self-comparison, the terminal suffix law above and agreement of both tables with their precompositions by N_d on the word variable, by boxed agreement on valid tuples for the ordinary part and by function equality at o for the terminal part. Use all objects with some d modulo E. For individuals use equality on the singleton.

E is equivalent to a single unguarded auxiliary box on guarded assignments, by putting G in the antecedent and using persistence of the terminal equation. E is symmetric and transitive, and the entire E-class of a valid object inherits validity with its bound. These assertions follow by the lower-type comparison and transitivity at each word. V_d persists under B. Shifts preserve E and take a d-bound to a d_w-bound, and T_w X is related to T_{N_d(w)} X for V_d(X) by the displayed concatenation law. For finitely many bounds d_i take d(u) to be the componentwise maximum of d_i(N_{d_i}(u)). Then N_{d_i}(N_d(w))=N_{d_i}(w) by the scanning rule, including on arbitrary continuations.

Read ordinary truth at the empty word. For application and abstraction use exactly the ordinary word clauses, so a parameter at w becomes T_w of that parameter. At each terminal entry use the whole operation of the finite hierarchy on the terminal values of the parameters at that entry, including its own full quantifiers and abstraction. Use top and the sole individual for constants. Sections give these clauses for application directly. Comparison of terminal data respects every ground operation and preserves the suffix law. For a common bound d on the free parameters, their whole shifts agree after replacing w by N_d(w). Congruence on fresh arguments therefore gives the bound for the new ordinary abstract and the terminal equation for the new terminal abstract. This proves admission inductively. Prefixing commutes with evaluation, giving substitution and both conversions on ordinary rows by the word calculation, and on terminal rows by the ground identities. H-equivalent bodies agree in all current readings on fresh related tuples and hence under the guarded box with the persistent hypotheses. They agree identically in the finite hierarchy too. This gives Logical Equivalence and C. In particular necessity requires B∀w of ordinary truth at w and the terminal proposition table equal to constant top at o.

Invariant definable current extensions are named by the usual saturated word-independent table with constant terminal default. The comparison has the boxed form for §8. Thus the membership selector of the word argument works using §§4–5. Assign to that selector as constant terminal tag a least-member selector on the finite hierarchy with default. It satisfies the membership law necessarily by the ordinary calculation at all guarded assignments and the ground equation at each terminal entry. This proves Modalized Relational Choice, and also local Relational Choice. To embed the §10 codes in t use the ordinary test of equality to the z coordinate of the first letter of level α=0, with default when absent, and constant bottom tag. A constant bound (1,0) suffices. As in the word proof, this refutes Transversal Choice.

## BF

Fix an ordinary property X of arguments of relational type σ with bound d, and assume every current argument passes necessarily. Its terminal component is universally accepting at o. Indeed the constant terminal tables giving each of the finitely many members of Dσ are admitted with constant ordinary defaults. The conjunction of their terminal assertions gives the required terminal assertion by a ground equation.

For the ordinary component, use the counterexample list of the word proof on
```
B∀k,x,b (V_b(x) → X[k;x]).
```
We need the matrix on the list (k_m,x_m,b_m) for every raw numerical m inside one B. Write d(ε)=(a,n). In the ground choose j=a+1, and for each m choose p_m below ω₁ strictly above all levels occurring in k_m. Put M_m=(j,n,m,z*) with z* fixed, and l_m=M_m k_m. The first letter is ignored by d, so the entire shift of X at l_m agrees with that at k_m. This equation holds on both coordinates. The marker is deliberately **before** k_m.

For each finite string c of Dσ entries of length n at o we build one valid argument F_c. Values of c matter only at o. Use a ground parsing bound D independent of c, with the following states computed on the retained prefix.

1. Until the first marker (j,n,m,z*) use bound (j+1,0). Retain lower levels and ignore nonmarkers when parsing.
2. After the first marker skip exactly |k_m| retained letters, using bound (p_m,0). If the required number is zero proceed immediately.
3. Thereafter, on the retained suffix v following those skipped letters, use bound b_m(v).

This specifies a ground function on all prefixes using the first matching marker and the count of following letters. In particular N_D(l_m w)=l_m N_{b_m}(w). Applied to any retained string, the parser returns the marker index m and post-skip suffix v, using defaults 0,ε absent a marker, and the marker index and ε if the skip is incomplete.

For the ordinary table parse N_D(w) and use the saturated reading of x_m[v;u], that is, the tests for ∃u′ (u∼u′ ∧ x_m[v;u′]). This works even on malformed candidates. For the terminal table parse instead
```
R_r(N_D(w)).
```
If a marker remains use t(x_m)(v,r), with the same suffix convention. If none remains use c(r) for r<n with a default at missing or other positions. This is a total ground prescription. Both tables are D-bounded by idempotence. The terminal suffix law follows since appending any final string with every h>r can add only such letters to the retained prefix and all are then removed by R_r. Thus F_c is admissible.

If V_{b_m}(x_m) and c agrees at o with t(x_m)(ε,r) for r<n, we have
```
T_{l_m} F_c ∼ x_m .
```
Indeed every ordinary continuation reads x_m on its b_m-normalized suffix, with saturation harmless by validity. The calculation holds under B by persistence. For a terminal continuation w put v=N_{b_m}(w). If R_r(v) is nonempty the parser sees the whole marker and skipped word and then R_r(v). If R_r(v) is empty it may lose part of k_m but returns the empty suffix whenever the marker survives. If even the marker is removed then r<n, so the prescribed c entry is correct. In all cases the normalized reading and the suffix equation of the candidate give exactly t(x_m)(w,r). This proves the claim on whole terminal tables by the ground parsing identities at o.

It remains to put the finite choices of c under a common box. Here is the full point about internal finiteness. For any auxiliary test U(c) invariant under =ₒ on strings at all guarded assignments, and any fixed finite ground alphabet, one has
```
(∀c (length(c)=ₒ n → B U(c))) → B∀c (length(c)=ₒ n → U(c)).
```
The projection of the Church field J onto the numerical axis at o is onto, by §4 and the paired induction in two-stack-arithmetic. Use a J representative of n, since comparison at o persists. Induct on J length k with the assertion for U(prefix concatenated with c) for **every** fixed prefix, suffix length k. At zero use the empty suffix, unique modulo o. At the successor step append each ground letter to the prefix separately, apply the induction hypothesis on the residual length, and take the ordinary finite meet of the resulting boxes. First-letter decomposition modulo o remains exhaustive inside B by the ground equations and finiteness of the ground alphabet. This proves the display for arbitrary internal n without assuming external finiteness.

Apply this to U(c) saying that X accepts T_w F_c at every w. Invariance holds since equivalent c give identical ordinary tables and terminal tables equal at o. The premise holds by the BF hypothesis on the individual F_c. Under the resulting single B, for each valid list entry take c given by its own initial terminal data at the empty word, a ground restriction operation on the internal table. The shift calculation gives X[k_m;x_m]. We thus have the entire list inside B as required. Equation (1) of the word proof gives the desired conclusion. BF at e is immediate from the singleton.

## Mathematical Possibilism

For each raw numerical index i let b_i have false ordinary table and terminal bit true exactly when r=i and R_r(w) is empty. Bound (0,i+1) works since at r=i the bit tests whether every letter protects i. The suffix equation holds. This is nonzero, and the intersection with any terminal proposition on its support is decided by the bit at (ε,i) at o, by the suffix equation. Thus b_i is an atom. Equality of these atoms is exactly equality of indices at o.

As in the finite projections proof, the field of b_i and successor b_i ↦ b_{i+1} have current names. The normalized numerical axis is a Peano system even for auxiliary definable subsets. Every nonfinite current field therefore has an enumerated countably infinite part by the same numerical list argument using local Relational Choice. There is necessarily just one individual. Apply [the finite interval lemma](free-choice-orbit.html) with these atoms. This gives Mathematical Possibilism.

The two vacuity arguments in [the axis proof](proof-isolated-two-stack-words.html) apply here too. In every ordinary reading §8 and naming exclude real structures. The terminal images are in the same finite full hierarchy, so they also satisfy the denial and refute I* at every type. Thus the denial is necessary, while no type has necessary I*.
