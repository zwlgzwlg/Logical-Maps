# Forgetting symmetry at the second row

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 1 January 2027.

**Theorem.** ND, Finite Weak Rigidity and necessary Tame Rigidity allow failure of necessary Rigid Power and hence failure of necessary Weakly Rigid Power.

Use [finite entrances and returns](finite-entrances-and-returns.html), with the same two successive rows at every index. The only change of permissions between those two rows is that a subset of the labels must have finite support at the first and need not have it at the second.

## Interpretation

Use R with a single individual *, and S and T with * and an infinite countable set of labels. The full permutation group G of the labels fixes *. Individuals enter as *, pass unchanged from S to T and all return to *. At a relation type let B denote the argument tuple sets, indexed by site. Take
\[
 T=(U_T,x),\quad S=(U_S,U_T,x),\quad
 R=(U_R,[(V_{Sn},V_{Tn})]_{n\in\omega}).
\]
Here U and V are subsets of the indicated B, and x is a whole R value of this type. Form R first at each type. Identify sequences of pairs modulo a free ultrafilter on the naturals. The V entries must each be G-invariant. The two U entries of an S value must have joint finite support. There is no restriction on a T value or U_R. G acts by direct image on U entries at S and T, trivially on R values. The restrictions make sense by induction on type.

The passage f from S to T forgets the first entry. Both return maps J project to x. At index n enter x from R as (V_{Sn},V_{Tn},x) and its f-image. This uses a representative, with whole entries independent of the choice almost everywhere for each fixed finite tuple of parameters. Individual and relational constants may be * and top.

Read current extensions and use all local arguments. R necessity tests current truth and truth in both rows almost everywhere. T necessity tests current truth and necessity of the return. S necessity tests current truth and necessity at f. These are precisely the top tests. The R abstract uses current satisfaction and the pair of satisfaction extensions on the entered parameters at each n. At T use current satisfaction and return the R abstract on returned parameters. At S add current satisfaction to the T abstract on the f-images. All the row operations are equivariant by induction. Entered parameters are invariant, so the V entries of the result are invariant too. At S the finite support of the parameters suffices. Projection to T and return commute with the terms, as does entry almost everywhere for each fixed tuple by the return equation and ordinary sections. Thus the equations for substitution and conversion hold. Current singleton tests are admitted, and the top tests for universal agreement at the three sites give exactly whole identity, proving C as in the cited construction. In particular S tests can use an arbitrary R return, since G fixes R pointwise. Distinct R objects stay distinct by recovery on return, giving ND at R.

## One finite-image calculation

A weakly rigid field at R has finite extension E. Otherwise fix distinct members a₁,a₂,…. In the S entry at n delete from a full tester the tuples of that field returning to the last aᵢ with i≤n represented there, if any. Leave T and the current row full. Deletion is invariant since J has trivial action on its output. For each fixed i the entered aᵢ belongs to the field almost everywhere by weak persistence, and returns to aᵢ. So almost everywhere there is a deletion, and its index eventually exceeds every fixed index modulo the ultrafilter. Every fixed original member necessarily passes the tester, contradicting weak inextensibility. Finite extensions are internally finite by adjoining one tuple at a time. Every such weakly rigid field is rigid by comparison with the finite disjunction of the haecceities of its members.

At S or T let F be weakly rigid with current extension E. Then JF has current extension J[E]. Inclusion follows by persistence, and the reverse follows by taking a tester full on both ordinary rows, with return full except for restricting the current R row to J[E]. In fact JF is weakly rigid. Each member of J[E] necessarily belongs by persistence of F from its preimage. For any R tester necessarily accepting J[E], use that tester as return and full ordinary rows. Hence JF is rigid by the preceding paragraph. At S also the T extension must equal f[E]. It has finite support because E does and f is equivariant. Thus a tester can restrict to exactly this image there, with full other entries. It follows that fF is weakly rigid at T, using the exact current image and the rigid return. These calculations verify Tame Rigidity at both S and T as well as R.

## The missing part

At S use the field F of all individuals on both ordinary rows with return the haecceity of *. It is weakly rigid by the exact images and hence rigid. At T any infinite coinfinite subset of labels with the same return gives a rigid part of fF. Such a part cannot be the f-image of any S property. To witness the failure internally, take a tester of properties full at S with top return, accepting at T just the properties whose current extension is finitely supported. This T row is invariant. Every S property passes it necessarily, but it misses the indicated rigid part at T. Thus the field of rigid parts fails weak inextensibility at S. This holds on every entrance, refuting the boxed conclusion at R.
