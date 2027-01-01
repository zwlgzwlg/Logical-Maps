# Labels restricted to a proposition

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

**Theorem.** Rigid Comprehension and Rigid Power imply Weakly Rigid Power given either scalar Atomicity or scalar Self-Atomicity. All assumptions are local.

Fix a rigid relation F of type τ with arguments written x, possibly tuples. Given an original proposition w write

    L(x) = λy. w ∧ y=x,       I(Y) = λa. ∃x (Yx ∧ a=L(x)),       A=I(F).

The label has type τ, and I(Y) and A have type τt. Wherever w is true, L is injective. Wherever w is impossible, all labels are bottom.

**Taking images and lifting back.** The direct image of a weakly rigid field by this term is weakly rigid. Persistence follows by keeping a witness. If a test necessarily accepts each present image, apply weak inextensibility of the field to the test composed with L. The same proof throughout gives rigidity of the image of any rigid field. In particular A is rigid.

Every original rigid part Z of A equals I(H) for some rigid part H of F. Take by Rigid Comprehension a rigid copy H of the present field Fx ∧ Z(L(x)). It entails F by weak inextensibility and persistence of F. Its image and Z are coextensive and rigid, hence identical by applying weak inextensibility in both directions. The assertion that such an H exists persists, since the same witness works by 4 and necessity of identity. By Rigid Power for A, weak inextensibility of its rigid parts therefore gives

    □∀Z ((Rigid(Z) ∧ Z≤A) → ∃H (Rigid(H) ∧ H≤F ∧ I(H)=Z)).

**Choosing the label.** Suppose it possible that a weakly rigid X≤F is not rigid. Take w an atom or self-atom below this possibility's matrix, namely below the proposition that such an X exists. Work at a w-point with that X. We have there

    □∀a,b∈A (a=b ∨ □(◇w → a≠b)).                          (1)

Indeed, for an atom at the origin, for each original pair x,y in F the atom decides x=y. If w entails equality, L(x)=L(y). Otherwise w entails inequality, so at any visit still admitting w the labels differ, since a further w-point separates them. Both alternatives persist. Extend the disjunction to all future F-pairs by weak inextensibility twice, then take images. For a self-atom do this calculation starting at the w-point itself, where w is an atom and F remains rigid.

**Rigidity on the labels.** Put Z=I(X), weakly rigid and below A. X cannot be empty, since an empty weakly rigid field is bottom. For each present a in A,

    □ Z(a)  or  □(◇w → ¬Z(a)).

For an insider use persistence. For an outsider, by (1) every present Z-member necessarily differs from a while w is possible. Apply weak inextensibility of Z to that conditional exclusion. Both alternatives persist, so weak inextensibility of A gives the same disjunction necessarily for all its members.

At any later point let T necessarily accept every present member of Z. For every current a in A we have □(Z(a) → T(a)). Under the first alternative a is already a member. Under the second it can be a member only when w is impossible. There every A-member equals the transported image of one fixed original X-member, which must already pass T necessarily by persistence of Z and the test premise. Weak inextensibility of A at this later point gives Z≤T. Thus Z is rigid.

The lifting statement supplies H with I(H)=I(X) at the w-point. Since L is injective there, H and X are coextensive. Both are weakly rigid, hence identical, a contradiction. Consequently the predicates of weakly rigid and rigid parts of F are literally equal. Finally every weakly rigid starting field is rigid by Rigid Comprehension and the same uniqueness, proving the theorem.
