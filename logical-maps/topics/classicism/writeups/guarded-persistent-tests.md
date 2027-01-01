# One construction for both two-hat implications

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 1 January 2027.

**Theorem.** Assume locally Weakly Inextensible Comprehension (WIC) and that every two-hat necessity is ND-necessary.

1. Finite Rigidity implies Finite Inextensibility.
2. Tame Rigidity implies Inextensible Comprehension.

Let \(X^\tau\), with \(\tau=\bar\sigma t\), be weakly inextensible. Write \(x\) for a tuple of its arguments. Use \(Dq=\Diamond_{\ne}q\) and \(U\le V\) for necessary inclusion. A test necessarily accepts a tuple if it holds of that tuple necessarily.

**One guard.** Let \(P(T)\) say that \(X\le T\) and T is persistent. These are boxed conditions, so P persists. By WIC take W weakly inextensible and currently coextensive with P. Let q say they are coextensive. Then \(Dq\) is two-hat necessary, witnessed by the truth q itself. The comparison gives a truth b with
\[
                         \Box(\Diamond b\to Dq).
\]
Put \(A(x)=\Box\forall T((\Diamond b\land P(T))\to T(x))\).

Every current X-member satisfies A. Indeed, each current W-member necessarily accepts x, so \(W\le\lambda T.\Box T(x)\) by 4 and weak inextensibility of W. If at a visit with \(\Diamond b\) some P-member T rejected x, apply \(Dq\) to the truth \(\neg T(x)\). At a further visit with q and \(\Diamond\neg T(x)\), T still belongs to P and hence to W, a contradiction.

**One field.** Define
\[
 V(x)=\Diamond b\land(X(x)\lor A(x)),\qquad
 L(x)=\lambda y.\Diamond b\land y=x,\qquad
 K(z)=(z=\bot_\tau)\lor\exists x\,((X(x)\lor A(x))\land z=L(x)).
\]
Every current K-member belongs necessarily, since the X disjunct adds no current labels and A persists.

At **any visit where X is weakly inextensible** the following two facts hold.

* If R necessarily accepts every local X-member, then \(V\le R\). Indeed \(B=\lambda x.\Box R(x)\) is persistent, and \(X\le B\) by 4 and weak inextensibility. Thus \(P(B)\) holds throughout the future. Wherever b is possible, X-members satisfy B by inclusion and A-members by definition.
* K is weakly inextensible. Suppose S necessarily accepts every local K-member. Apply the first fact to \(\lambda x.S(L(x))\). This covers all labels wherever b is possible. Elsewhere all labels equal bottom by 4 and Intensionality, and S necessarily accepts bottom.

In particular K is weakly rigid here.

**First application.** Start with X inextensible. The second fact applies everywhere. K is therefore rigid, since initial weak persistence plus weak inextensibility gives persistence by testing against \(\lambda z.\Box K(z)\). By Finite Rigidity K is finite. The current X-tuples inject into K by L since b is true. Thus X is finite. For this argument both extra type instances, WIC and Finite Rigidity, are at \(\tau t\).

**Second application.** For an arbitrary desired extension first take X by WIC at \(\tau\). Tame Rigidity at \(\tau t\) now makes K rigid. Consequently V is inextensible. At any visit let R necessarily accept every local V-member. Every local K-member z necessarily passes
\[
                   \forall y\,((V(y)\land L(y)=z)\to R(y)).
\]
For bottom the antecedent is impossible. For \(z=L(x)\) with \(X(x)\lor A(x)\), a possible antecedent requires \(\Diamond b\) already here by 4. Thus x belongs to V here and necessarily passes R. At the antecedent, equality of the two labels gives \(y=x\) by evaluating at y. Weak inextensibility of K at this visit now gives \(V\le R\).

Use
\[
                  Y(x)=V(x)\land(\operatorname{WI}(X)\to X(x)).
\]
This agrees with X here. At any visit where X fails weak inextensibility the current Y-members are all current V-members. Where X is weakly inextensible and b possible they are all current X-members. In either case a test necessarily accepting those members bounds V, by inextensibility of V or by the first fact respectively. If b is impossible, V stays empty. Thus in all cases the test bounds Y, which proves inextensibility.

Only the initial guard argument uses the two-hat assumption. Neither application requires WIC at later visits.
