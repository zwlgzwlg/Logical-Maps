# Tame Rigidity and Rigid Power from .3 and necessary relational Barcan

## Tame Rigidity

Fix weakly rigid F on any tuple type at the source. It is persistent, by applying weak inextensibility to the test λx.□Fx using weak persistence and 4. The empty tuple case follows immediately from persistence and the fact that a true proposition is weakly inextensible. For a nonempty tuple write x,y for tuples.

Suppose weak inextensibility fails somewhere. At such a visit some relation Y of the same type satisfies

$$
r:=\forall x\,(Fx\to\Box Yx)\qquad\text{and}\qquad\Diamond\exists y\,(Fy\land\neg Yy).
$$

For any relation U of this same type put

$$
v:=(\exists!y\,Uy)\land\exists y\,(Fy\land\neg Yy\land\Box Uy),\qquad s:=r\land\Diamond v.
$$

At the later counterexample to inclusion take U to be the haecceity of the offending tuple. It satisfies v there, including □Uy by necessary identity. Thus at the visit with r we have ◇∃U v. Relational Barcan there gives ∃U ◇v. Now source relational Barcan twice applied to ◇∃Y∃U s gives actual Y,U with ◇s. This uses only the relational type of F, even if all its arguments are individuals.

Fix these Y,U. Wherever s holds, no tuple z satisfies Fz ∧ □Uz. Indeed r would give □Yz, contradicting the uniqueness in v at a later visit witnessing v. But v gives a tuple that thereafter always satisfies F and necessarily satisfies U, by persistence and 4. Hence necessarily v → □¬s.

Take any current x with Fx. Necessarily s → □Yx by persistence and r. Consequently v ∧ ¬Yx is impossible. Otherwise .3 fails on the propositions Yx and ¬s. At an s-visit Yx is settled and ¬s false. At the other visit ¬s is settled and Yx false.

Thus □(v → Yx) for each actual member x of F. Source weak inextensibility with the single tester λx.(v → Yx) gives □∀x(Fx → (v → Yx)), contradicting ◇v. This proves the implication. Its necessitation gives the necessary conclusion under necessary .3 and necessary relational Barcan.

## Rigid Power

Use the Tame Rigidity argument above. Fix an arbitrary rigid F at the source. We show that the power predicate of F is weakly inextensible here. Its members are relations X with

$$
R(X):=\operatorname{Rigid}(X)\land X\le F.
$$

This condition persists. Suppose a tester Z necessarily accepts each current member, but fails on a member somewhere. Source relational Barcan applied to possible existence gives an actual X with

$$
s:=R(X)\land\neg Z(X)
$$

possible. We shall find a rigid Y≤F agreeing as an entire entity with X on some possible part of s. Then Z necessarily accepts Y, a contradiction.

We repeatedly use .3 in the following form. If a possible u entails □b, then □¬u entails b. More generally if a possible u entails both d and □b, then □¬d entails b. Otherwise the occurrence of u and the occurrence of □¬d ∧ ¬b would violate .3 on ¬d and b. Take the conclusion necessarily, i.e. □(□¬d → b).

## Two separable occurrences

Suppose there is a proposition d with q=s∧d and s∧□¬d both possible. Put p=□¬d and take

$$
Yx:=Fx\land\Box(p\to Xx).
$$

Y is persistent. At p we have R(X) by .3 applied to q, since R(X) persists from q. Thus X and Y have identical current members there, and the same holds at every later point by persistence of p. This is equality of entire entities at p.

To show weak inextensibility let T necessarily accept each present Y member. If x is a present F member and Yx ∧ ◇d ever holds, then x belongs to Y already. Indeed at the indicated point □(p→Xx) holds and d is possible, so at some further d-visit □(p→Xx) holds. A point with p∧¬Xx would have □¬d and falsify p→Xx, contrary to .3. Hence □(p→Xx) currently.

Consequently the tester

$$
x\mapsto((Yx\land\Diamond d)\to\Box Tx)
$$

necessarily accepts each present F member, by 4. Weak inextensibility of F gives this test of every F member at every visit. Thus throughout ◇d all Y members satisfy □T. At q this includes all X members by R(X), persistence of X, and the definition of Y. Since X is rigid there, X≤T at q. By .3 the persistent inclusion X≤T holds throughout p, so Y≤T globally as required. Hence Y is weakly rigid and therefore rigid by Tame Rigidity. The possible part s∧p gives the desired contradiction.

## No separable occurrences

Now suppose there is no such d. Put p=s∨□¬s and again let Yx be Fx ∧ □(p → Xx). At s and at □¬s we have R(X) (in the latter case by .3), so there X and Y have identical current extensions. Y is persistent.

Again let T necessarily accept each present Y member. For a present F member x, if Yx ∧ ◇s ever holds, then s∧Xx is possible. Thus s∧¬Xx is impossible, since at s∧Xx we have □Xx and d=¬Xx would separate occurrences. Also □¬s ∧ ¬Xx is impossible by .3 using s∧Xx. It follows that □(p→Xx) holds at the source, so x belongs to Y already. As in the first case F therefore passes

$$
x\mapsto((Yx\land\Diamond s)\to\Box Tx)
$$

at every visit. At s, X and Y agree currently and X is rigid, so X≤T there. By .3 we also have X≤T at □¬s. This proves Y≤T globally. Again Y is rigid and Y≤F.

One further argument is essential, since p need not persist. We need literal equality Y=X at s. X is included in Y throughout any future of s by R(X) and persistence. Suppose at some s there is a later tuple y with Yy ∧ ¬Xy. That later point must satisfy ◇s since at □¬s the extensions agree. At the later point take the haecceity U of y, of the same relation type as F. Thus the following holds there:

$$
v(U):=\Diamond s\land\Box\exists!z\,Uz\land\exists y\,(\Box Uy\land Yy\land\neg Xy).
$$

The empty tuple is interpreted in the usual way with exactly one tuple. Relational Barcan at the s-visit applied to ◇∃U v(U), then relational Barcan at source applied to ◇∃U(s ∧ ◇v(U)), gives one source U with ◇(s ∧ ◇v(U)). After v(U), go to a further s. Its unique U member belongs to X, by persistence of Y and equality of extensions at s. It remains in X and is necessarily the unique U member. Hence □¬v(U) holds at that further s. This separates occurrences of s by d=◇v(U), impossible. So Y=X literally at s, which gives the contradiction.

## Consequences

This proves weak inextensibility of the power predicate. Persistence is immediate from persistence of R, so Tame Rigidity gives rigidity. Also .3 propagates under BF at t: the pointwise disjunction of boxes defining .3 persists for every old pair, and polyadic BF moves the two quantifiers into the box. Thus these arguments apply necessarily. Tame Rigidity at every visit identifies the weak power predicate with the power predicate throughout. For Rigid Rigidity and its weak variant apply the argument to the universal relation $F$ when necessary BF holds on every argument type. For tuples with individual coordinates this last application also assumes necessary BF at $e$.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.
