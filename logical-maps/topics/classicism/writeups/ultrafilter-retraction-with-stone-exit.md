# A Stone exit from an ultrafilter retraction

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026.

The return argument bounds inextensible and weakly rigid relations at
the root. A second, independent exit preserves these bounds while
allowing the two power principles and Tame Rigidity to fail later.

## The independent coordinate

Use the two sites $r,s$ of the [ultrafilter retraction](ultrafilter-stack.html)
with one individual and no additional stack. At every relational type
give each raw table at either site one extra coordinate in the root
$R$ of the [Stone retraction](stone-retract.html). Its value is an
arbitrary whole entity of that type at $R$, unchanged by every entrance
and return within the two-site retraction. Use the enlarged argument
domains in the original rows. At $r$ those rows are the current extension
and one sequence of $s$-extensions modulo a free ultrafilter $U$. At $s$
use the current extension, one $r$-extension on return and a sequence of
$s$-extensions after return and re-entry. Require equality of the extra
coordinates as well. Use top for all relation names.

In computing a term retain the original evaluation on those rows and
compute its Stone coordinate on the projected parameters at $R$. A
binder there ranges over the full local domain at $R$. The same
computation applies after each entrance and return because these moves
leave the new coordinate fixed. In particular an entrance followed by a
return restores all parameters. Thus the representative and substitution
arguments in [the verification of C](ultrafilter-stack.html) apply in
the original rows, and the Stone calculation gives the same laws on
the last coordinate. The singleton individual needs no further choice
of image. Necessity at either site now requires the original tests
and necessity at $R$.

## What the extra coordinate preserves

The [two finiteness tests](ultrafilter-stack.html) apply verbatim with
the new coordinate of each tester set to top. Indeed, for a putative
infinite current field at $r$, each fixed member must occur in the
return image of the entrance extension on $U$-many columns. This uses
persistence for weak rigidity, and for inextensibility the test at $s$
omitting just that member at the reduced return. For a sequence of
distinct members, the largest index at most $n$ occurring this way on
column $n$ tends to infinity modulo $U$. Omitting one preimage of that
member on that column defeats inclusion while every fixed tuple still
passes necessarily.

At $r$ the extra factor is atomic at every relational type by the
[Stone calculation](stone-retract.html). The original factors are atomic
by current singletons and by choosing one tuple per occupied entrance
row, since the ultrafilter makes every subrelation of this choice zero
or the same element. The scalar algebras at $r,s$ are products of finite
algebras with the scalar algebra at $R$. The latter and all the scalar
algebras in the Stone construction have even arbitrary external joins.
This gives necessary Boolean Completeness at $t$.

For Strong Actuality take the scalar at $r$ true only on its present
row, with zero Stone coordinate. At $s$ it becomes the single return
bit and on return is restored. The corresponding present-only bit at
$s$ becomes zero on return. These bits are atoms wherever nonzero, since
each sequence of bits reduces to one bit modulo $U$. Their Stone
coordinates stay zero. Each of the three Stone sites has a true strong
atom of its own on the present row. This proves necessary Strong
Actuality. For Modal Well-Ordering repeat a fixed well-order on every
row ending at the same site, using the Stone model's modal well-order
as the extra coordinate.

Finally, the full domains at $R$ and its continuations are available
inside the boxed tests. At $R$ the [Stone power obstruction](stone-retract.html)
refutes both power principles, and removing its extra lift gives a weakly
rigid relation whose projection is no longer weakly inextensible. At
the intermediate Stone site an atomless scalar interval refutes
propositional Atomicity. These are failures of the respective necessary
principles at $r$.
