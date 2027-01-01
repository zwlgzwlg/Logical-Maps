# Cancellations independent of the streams

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

Take one site with one individual. In travel order use letters a(x), b(y) for arbitrary binary streams, and impose
~~~
a(x) b(y) = 1
~~~
for all x,y, with no other equations. The reductions shorten and do not overlap, so there are unique reduced words. For each relational type use all extension tables on reduced words, with arbitrary local argument tuples built on the previously constructed domains. Require a finite depth d per table, so its entire extension depends only on the word of letter kinds and the first d bits of every stream on it. Interpret constants by the individual and top relations.

Reduction ignores the streams in deciding what to cancel. Thus agreement to depth d is a congruence, transport by prefixing preserves the bound, and words agreeing to the bound give identical entire residuals. The maximum bound of finitely many parameters therefore works for the rowwise computation of each term, even for an abstraction evaluated on all local arguments. The calculation commutes with prefixing, giving substitution and the section laws. All current extensions are available by using just the identity, and equality on all rows and arguments gives literal identity of abstracts. This verifies C as in the [finite-depth construction](proof-central-cantor.html). Closed sentences have constant verdict, so Converse Witnessed Possibility holds.

Every proposition with a nonempty-word occupation splits by testing a fresh bit of its first stream, with both values compatible with the occupation. The sole scalar atom is consequently the identity singleton. It is true and is a self-atom since the only word at which it holds is the identity. This proves necessary Actuality and necessarily Atoms are Self-atoms. After a(x), however, the true atom's transport holds at every b(y), and splits by the first bit of y. Hence even local Strong Actuality fails.
