# A finite set of exceptions on moving pairs

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 1 January 2027.

## The model

Use a single object with arrows the additive natural numbers. Individuals are $*$ and triples $(i,b,d)$ for $i\in\mathbb Z$, $b\in\mathbb N$ and $d\in\{0,1\}$. Think of $i$ as age and $b$ as a pair index. The step $s$ increases age by one, fixing $*$. The involution $g_{i,b}$ interchanges the two individuals of the indicated pair and fixes the others.

At a relational type, with the lower domains already constructed, first consider arbitrary tables $X=(X_k)_{k\ge0}$ of sets of literal argument tuples. Define
$$
 (sX)_k=X_{k+1},\qquad (g_{i,b}X)_k=g_{i+k,b}[X_k],
$$
using the componentwise action on tuples on the right. Admit $X$ if there are $N$ and a finite set $D$ of pair indices such that
$$
 k\ge N,\quad b\notin D,\quad i\le k
 \quad\Longrightarrow\quad g_{i,b}[X_k]=X_k.                       \tag{1}
$$
At $t$ this imposes no restriction. The shift preserves (1) since $i\le k$ implies $i\le k+1$. The involutions commute and preserve (1) by induction on type. On all types $s^k g_{i,b}=g_{i+k,b}s^k$. In particular a finite tuple $u$ of parameters has common bounds such that
$$
 g_{i,b}s^k u=s^ku\quad(k\ge N,\ b\notin D,\ i\le k).                \tag{2}
$$
For individuals include their pair indices in $D$. For tables use (1) at every $k+l$ since $i+l\le k+l$.

Use the ordinary shift interpretation. At row $k$ evaluate on the shifted free parameters. Application uses the current extension, quantification ranges over the whole local domain, equality is literal and a box tests all subsequent rows. A bound variable in a row of an abstract ranges over all local arguments. Take individual constants to be $*$ and relation constants top.

Here is the closure check. Under $g_{i,b}$ on an assignment, a computation $l$ steps later changes by $g_{i+l,b}$. This gives equivariance by induction. Application uses direct images of the current extensions, quantification uses bijectivity, and box uses the displayed commutation at every later step. For an abstract take the whole table of the body's current extensions under the shifted assignments. Its shift equation follows from addition, and equivariance holds in each row by the induction applied to the body. At every late row (2) therefore gives (1) for its entire extension, even with arbitrary fresh arguments. Thus the table is admitted. The same whole-table calculation gives sections, substitution and the conversions. Current singleton tests distinguish unequal objects since any table supported at just one row is admitted. Logical Equivalence holds because agreement at all assignments applies at each shifted assignment with all bound arguments, giving identical tables. This verifies C.

## Positive signs

Every singleton tuple at just one position is available. These are strong atoms, each future image still a one-position singleton or bottom. Every nonzero relation contains one. Conversely for any self-atom take the least occupied position. Its residual there is instantiated and must be an atom, so has just one tuple in the current row and no later entries. Thus every self-atom is strong. The linear order of positions gives .3. Every scalar residual map is onto by prepending arbitrary bits, proving BF at $t$. All current extensions at every type are available by taking the other rows empty. This gives the ordinary Axiom of Infinity at $e$ and Relational Choice by ground choice. These signs hold necessarily since the object repeats.

Every weakly rigid $X$ has exact images $X_k=s^k[X_0]$ on tuples. Weak persistence gives inclusion of each image, and a test deleting just an extraneous tuple at just that position forces the reverse inclusion by weak inextensibility. Exact images continue to be exact after each shift, hence give rigidity. This proves necessary Tame Rigidity. Finally Converse Witnessed Possibility holds. The constants are fixed by every shift so a possible pure test on those constants is already true on them at the only object, supplying the existential tuple.

## A new rigid part

The individual property $F$ taking every pair of age $k$ at position $k$ is admitted and rigid by exact images. At one step the field $sF$ has a rigid part $Y$ taking at position $l$ just the bit-zero individuals of age $l+1$. This table is admitted because all swaps tested by (1) have age at most $l$. It has exact images and lies below $sF$ at every position.

There is no $X$ with $sX=Y$. Its row $k$ for each $k\ge1$ would distinguish the two members of every pair of age $k$, violating (1). Use the predicate of individual properties full at all positions except position 1, where it deletes just $Y$. It is admitted and necessarily accepts every current argument. Yet after one step it rejects the rigid part $Y$. Thus relational BF fails, and the property of being a rigid part of $F$ fails weak inextensibility at the source. Rigid Power fails.

For failure of Intensional Choice use the necessarily inhabited field of all age-$k$ individuals with index $b\ge k$ at position $k$. Any necessarily singleton subfield eventually chooses a pair index outside its fixed finite $D$ but distinguishes the two members, violating (1).
