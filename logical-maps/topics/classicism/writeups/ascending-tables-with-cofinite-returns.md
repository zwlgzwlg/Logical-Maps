# Ascending tables with cofinite returns

At level zero the order is a product of powersets. After one ascent a return can distinguish sequences only up to cofinite agreement. This creates an atomless interval and lets a test omit a different member at each index. The omissions force inextensible relations to be finite throughout.

## Ordinary levels

Write $R(D)=D^{\mathbb N}/{\rm Fin}$, identifying sequences agreeing cofinitely. Individuals form a singleton. At relational type $\tau=\bar\sigma t$ and level $n\ge0$ take
$$
 D_n^\tau=\prod_{j\ge0}\mathcal P\left(\prod_k D_{n+j}^{\sigma_k}\right)\times B_n^\tau,
 \qquad B_0^\tau=\{*\},\qquad B_{n+1}^\tau=R(D_n^\tau).
$$
This is recursion on type and then on level. The empty tuple gives the propositional case. Write a table as $(E_j;B)$ with current extension $E_0$.

An ascent $a:n\to n+1$ shifts the extension sequence left and puts the constant class of the original entity in the new return coordinate. Write $bX$ for the return coordinate of $X$ at a positive level. Thus $b(aX)=[X,X,\ldots]$. Use the unique individual maps throughout.

Partial application to $x$ takes the section of $E_j$ at $a^jx$ and applies the return representatives to representatives of $bx$ coordinatewise one level down. For an abstract the row at $j$ evaluates the body on transported parameters and arbitrary arguments at level $n+j$. For the return coordinate evaluate the same abstract one level down on return representatives of the parameters. This downward recursion terminates. Use classical truth, literal equality and quantification over the entire current domain. Necessity at a level tests equality with the everywhere-true table.

These rules commute with ascent. The upward positions shift and evaluation on constant representatives gives the constant class of the old value. They commute with return by definition. The section rule gives beta conversion at every upward position and by induction in the return coordinate.

## Realizing the returns

Use objects consisting of a family of levels $(n_i)_{i\in I}$ modulo an ultrafilter $U$, with domains $\prod_U D_{n_i}^\sigma$ and coordinatewise interpretations. Start with the singleton family at zero. In a return at positive levels, choose a free ultrafilter $V_i$ on $\mathbb N$ at each index and read the representatives of $bX_i$ at level $n_i-1$. On $I\times\mathbb N$ take the sum ultrafilter, in which a set is large if its sections are $V_i$-large for $U$-almost all $i$. The result is independent of representatives. Disregard null coordinates.

The number of steps needed to detect a difference can vary with $i$. Accordingly allow each coordinate its own well-founded countable tree of steps. An ascent node has one child, a return node has countably many children with a free ultrafilter, and a leaf stops at an ordinary level. Take the iterated ultrafilter on leaves and the indicated transports, then sum over $U$. This includes arbitrary coordinatewise finite ascents. Use finite paths of these moves with empty paths for identities. All these objects and moves form a set, starting at the root and iterating the construction finitely often. To interpret any signature, take paths from the root as sites, with continuations as arrows, and transport designated denotations along the paths. The outgoing tests are unchanged.

Term operations commute with the moves by well-founded induction and the ultraproduct witness argument, including quantification over fresh arguments. At an ordinary level a proposition is top exactly when every upward bit is true and its return representatives, if present, are top cofinitely. Top persists through each tree. For a failed upward bit ascend to its position. For a failed return condition choose a free ultrafilter concentrating on non-top representatives and continue by induction on the lower level. Thus every ordinary failure has a witnessing tree. At an ultrafilter object choose such a tree at each failing coordinate in a large set. This verifies the necessity test even for unbounded coordinate levels.

The same argument for unequal tables exposes a differing current tuple. At a differing upward row choose the tuple there, and for unequal return coordinates concentrate on differing representatives. Thus necessary coextension is identity. Testing failure of inclusion in the same way gives the order by upward inclusion and cofinite inclusion on returns. These checks give the action interpretation of C.

## The initial order and weak rigidity

At zero the order is the full product of powerset orders. Single-position singleton tables are atoms, and coordinatewise intersections give meets. For a current extension $E$ prescribe upward rows $a^j[E]$. Each member persists by the order calculation on its membership proposition. Any tester necessarily accepting every member contains the prescribed images at every upward position, so includes the table. This is weak inextensibility at zero. It suffices for Weakly Rigid Comprehension there.

## Finiteness at all levels

Let $F$ be inextensible with current extension $E$ at an ordinary level $n$. A tester full except at upward position one, where it accepts exactly $a[E]$, with top return coordinate if present, necessarily accepts each member of $E$. Thus the current extension of $aF$ lies in $a[E]$.

If $E$ were infinite, choose distinct tuples $x_i\in E$. At level $n+1$ take a tester full at all upward positions and with return representatives $T_i$ at level $n$ full except for omission of $x_i$ at position zero. For each fixed $x\in E$, $T_i x$ is top cofinitely. By diagonality the tester necessarily accepts $ax$, hence necessarily accepts each current member of $aF$. Yet its return coordinate fails to include $b(aF)=[F,F,\ldots]$ at every index. This contradicts weak inextensibility of $aF$.

Externally finite current extensions satisfy the internal finiteness condition by finite induction, adjoining one tuple at a time. This includes nullary relations. Each ordinary level thus satisfies Finite Inextensibility, and so does every ultrafilter object by coordinatewise interpretation. Rigidity entails inextensibility, so Finite Rigidity holds necessarily too.

## The atomless interval

At level one take the proposition with all upward bits false and return coordinate the constant class of the level-zero atom at position zero. Its principal interval is $\mathcal P(\mathbb N)/{\rm Fin}$, since each representative below that atom is either bottom or the atom after changing finitely many entries. Splitting any infinite index set into two infinite parts proves atomlessness there. Thus propositional Atomicity fails at level one and necessary Atomicity fails at zero.
