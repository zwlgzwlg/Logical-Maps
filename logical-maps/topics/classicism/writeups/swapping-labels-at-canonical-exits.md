# Swapping labels at the Cantor copies of a signature root

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi.

We use the [Cantor copies](strong-possibility-signature-and-finite-rigid-bounds.html)
with the [signature-definable root](coalesced-definable-root-signature.html)
as the old point $v$. Write $o$ for the new root. Two freedoms matter.
At $v$ the current extension can be chosen independently of the
descriptor controlling all proper exits. At $o$ whole values at the
copies of $v$ can be chosen locally constantly.

## Labels at the old point

Use countably many auxiliary individual names in building $v$, and
forget them afterwards. The root individuals there are the names, so
we have distinct $q_j$ for $j\in\mathbb N$. This keeps Possibility+
for the given signature. A consistent instance stays consistent in
the enlarged language by conservativity, and the eligibility test
only mentions constants occurring in the instance. Neither forgetting
names nor adding the Cantor copies changes the required witnesses.

Let $L_j$ be the property of individuals with current extension
$\{q_j\}$ and bottom descriptor. Its projection at every proper
observation is the empty individual property. For each nonempty
$I\subseteq\mathbb N$, let $C_I$ have current extension
$\{L_j:j\in I\}$ and descriptor $\lambda X^{et}.\,X=\bot_{et}$.
Its extension at each observation is exactly the image of
its initial extension. These equalities persist by composition and
imply rigidity, since any test necessarily accepting every original
member contains their images. In particular $C_{2\mathbb N}$ is rigid
and entails $C_{\mathbb N}$.

## One bit per pair

At copy $z\in 2^\omega$ interchange $2j$ and $2j+1$ if $z(j)=1$,
giving a permutation $\pi_z$. At $o$ give $P_n$ empty extensions
at every loop and value $L_{\pi_z(n)}$ at $z$. This section depends on
just one bit, and all loops fix $P_n$. Let $Y$ have loop extension
$\{P_n:n\in\mathbb N\}$ and constant section $C_{\mathbb N}$. It is
rigid by the same image argument.

Let $X$ be rigid with $X\le Y$, with actual members indexed by
$B\subseteq\mathbb N$. Its image at $z$ has precisely the members
$L_m$ with $m\in\pi_z[B]$. Persistence gives inclusion. For the
reverse, if $m\notin\pi_z[B]$, this persists on a clopen neighborhood
of $z$ since $\pi_z^{-1}(m)$ depends on just one bit. Take a tester
full except for omitting $L_m$ at the old point on that neighborhood,
using a top descriptor to keep it full beyond that point. It necessarily
accepts the original members. Weak inextensibility and $X\le Y$ give
the assertion.

The whole section of $X$ is locally constant. Toggling any single
bit beyond the prefix of a cylinder of constancy must therefore leave
$\pi_z[B]$ unchanged. Thus $B$ splits only finitely many pairs and
the section never takes the value $C_{2\mathbb N}$. Now use a tester
omitting just $C_{2\mathbb N}$ at every copy of $v$, full at all loops
and with top descriptor at $v$. It necessarily accepts all current
rigid subrelations of $Y$ but misses one at each copy. The property of
being such a subrelation is not weakly inextensible. This refutes
Rigid Power for $Y$ of type $(et)t$.
