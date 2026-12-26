# Classifying current truth and transferring scalar atomicity

The [[modal-b-and-necessary-rigid-comprehension-imply-atomicity|transfer argument]]
gives Atomicity at every relational type from B and Rigid Comprehension here,
with Boolean Completeness necessarily. Necessary Rigid Comprehension
supplies both premises concerning relations. For the scalar case use
$\rho=t$. At the point of instantiation take the join at $tt$ of the
singletons of the true propositions in $F$.

Each of Gallin Extensional Comprehension, Plenitude and Functional Choice supplies
B via ND. One can also obtain the classifier of current truth directly. Apply
Gallin Extensional Comprehension to $\lambda p.p$, or use Plenitude to represent
the functional relation assigning $\top$ to true propositions and $\bot$ to false
ones. Functional Choice implies Plenitude.

The example below has these settled truth values and local Rigid Comprehension.
Its propositions are atomic, but a property of individuals contains no atom.

## A retraction with asymmetric support

Use two sites R,T, arrows h:R→T and j:T→R with jh=id, and all composites. Write G=Sym(ℕ). At R the individual domain is {0}; at T it is {0} disjointly adjoined to the set L of all infinite coinfinite subsets of ℕ. G fixes 0 and permutes L naturally. On individuals h includes 0 and j is constant. A set or object is supported if fixed by the pointwise stabilizer of some finite subset of ℕ.

Construct domains by type depth. For every relational type, including scalars, let M_R,M_T be its local argument-tuple domains (singletons for scalars). Set

> R objects: (A,B), A⊆M_R and B⊆M_T, jointly finitely supported;
> T objects: (a,C), a an R object and C⊆M_T arbitrary.

Use the induced G-actions. Current extensions are A and C respectively; h(A,B)=((A,B),B) and j(a,C)=a. Thus jh=id on whole objects. In particular T objects need not be finitely supported.

Use 0 and top for names. Evaluate terms by current rows on transported assignments, using full local binder domains. More explicitly an R abstraction records its current extension and its extension at h; a T abstraction records the abstraction on the parent assignment and its current extension. Evaluation is equivariant by induction: the domains are G-stable, the arrows equivariant, and quantifiers range over whole domains. At R the union of the parameter supports therefore supports both rows, giving closure; T imposes no current-row restriction. Application slices rows, including the parent row at T. The arrow identities give transport and substitution, hence the classical clauses and beta and eta validate H. Current singleton tests exist at R because every R argument is supported, and at T without restriction. Distinct relational objects differ at an observation and tuple, including differences of parents detected by j. Thus equality is literal, and H-equivalent matrices give identical abstracted objects throughout, validating C.

The scalar algebras are finite at both sites, hence complete and atomic. At R the relational order is coordinatewise inclusion. For an admitted property of R objects the intersection of each coordinate over its current field is supported by the property's support, so gives the required GLB, including empty intersections.

For Plenitude, a currently functional U determines a whole-output function d on R inputs. Uniqueness makes d equivariant under the stabilizer of a finite support of U. Give the operation at R the current sections of d(x), and at T input v the T sections of d(jv). These rows have that same support. Application at R returns precisely d(x), since jh=id.

For any supported current field A the R object (A,h[A]) has exact direct images at every observation, hence is rigid. Using instead (A,j⁻¹[A]) makes both signs persistent, giving Gallin Extensional Comprehension.

Now the R individual property (∅,L) is non-bottom. Every non-bottom part has form (∅,B) with nonempty supported B⊆L. Choose b∈B and coordinates m∈b, n∉b outside a finite support of B. Transposing m,n keeps the resulting subset in B. The admitted test for membership of m splits B properly, so there is no atom below this property.

At $T$ one can see precisely which join is missing. Let $a_m$ be the
$R$ individual property with empty current field and $T$ field
$\{b\in L:m\in b\}$. For any $b_0\in L$, take at $T$ the admitted
family of singleton predicates of $h(a_m)$ for $m\in b_0$. An upper
bound must contain all $a_m$ for $m\in b_0$ in its parent current
field, since $jh$ is the identity. For each other parent member there
is an upper bound full at $T$ and at $hj$, omitting just that member
at $j$. This is admitted since each $R$ object is supported. Thus a
least upper bound would have parent field exactly
$\{a_m:m\in b_0\}$. This has no finite support, since transposing a
fresh coordinate in $b_0$ with one outside it changes the field.
The same upper bounds rule out a weakly rigid copy of the current field
$\{h(a_m):m\in b_0\}$ by weak persistence and weak inextensibility.
