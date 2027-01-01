# Numerical coverage by probes on standard programs

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. 31 December 2026.

There is a C interpretation with necessary Modalized Relational Choice, necessary Infinity at each type and Arithmetic Necessitism, in which Transversal and Transversal Choice fail at every type.

Use [Realizability with two stack bottoms](realizability-two-stack-bottoms.html), denoted F. We change its machine, keeping the unguarded interpretation. We will make the following implication valid for every auxiliary formula A with arbitrary parameters, writing B for the auxiliary box and J for the Church numbers.

    (∀n (J(n) → B A(n))) → B ∀n (J(n) → A(n)).                 (1)

Here n ranges over D(ω). We do not assert the unrestricted raw-index version obtained by dropping J.

## The enlarged machine

Put κ = 2^ℵ₀, μ = 2^κ, W = μ + 1 (ordinal successor), Ω = μ⁺ (cardinal successor). In F replace ω₁ by μ and ω₂ by Ω, including the respective token and code ranges. Use c_μ as the standard top. Use literal syntax with fixed bound-variable conventions. Write

    χ₀ = λs z.z,     χ_{n+1} = (λm s z.s(m s z)) χ_n,
    j_n = λk.k χ_n.

These are closed syntactic terms, with no reductions when constructing the numerals.

Add a standard instruction R. Close the standard terms under dispatchers C_f for every ground sequence f of already available closed standard terms. Do this through the countable ordinals, taking ordinary finite term formation at each stage and unions at limits. A countable sequence from the union occurs together at some stage. The resulting standard stock S has size at most κ since κ^ℵ₀ = κ. Each dispatcher is a single symbol, with step

    C_f ⋆ [χ_n]π  →  f(n) ⋆ π.

Add a **nonstandard** constant v_D for each subset D of S. Build the programs and stacks of F with this whole alphabet. Probes are never used to form standard terms. Thus there is no recursion on the final stock in defining S. The number of all programs and stacks is μ. Put

    L_f = λz.cc(λk.z(λx.k(C_f x))),
    d_{D,l} = λs.k_{b_l}(v_D s).

In particular L_f is standard. We say D accepts s ∈ S on side 0 when s ∈ D, and on side 1 when s ∉ D.

Keep the mixed-bottom clause. On processes with just bottom b_l add these two rules to the least success relation.

* The probe v_D ⋆ [s]π succeeds for literal s ∈ S accepted on side l.
* R ⋆ [t,u]π succeeds if there is a sequence of subsets S_n ⊆ S with both families of successful premises below.

        t ⋆ [j_n,d_{D,l}]π     for every n and every D accepting all S_n on side l,
        u ⋆ [L_f]π             for every f ∈ ∏_n S_n.

The second family can be empty. These are positive rules on a set of processes. The conditions indexing the premises involve only syntax and ordinary sets. No premise condition queries realization, failure or the success relation.

**Consistency.** Use the change-of-bottoms induction of F §1: with all tokens and testers at a single index, mirrored pure processes cannot both succeed. A dispatcher takes the same step on identical literal numerals, and its result is standard. A probe cannot succeed in both mirrors, since a standard argument contains no bottom and thus is unchanged. For R suppose both succeeded using respectively S⁰_n and S¹_n. If the two sets are disjoint at any n, take D = S⁰_n. Its probe accepts all the required arguments on each respective side. This gives mirrored successful t-premises. Otherwise choose by ground choice a single f with f(n) in every corresponding intersection. This gives mirrored successful u-premises. Either case contradicts induction on the first success, since the selected premises introduce no tokens or testers and the d arguments differ only by the saved bottom. The old head rules are unchanged. The new steps and rules respect the backward-success requirement with mixed bottoms as well, since every bottom in a premise occurs in the conclusion. In particular no standard program realizes absurdity.

## Realization of (1)

Use J(n) = ¬T(V(χ_n)), where V(a) consists of stacks [a]ρ and T reads its argument as tests. Induction with auxiliary parameters holds by [the Church number argument](two-stack-frege-numbers.html) §1. In particular j_n realizes J(n) for each ground n.

Fix arbitrary ground parameters. On a test for (1), R receives t realizing the antecedent and a test [u]π for the boxed conclusion. We need only consider the pure case, say side l. Take S_n to consist of all standard realizers of A(n). The success relation is already defined, so these sets can now be used as witnesses.

If D accepts all S_n on side l, then d_{D,l} succeeds on [s]ρ for each s ∈ S_n and every ρ. It restores b_l and invokes v_D on the literal s. Hence [d_{D,l}]π tests B A(n) by F §6. Applying t at n and j_n gives the first family.

For f in the product, L_f realizes ∀n (J(n) → A(n)). Indeed on [z]ρ with z realizing J(n) and ρ testing A(n), it invokes z with the argument λx.k_ρ(C_f x). This argument realizes T(V(χ_n)), since on every [χ_n]ρ′ it restores ρ and runs C_f with the exact χ_n, hence runs f(n) on ρ. Thus L_f is a standard realizer of the required universal. By the definition of [u]π we obtain the second family. The rule for R proves (1) uniformly. This construction does not extract an internal enumeration of chosen proofs from t.

## Interpretation

Here are the size checks for F. Include the new ground index sorts and the original closure under finite products and ground functions. Sections 2–4 use the old realizers, search along W with its top constant, and induction on ground ordinals. Section 5 lists all programs using W. In §6(1) of F (its counting formula) enumerate standard programs using κ with the corresponding predicate N(v) = ¬T(V(θ_v)). Both counting realizers are unchanged. In §8 each fixed input has at most κ candidate first witnesses in the ground, so their ranks are below κ⁺ ≤ μ and fit in W. This gives the same least representative proof. Hence §§7–9 yield C and necessary Modalized Relational Choice at all types.

In §10 each W-list in Ω is bounded strictly below Ω by regularity. Thus the coded equivalence still has no definable transversal. At most 2^μ bounded-set codes occur in the ground, since (2^μ)^μ = 2^μ and Ω ≤ 2^μ. The μ tokens and testers therefore suffice for §11, and its separation uses precisely the single-index change-of-bottoms result verified above. This gives failure of Transversal Choice and, by Relational Choice, of Transversal at every type. Section 12 yields necessary Infinity throughout, hence the necessary Peano guards.

Finally fix any counting type σ. Use the least paired relation P(m,n) between the current Frege numbers modulo identity and J from [the Frege number argument](two-stack-frege-numbers.html) §4. It is a bijection by induction on both systems, available uniformly by §§2 and 7. It is B-persistent by the boxed base and successor clauses, saturation under persistent identity and least closure. For any admissible number predicate X accepting every present number necessarily, take

    A(n) := ∀m (P(m,n) → X(m)),

using the auxiliary current truth clause for X(m). For each n in J take its partner m. B P(m,n), B X(m), and boxed uniqueness modulo identity and congruence imply B A(n). Apply (1). Boxed totality of the pairing then gives necessary acceptance of every number. This is weak inextensibility in every auxiliary reading, hence necessary weak inextensibility by F §7. Persistence of the Frege numbers follows by induction in C. This proves Arithmetic Necessitism.
