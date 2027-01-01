# Formalization Status (`AmitWallAMultiletter`)

**Remaining barriers: 0 of 16 compared theorems. External hypotheses: 0.**

All 16 theorems stated in `Challenge.lean` are proved in the library with no cited result taken as a hypothesis. The library has no `sorry` and no `native_decide`, and uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. `AmitWallAMultiletter/Verify.lean` prints the axioms of each.

| # | Compared theorem | Status | Module |
|---|---|---|---|
| 1 | `lemma_N0_1_aut` | proved | `N0` |
| 2 | `lemma_N0_1_mod_gamma4` | proved | `N0` |
| 3 | `lemma_N0_2` | proved | `N0` |
| 4 | `lemma_N0_3_invariance` | proved | `N0` |
| 5 | `lemma_N0_4` | proved | `N0` |
| 6 | `lemma_W0_1` | proved | `W0` |
| 7 | `theorem_W0_2` | proved | `W0` |
| 8 | `corollary_W0_3` | proved | `W0` |
| 9 | `theorem_W1` | proved | `W1` |
| 10 | `corollary_W1_1` | proved | `W1` |
| 11 | `theorem_W2` | proved | `W2` |
| 12 | `lemma_W3_0` | proved | `W3` |
| 13 | `theorem_W3` | proved | `W3` |
| 14 | `theorem_W3_sharp` | proved | `W3` |
| 15 | `theorem_T2_cor_W2_1` | proved | `W2` |
| 16 | `theorem_T1_cor_W3_1` | proved | `W2` |

## Antecedents and scope

Levy (arXiv:1101.4286, Theorem 1.1 and Proposition 1.3) proves the identity bound in class two and passes it from H to an abelian group extended by H in a split extension. This covers the class-three split products with abelian kernel and quotient of class at most two.

Tyler B. Hughes (https://doi.org/10.5281/zenodo.25554207, Theorem 1) covers all words for cyclic third layer or third layer isomorphic to C_p × C_p in a finite p-group of class at most three. Lemma 4 gives the normal form. Lemmas 5 and 14(a) give the support and rank-two minor arguments. Propositions 10 and 15 use a single surjective bracket, with the binary quotient, polarization and zero count in Proposition 15. The paper uses joint generation and added spanning estimates. Section 8 quotes cases of the present result.

The archived `sources/Noncyclic.md`, §23.2, Theorem 23.2, already uses simultaneous shifts for `p ∣ n`. It covers `q₁ ≥ r + 1` for every prime, `q₁ ≥ r` for odd primes, and `q₁ ≥ 2` for `p = r = 2` with effective dimension at least two. The present bounds include `q₁ ≥ r − 1` for `r ≥ 3` and `q₁ ≥ r` for all positive ranks, including binary groups. These sources explain the mathematical overlap. No citation is a Lean hypothesis.

### Word maps and spanning probabilities

Overlaps in Section 10 of the AMS version include the two-letter case via Solomon's theorem quoted in Camina, Iñiguez and Thillaisundaram (arXiv:2005.03634, p. 2; their Theorem C also covers products of disjoint commutators on p-groups with exactly two character degrees, though Section 10 does not cite Theorem C), the cyclic-maximal-subgroup case in Camina, Cocke and Thillaisundaram (arXiv:2201.04860, Theorem A), and the Engel cases in de las Heras, Toti and Vannacci (arXiv:2607.11605, Corollary C). Zweiman (Theorems 1.1–1.3) and Ferudun (Corollary 3 and Proposition 4) report additional group families as detailed in the README and `formalization.yaml`. These comparisons supply no Lean hypotheses.

Iñiguez Goizueta and Sangroniz (arXiv:1406.5395, Theorem 2.4 and Section 3) give the class-two result independently and the character criterion used for the word families in Section 10. Amit and Vishne (DOI 10.1142/S0219498811004690, Theorem 4.11) give the character property for left-normed commutators in distinct letters.

Cocke and Ho (arXiv:1807.07111, Lemma 7) give uniform fibres on a finite nilpotent group when the exponent sums together with the group exponent have gcd one. For a finite p-group, p not dividing the normalized exponent n suffices. Every fibre then has size |G|^(k−1), which implies the identity bound in Lemma 20. The paper gives a direct proof for that fibre.

Alfarano and Byrne (arXiv:2305.07567, Theorem 4.3 and Proposition 5.1) count joint column supports and bound the critical exponent. For a spanning family, the full code of dimension h contributes the term P_p(h,t) after normalization in Imamura (arXiv:2612.06942, Corollary 3.9, equation (3.18)). This yields the h ≤ r branch of the lower bound in Theorem 15. Section 4 also treats h > r by conditioning on the first image. Theorem 4 gives the separate sharp bound Q_p(r,t) when r ≥ 2, the effective dimension is at least two and t ≥ 1.

### Nonidentity comparison outside the Lean claims

Wang and Zheng (hexagon:2610.00563v1, Theorem 1.1) construct for each prime p a class-two group G₀ of order p^498 and an attained nonidentity value of the product of twelve disjoint commutators with fibre size strictly below |G₀|^23. Section 10 applies this result to G₀^m × H for a fixed finite class-three p-group H of third-layer rank three. The normalized fibre ratio at the repeated value and identity in H tends to zero as m grows. The word admits eleven unit pairs, so this refutes the nonidentity extension under both thresholds. This is a written deduction outside the 16 comparisons. None of these antecedents enters the Lean library as a hypothesis.

## Open mathematics

The bound remains open in general below the thresholds. At rank `r ≥ 3`, words with `p ∣ n` and fewer than `r - 1` unit pairs in every normalization are not covered. The package does not claim that the pair thresholds are necessary for words in groups.
