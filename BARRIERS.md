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

## Open mathematics

These are open questions, not missing Lean proofs. At rank `r ≥ 3`, words with `p ∣ n` and fewer than `r - 1` unit pairs in every normalization are not covered. The package does not claim that the pair thresholds are necessary for words in groups.
