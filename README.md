# Amit's Bound in Class Three for Words with Many Unit Commutator Pairs

Standalone Lean 4.35.0 + Mathlib formalization (`AmitWallAMultiletter`) proving two partial identity-fibre lower bounds for word maps `w ∈ F_k` on finite `p`-groups `G` of nilpotency class at most `3` (all primes `p ≥ 2`, arbitrary exponents of `G`, `A = [G, G]`, and `D = [A, G]`), with `r = dim_{𝔽_p}(D / D^p)`, together with sharp spanning-probability bounds over `𝔽_p`:

- **Main Theorem A (`theorem_T1_cor_W3_1`, Theorem 2 in the companion paper):** If `r ≥ 3` and `w ∈ F_k` (`k ≥ 1`) admits a `Normalization w` witness (nonzero pair exponents, not restricted to positive Smith-divisible form; in particular any alternating Smith normalization from `lemma_N0_2`) with at least `r - 1` unit residual pairs (`q₁ ≥ r - 1`), then `N_{w, G}(1) ≥ |G|^{k - 1}`.
- **Main Theorem B (`theorem_T2_cor_W2_1`, Theorem 3 in the companion paper):** If `r ≥ 1` and `w ∈ F_k` (`k ≥ 1`) admits a `Normalization w` witness (in particular any alternating Smith normalization from `lemma_N0_2`) with at least `r` unit residual pairs (`q₁ ≥ r`), then `N_{w, G}(1) ≥ |G|^{k - 1}`.
- **Spanning-probability bounds over `𝔽_p` (`theorem_W1`, `theorem_W3`, `theorem_W3_sharp`; Theorems 15, 4 and 5 in the companion paper):** For an `𝔽_p`-linear family `Γ : V₁ → Hom(W₁, D₁)` between finite `𝔽_p`-spaces whose images span `D₁` (`r = dim D₁`) and every `t ≥ 0`, the probability `ρ_t` that `t` uniform inputs have jointly spanning images satisfies `ρ_t ≥ P_p(r, t) = ∏_{0 ≤ j < r} (1 - p^{j - t})` (Theorem 15). If `r ≥ 2` and the effective dimension `w_eff ≥ 2`, then `ρ_t ≥ Q_p(r, t) = (1 - p^{-t}) P_p(r - 1, t)` for `t ≥ 1` (Theorem 4), and for every prime `p`, `r ≥ 2` and `t ≥ 1` an abstract linear family with `w_eff = 2` attains `ρ_t = Q_p(r, t)` exactly (Theorem 5). This sharpness concerns abstract linear families only, not word maps in groups.

All 16 of 16 compared theorems in `comparator.json` are proved unconditionally with zero `sorry` in the proved library, zero `native_decide`, zero external Lean barriers, and standard axioms `{propext, Classical.choice, Quot.sound}` only (`Challenge.lean` holds the 16 intentional Palomar Comparator `sorry` placeholders).

## Scope and Open Gap

- Commutators use `[a, b] := a⁻¹ b⁻¹ a b` and `[a, b, c] := [[a, b], c]`.
- The following comparison is outside the Lean claims. Wang and Zheng (2026, `hexagon:2610.00563v1`) exhibit a nonidentity fibre below the conjectured threshold in class `2` for every prime `p` using `w = ∏_{j=1}^{12} [x_{2j-1}, x_{2j}] ∈ F_{24}` (which has a normalization with `q₁ = 11` unit pairs for every `p`) on a `p`-group `G₀` of order `p^{498}`. For sufficiently large positive `m`, direct products `G₀^m × H` with class-`3` rank-`3` `p`-groups `H` (such as `U_4(𝔽_p)^3`, or `D_{16}^3` with `m = 12` at `p = 2`) refute the nonidentity extension under both stated pair thresholds (`r = 3`, `q₁ = 11`).
- In the archived internal companion-note excerpt `sources/Noncyclic.md` (§23.2, Theorem 23.2), assuming `p ∣ n` (arbitrary rank `r ≥ 1` and arbitrary exponent of `D`), the identity-fibre lower bound `N_{w, G}(1) ≥ |G|^{k - 1}` is already proved in two regimes: (1) with no hypotheses on `V, W, w_eff` whenever `q₁ ≥ r + 1` (all primes `p ≥ 2`) or `q₁ ≥ r` (all odd primes `p ≥ 3`), and (2) in the binary rank-`2` case `p = 2, r = 2` under `w_eff ≥ 2` on `D / D^2` whenever `q₁ ≥ 2` (via `ρ₂ ≥ 9/16 > 1/2`); separate companion results covering all words for cyclic `γ₃` and for `γ₃ ≅ C_p^2` are narrower than arbitrary rank-two `p`-groups of arbitrary `γ₃`-exponent. Against §23.2, the clearest gain here is proving `N_{w, G}(1) ≥ |G|^{k - 1}` at `r ≥ 3` and `q₁ = r - 1` for every prime `p ≥ 2` (including characteristic `2`), together with `q₁ = r` at `p = 2` for every `r ≥ 1` with no `w_eff` or exponent restrictions (as well as arbitrary `n`), all formalized end-to-end in pure-kernel Lean 4.
- For rank `r ≥ 3`, words with `p ∣ n` all of whose normalizations satisfy `q₁ < r - 1` remain open in general. This package does not claim the full Amit conjecture on finite class-`≤ 3` `p`-groups of rank `r ≥ 3`, nor necessity of either pair threshold in actual groups (the linear sharpness result `theorem_W3_sharp` concerns abstract linear families over `𝔽_p` alone).

## Module Layout

- `Challenge.lean` — standalone specification (36 definitions/structures, 4 abbreviations, 16 `sorry`-stubbed theorems).
- `AmitWallAMultiletter/Defs.lean` — verbatim definitions prefix of `Challenge.lean`.
- `AmitWallAMultiletter/N0.lean` — Lemmas `lemma_N0_1_aut`, `lemma_N0_1_mod_gamma4`, `lemma_N0_2`, `lemma_N0_3_invariance`, and `lemma_N0_4` (automorphism invariance, class-`≤ 3` reduction, alternating Smith normal form via Heisenberg projections and Nielsen moves, fixed Step-1 `q₁` invariance, class-`≤ 3` shifts).
- `AmitWallAMultiletter/N0Examples.lean` — `unitPairs_depends_on_letter` and `unitPairs_depends_on_residual` (two words in `F_3`, `[g₁, g₂]` and `x`, each with one normalization that has no unit residual pair and another that has exactly one, for every prime `p`; not among the compared theorems).
- `AmitWallAMultiletter/W0.lean` — `lemma_W0_1`, `theorem_W0_2`, `corollary_W0_3` (greedy spanning for `r ≥ 1`, and in finite class-`≤ 3` `p`-groups the Jacobi rank bound for `r ≥ 1` and non-degeneracy for `r ≥ 3`).
- `AmitWallAMultiletter/W1.lean` — `theorem_W1` and `corollary_W1_1` (`ρ_t ≥ P_p(r, t)` for every `t ≥ 0`, with equality when `w_eff = 1`, and uniform numerical bounds for `1 ≤ r ≤ t`).
- `AmitWallAMultiletter/W3.lean` — `lemma_W3_0`, `theorem_W3`, and `theorem_W3_sharp` (Boolean multilinear support bound, quadratic nonzero density, bound `ρ_t ≥ Q_p(r, t)` for `r ≥ 2`, `w_eff ≥ 2`, `t ≥ 1`, and its attainment by an abstract linear family).
- `AmitWallAMultiletter/W2.lean` — `theorem_W2`, `theorem_T2_cor_W2_1` (Theorem 3 in the companion paper), and `theorem_T1_cor_W3_1` (Theorem 2 in the companion paper).
- `AmitWallAMultiletter/Verify.lean` — `#print axioms` audit for all 99 explicitly written public theorems and lemmas in the proof modules (16 compared and 83 supporting).
- `AmitWallAMultiletter/Sanity.lean` — 16 hypothesis-satisfiability witnesses, 72 source-level paired affirmative/negative definition tests covering all 36 specification definitions, and 3 public helper lemmas (`d16_gamma4`, `ulift_gamma4`, `punit_gamma4`), totaling 91 explicitly written public theorems and lemmas (imports `Challenge` and Mathlib modules, with no imports from the proof library).
- `BARRIERS.md` — formalization status of each compared theorem.
- `sources/Noncyclic.md` — archived unattributed primary-source excerpt of *Noncyclic third lower central subgroup: Fourier positivity, multi-pair expanded slice, and enlarged-slice joint count* (§23.2, Theorem 23.2).

## Build and Verification Commands

Run from this directory (requires Lean `v4.35.0` as pinned in `lean-toolchain`):

```bash
lake build
lake env lean AmitWallAMultiletter/Verify.lean
lake env lean AmitWallAMultiletter/Sanity.lean
```

## Prior Work and References

- Matthew Levy (2011), *On the probability of satisfying a word in nilpotent groups of class 2*, `arXiv:1101.4286`. It attributes the conjecture for finite nilpotent groups to Alon Amit.
- A. Iñiguez Goizueta and J. Sangroniz (2014), *Words and characters in finite p-groups*, `arXiv:1406.5395`.
- Matthew Levy (2016), *Enumerating fibres of commutator words over p-groups*, `arXiv:1602.04093`.
- William Cocke and Meng-Che Ho (2018), *The Probability Distribution of Word Maps on Finite Groups*, `arXiv:1807.07111`.
- Rachel D. Camina, Ainhoa Iñiguez, and Anitha Thillaisundaram (2020), *Word problems for finite nilpotent groups*, `arXiv:2005.03634`. It states the conjecture `N_w(1) ≥ |G|^{k - 1}` for finite nilpotent groups as Amit's.
- Rachel D. Camina, William Cocke, and Anitha Thillaisundaram (2022), *The Amit-Ashurst conjecture for finite metacyclic p-groups*, `arXiv:2201.04860`.
- Harish Kishnani and Amit Kulshrestha (2023), *Automorphic word maps and Amit--Ashurst conjecture*, `arXiv:2309.09010`.
- Gianira N. Alfarano and Eimear Byrne (2025), *Recursive properties of the characteristic polynomial of weighted lattices*, `arXiv:2305.07567`.
- Iker de las Heras, Tommaso Toti, and Matteo Vannacci (2026), *Engel probability in wreath products of p-groups*, `arXiv:2607.11605`.
- Shihao Wang and Zhiwei Zheng (2026), *Explicit finite p-group counterexamples to the Amit--Ashurst conjecture*, `hexagon:2610.00563v1`, <https://hexagonmath.org/2610.00563v1>.
- Koji Imamura (2026), *Lattice analogues of vertex colouring: from hypergraphs to rank-metric codes*, `arXiv:2612.06942`.
- *Noncyclic third lower central subgroup: Fourier positivity, multi-pair expanded slice, and enlarged-slice joint count* (§23.2, Theorem 23.2; unattributed internal companion note, 2026), excerpt archived at <https://mathdiscoveries.org/results/wb-amit-g2-wall-a-multiletter> (`lean/sources/Noncyclic.md`).

## Disclosure

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Companion archive: <https://mathdiscoveries.org/results/wb-amit-g2-wall-a-multiletter>.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.

## Prior Work and Antecedents

- **H. Zweiman** (2026), *"Word fibres over finite chain rings and the Amit-Ashurst conjecture for metacyclic groups"* ([https://github.com/Hwzw/algebra-number-theory-drafts/blob/b84060823a0765d09085c810b809d4e8fbfab21e/papers/P38-chain-ring-word-fibres/manuscript.md](https://github.com/Hwzw/algebra-number-theory-drafts/blob/b84060823a0765d09085c810b809d4e8fbfab21e/papers/P38-chain-ring-word-fibres/manuscript.md))
