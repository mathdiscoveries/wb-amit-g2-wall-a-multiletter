# Amit's Bound in Class Three for Words with Many Unit Commutator Pairs

Standalone Lean 4.35.0 + Mathlib formalization (`AmitWallAMultiletter`) proving two partial identity-fibre lower bounds for word maps `w ∈ F_k` on finite `p`-groups `G` of nilpotency class at most `3` (all primes `p ≥ 2`, arbitrary exponents of `G`, `A = [G, G]`, and `D = [A, G]`), with `r = dim_{𝔽_p}(D / D^p)`, together with sharp spanning-probability bounds over `𝔽_p`:

- **Main Theorem A (`theorem_T1_cor_W3_1`, Theorem 2 in the companion paper):** If `r ≥ 3` and `w ∈ F_k` (`k ≥ 1`) admits a `Normalization w` witness (nonzero pair exponents, not restricted to positive Smith-divisible form; in particular any alternating Smith normalization from `lemma_N0_2`) with at least `r - 1` unit residual pairs (`q₁ ≥ r - 1`), then `N_{w, G}(1) ≥ |G|^{k - 1}`.
- **Main Theorem B (`theorem_T2_cor_W2_1`, Theorem 3 in the companion paper):** If `r ≥ 1` and `w ∈ F_k` (`k ≥ 1`) admits a `Normalization w` witness (in particular any alternating Smith normalization from `lemma_N0_2`) with at least `r` unit residual pairs (`q₁ ≥ r`), then `N_{w, G}(1) ≥ |G|^{k - 1}`.
- **Spanning-probability bounds over `𝔽_p` (`theorem_W1`, `theorem_W3`, `theorem_W3_sharp`; Theorems 15, 4 and 5 in the companion paper):** For an `𝔽_p`-linear family `Γ : V₁ → Hom(W₁, D₁)` between finite `𝔽_p`-spaces whose images span `D₁` (`r = dim D₁`) and every `t ≥ 0`, the probability `ρ_t` that `t` independent uniform inputs have jointly spanning images satisfies `ρ_t ≥ P_p(r, t) = ∏_{0 ≤ j < r} (1 - p^{j - t})` (Theorem 15). If `r ≥ 2` and the effective dimension `w_eff ≥ 2`, then `ρ_t ≥ Q_p(r, t) = (1 - p^{-t}) P_p(r - 1, t)` for `t ≥ 1` (Theorem 4), and for every prime `p`, `r ≥ 2` and `t ≥ 1` an abstract linear family with `w_eff = 2` attains `ρ_t = Q_p(r, t)` exactly (Theorem 5). This sharpness concerns abstract linear families only, not word maps in groups.

All 16 of 16 compared theorems in `comparator.json` are proved unconditionally with zero `sorry` in the proved library, zero `native_decide`, zero external Lean barriers, and standard axioms `{propext, Classical.choice, Quot.sound}` only (`Challenge.lean` holds the 16 intentional Palomar Comparator `sorry` placeholders).

## Scope and Open Gap

- Commutators use `[a, b] := a⁻¹ b⁻¹ a b` and `[a, b, c] := [[a, b], c]`.
- The following comparison is outside the Lean claims. Wang and Zheng (2026, `hexagon:2610.00563v1`) exhibit in Theorem 1.1 a nonidentity fibre below the conjectured threshold in class `2` for every prime `p` using `w = ∏_{j=1}^{12} [x_{2j-1}, x_{2j}] ∈ F_{24}` (which has a normalization with `q₁ = 11` unit pairs for every `p`) on a `p`-group `G₀` of order `p^{498}`. For sufficiently large positive `m`, direct products `G₀^m × H` with class-`3` rank-`3` `p`-groups `H` (such as `U_4(𝔽_p)^3`, or `D_{16}^3` with `m = 12` at `p = 2`) refute the nonidentity extension under both stated pair thresholds (`r = 3`, `q₁ = 11`).
- In the archived internal companion-note excerpt `sources/Noncyclic.md` (§23.2, Theorem 23.2), assuming `p ∣ n` (arbitrary rank `r ≥ 1` and arbitrary exponent of `D`), the identity-fibre lower bound `N_{w, G}(1) ≥ |G|^{k - 1}` is already proved in two regimes: (1) with no hypotheses on `V, W, w_eff` whenever `q₁ ≥ r + 1` (all primes `p ≥ 2`) or `q₁ ≥ r` (all odd primes `p ≥ 3`), and (2) in the binary rank-`2` case `p = 2, r = 2` under `w_eff ≥ 2` on `D / D^2` whenever `q₁ ≥ 2` (via `ρ₂ ≥ 9/16 > 1/2`); a separate preprint (*Identity fibres of word maps on finite nilpotent groups of class at most three whose Sylow third layers are cyclic or elementary abelian of rank two*, https://doi.org/10.5281/zenodo.25554207, Theorem 1) proves the bound for every word when `γ₃` is cyclic or isomorphic to `C_p × C_p`; for these groups, which include all those with `r = 1`, it contains Theorem 3. Against §23.2, the clearest gain here is proving `N_{w, G}(1) ≥ |G|^{k - 1}` at `r ≥ 3` and `q₁ = r - 1` for every prime `p ≥ 2` (including characteristic `2`), together with `q₁ = r` at `p = 2` for every `r ≥ 1` with no `w_eff` or exponent restrictions (as well as arbitrary `n`), all formalized end-to-end in pure-kernel Lean 4.
- For class-`3` groups `B ⋊ H` with `B` abelian and `H` of class at most `2`, such as `U_4(𝔽_q)`, the identity bound was already known for every word: Levy (2011, Proposition 1.3) passes it from `H` to `B ⋊ H`. Zweiman (2026, Theorems 1.1–1.3; nilpotent metacyclic groups, `p`-groups with an elementary abelian normal subgroup and cyclic quotient, and certain extensions of modules over finite chain rings by cyclic `p`-groups) and Ferudun (2026, Corollary 3; `U_4(𝔽_q)`) state the stronger bound at every attained value; their proofs were not checked here.
- For some words the identity bound was already known on every finite group: those whose counting function is a character, such as products of commutators in disjoint letters (Iñiguez Goizueta and Sangroniz, Section 3). On a finite `p`-group, words with `p ∤ n` have uniform fibres (Cocke and Ho, Lemma 7). This implies Lemma 20.
- For a spanning family, the full-code term in Imamura (arXiv:2612.06942, Corollary 3.9, equation (3.18)) gives ρ_t ≥ P_p(h,t) after normalization. This covers the lower bound of Theorem 15 when h ≤ r. The entry for this paper in `sources/litsearch.md` ends with "They are background for $\rho_t$." For Imamura's paper that says too little, because the lower bound of Theorem 15 contains this bound for h ≤ r.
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
- Matthew Levy (2016), *Enumerating fibres of commutator words over p-groups*, `arXiv:1602.04093`. Theorem 2.1 computes character sums `ζ_G(s, g)` for `p`-groups of exponent `p` and class less than `p`. The number of solutions of `[x₁, y₁]⋯[x_t, y_t] = g` is `|G|^{2t - 1} ζ_G(2t - 1, g)`; formulas (1) and (4) there print `t` in place of `2t - 1`, so the fibre counts need this correction for `t ≥ 2`.
- William Cocke and Meng-Che Ho (2018), *The Probability Distribution of Word Maps on Finite Groups*, `arXiv:1807.07111`.
- Rachel D. Camina, Ainhoa Iñiguez, and Anitha Thillaisundaram (2020), *Word problems for finite nilpotent groups*, `arXiv:2005.03634`. It states the conjecture `N_w(1) ≥ |G|^{k - 1}` for finite nilpotent groups as Amit's.
- Rachel D. Camina, William Cocke, and Anitha Thillaisundaram (2022), *The Amit-Ashurst conjecture for finite metacyclic p-groups*, `arXiv:2201.04860`.
- Harish Kishnani and Amit Kulshrestha (2023), *Automorphic word maps and Amit--Ashurst conjecture*, `arXiv:2309.09010`.
- Gianira N. Alfarano and Eimear Byrne (2025), *Recursive properties of the characteristic polynomial of weighted lattices*, `arXiv:2305.07567`.
- Alon Amit and Uzi Vishne (2011), *Characters and solutions to equations in finite groups*, [doi:10.1142/S0219498811004690](https://doi.org/10.1142/S0219498811004690).
- Iker de las Heras, Tommaso Toti, and Matteo Vannacci (2026), *Engel probability in wreath products of p-groups*, `arXiv:2607.11605`.
- Shihao Wang and Zhiwei Zheng (2026), *Explicit finite p-group counterexamples to the Amit--Ashurst conjecture*, `hexagon:2610.00563v1`, <https://hexagonmath.org/2610.00563v1>.
- Qian Peng and Peiwei Wu (2027), *Counterexamples to Amit's Identity-Fibre Conjecture at Every Prime, with a Class-Seven 38-Variable Witness and Small-Variable Thresholds*, `hexagon:2701.00530v1`, <https://hexagonmath.org/2701.00530v1>. Unrefereed. Theorem 1.2 states a counterexample to Amit's conjecture for every prime `p`, in class `7` for `p = 2` and class `10` for odd `p`. Theorem 1.3(2) states the identity bound for every word on two-generator finite nilpotent groups of class `3` and on finite `p`-groups of class `3` and order at most `p^7`. Proofs not checked.
- Koji Imamura (2026), *Lattice analogues of vertex colouring: from hypergraphs to rank-metric codes*, `arXiv:2612.06942`.
- *Noncyclic third lower central subgroup: Fourier positivity, multi-pair expanded slice, and enlarged-slice joint count* (§23.2, Theorem 23.2; unattributed internal companion note, 2026), excerpt in `sources/Noncyclic.md` of <https://github.com/mathdiscoveries/wb-amit-g2-wall-a-multiletter>.
- Tyler B. Hughes (2026), *Identity fibres of word maps on finite nilpotent groups of class at most three whose Sylow third layers are cyclic or elementary abelian of rank two: a partial case of the Amit conjecture*, <https://doi.org/10.5281/zenodo.25554207>. Lemmas 5 and 14(a) give the support and rank-two minor arguments. Propositions 10 and 15 use a single surjective bracket, with the binary quotient, polarization and zero count in Proposition 15. The paper uses joint generation and added spanning estimates.
- H. Zweiman (2026), *Word fibres over finite chain rings and the Amit–Ashurst conjecture for metacyclic groups*, unrefereed draft, <https://github.com/Hwzw/algebra-number-theory-drafts/blob/b84060823a0765d09085c810b809d4e8fbfab21e/papers/P38-chain-ring-word-fibres/manuscript.md>.
- A. Ferudun (2026), *Exact Word-Map Distributions on Four-by-Four Unitriangular Groups*, <https://doi.org/10.5281/zenodo.23142917>.

## Disclosure

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Companion result page: <https://mathdiscoveries.org/results/wb-amit-g2-wall-a-multiletter>.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
