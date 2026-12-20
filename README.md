# Lower Bounds on Identity-Fibre Sizes of Word Maps in Finite Class-≤3 p-Groups

Standalone Lean 4.35.0 + Mathlib formalization (`AmitWallAMultiletter`) proving two partial identity-fibre lower bounds for word maps `w ∈ F_k` on finite `p`-groups `G` of nilpotency class at most `3` (all primes `p ≥ 2`, arbitrary exponents of `G`, `A = [G, G]`, and `D = [A, G]`), with `r = dim_{𝔽_p}(D / D^p)`:

- **Main Theorem A (`theorem_T1_cor_W3_1`, Theorem 2 in the companion paper):** If `r ≥ 3` and `w ∈ F_k` (`k ≥ 1`) admits a `Normalization w` witness (nonzero pair exponents, not restricted to positive Smith-divisible form; in particular any alternating Smith normalization from `lemma_N0_2`) with at least `r - 1` unit residual pairs (`q₁ ≥ r - 1`), then `N_{w, G}(1) ≥ |G|^{k - 1}`.
- **Main Theorem B (`theorem_T2_cor_W2_1`, Theorem 3 in the companion paper):** If `r ≥ 1` and `w ∈ F_k` (`k ≥ 1`) admits a `Normalization w` witness (in particular any alternating Smith normalization from `lemma_N0_2`) with at least `r` unit residual pairs (`q₁ ≥ r`), then `N_{w, G}(1) ≥ |G|^{k - 1}`.

All 16 of 16 compared theorems in `comparator.json` are proved unconditionally with zero `sorry` in the proved library, zero `native_decide`, zero external Lean barriers, and standard axioms `{propext, Classical.choice, Quot.sound}` only (`Challenge.lean` holds the 16 intentional Palomar Comparator `sorry` placeholders).

## Scope and Open Gap

- Commutators use `[a, b] := a⁻¹ b⁻¹ a b` and `[a, b, c] := [[a, b], c]`.
- For rank `r ≥ 3`, words with `p ∣ n` all of whose normalizations satisfy `q₁ < r - 1` remain open in general. This package does not claim the full Amit conjecture on finite class-`≤ 3` `p`-groups of rank `r ≥ 3`, nor sharpness of the threshold `r - 1` for words (the linear sharpness result `theorem_W3_sharp` concerns abstract linear families over `𝔽_p` alone).

## Module Layout

- `Challenge.lean` — standalone specification (36 definitions/structures, 4 abbreviations, 16 `sorry`-stubbed theorems).
- `AmitWallAMultiletter/Defs.lean` — verbatim definitions prefix of `Challenge.lean`.
- `AmitWallAMultiletter/N0.lean` — Lemmas `lemma_N0_1_aut`, `lemma_N0_1_mod_gamma4`, `lemma_N0_2`, `lemma_N0_3_invariance`, and `lemma_N0_4` (automorphism invariance, class-`≤ 3` reduction, alternating Smith normal form via Heisenberg projections and Nielsen moves, fixed Step-1 `q₁` invariance, class-`≤ 3` shifts).
- `AmitWallAMultiletter/W0.lean` — `lemma_W0_1`, `theorem_W0_2`, `corollary_W0_3` (greedy spanning, Jacobi rank bound, and `r ≥ 3` non-degeneracy).
- `AmitWallAMultiletter/W1.lean` — `theorem_W1` and `corollary_W1_1` (universal sharp `ρ_t` lower bound and uniform numerical bounds).
- `AmitWallAMultiletter/W3.lean` — `lemma_W3_0`, `theorem_W3`, and `theorem_W3_sharp` (Boolean multilinear support bound, quadratic nonzero density, sharp `w_eff ≥ 2` bound `Q_p(r, t)` and attainment).
- `AmitWallAMultiletter/W2.lean` — `theorem_W2`, `theorem_T2_cor_W2_1` (Theorem 3 in the companion paper), and `theorem_T1_cor_W3_1` (Theorem 2 in the companion paper).
- `AmitWallAMultiletter/Verify.lean` — `#print axioms` audit for all 97 explicitly written public theorems and lemmas in the proof modules (16 compared and 81 supporting; compiler-generated public lemmas such as `Heis3.ext` are not separately queried).
- `AmitWallAMultiletter/Sanity.lean` — 16 hypothesis-satisfiability witnesses, 72 source-level paired affirmative/negative definition tests covering all 36 specification definitions, and 3 public helper lemmas (`d16_gamma4`, `ulift_gamma4`, `punit_gamma4`), totaling 91 explicitly written public theorems and lemmas (93 kernel- and axiom-checked entries in `AmitWallAMultiletter/receipt.json` including the 2 compiler-generated `D16` extensionality lemmas `D16.ext` and `D16.ext_iff`; `receipt.json` records kernel and axiom checks for all 36 source-level test pairs including `sanity_pos_Heis3` and `sanity_neg_Heis3` in `sanity_theorems`, while its automated `definition_tests` index tallies 35 negative and 38 affirmative entries by omitting the two `Heis3` tests from that index and counting the 3 helper lemmas as affirmative; imports `Challenge` only).

## Build and Verification Commands

Run from this directory (requires Lean `v4.35.0` as pinned in `lean-toolchain`):

```bash
lake build
lake env lean AmitWallAMultiletter/Verify.lean
lake env lean AmitWallAMultiletter/Sanity.lean
```

## Prior Work and References

- Alon Amit and Uzi Vishne (2011), *Characters and solutions to equations in finite groups*, J. Algebra Appl., `doi:10.1142/S0219498811004690` (paywalled journal article; DOI metadata checked, full text unavailable without subscription; the companion manuscript relies on open-access `arXiv:1101.4286` and `arXiv:2005.03634` for the conjecture attribution).
- Matthew Levy (2011), *On the probability of satisfying a word in nilpotent groups of class 2*, `arXiv:1101.4286`.
- A. Iñiguez Goizueta and J. Sangroniz (2014), *Words and characters in finite p-groups*, `arXiv:1406.5395`.
- Matthew Levy (2016), *Enumerating fibres of commutator words over p-groups*, `arXiv:1602.04093`.
- William Cocke and Meng-Che Ho (2018), *The Probability Distribution of Word Maps on Finite Groups*, `arXiv:1807.07111`.
- Rachel D. Camina, Ainhoa Iñiguez, and Anitha Thillaisundaram (2020), *Word problems for finite nilpotent groups*, `arXiv:2005.03634`.
- Rachel D. Camina, William Cocke, and Anitha Thillaisundaram (2022), *The Amit-Ashurst conjecture for finite metacyclic p-groups*, `arXiv:2201.04860`.
- Harish Kishnani and Amit Kulshrestha (2023), *Automorphic word maps and Amit--Ashurst conjecture*, `arXiv:2309.09010`.
- Gianira N. Alfarano and Eimear Byrne (2025), *Recursive properties of the characteristic polynomial of weighted lattices*, `arXiv:2305.07567`.
- Iker de las Heras, Tommaso Toti, and Matteo Vannacci (2026), *Engel probability in wreath products of p-groups*, `arXiv:2607.11605`.
- Koji Imamura (2026), *Lattice analogues of vertex colouring: from hypergraphs to rank-metric codes*, `arXiv:2612.06942`.

## Disclosure

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Companion archive: <https://mathdiscoveries.org/results/wb-amit-g2-wall-a-multiletter>.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
